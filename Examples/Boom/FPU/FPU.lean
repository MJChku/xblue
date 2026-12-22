-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.FPU.Convert
import Examples.Boom.FPU.Decoders
import Examples.Boom.Exec.IntToFP
import Examples.Boom.MicroOp
open XBlue

/-
  BOOM's FPU: one request feeds the single and double FMA pipes, rocket's
  FPToInt (moves, compares, fclass, conversions to integer) and FPToFP
  (sign injection, min/max, format conversion); every unit is padded to
  latency 4 and one result comes back. Operands are unboxed per unit:
  singles NaN-boxed in the 65-bit recoded registers. The control signals
  come from BOOM's UOPCodeFPUDecoder (group K4, Examples/Boom/Exec/IntToFP).
-/

namespace Examples.Boom.FPU
set_option maxHeartbeats 0
set_option maxRecDepth 100000

xblue module mkFPU;
  input Bool reset;
  input Bool io_req_valid;
  input MicroOp io_req_bits_uop only {uopc, imm_packed};
  input Bit#(65) io_req_bits_rs1_data;
  input Bit#(65) io_req_bits_rs2_data;
  input Bit#(65) io_req_bits_rs3_data;
  input Bit#(3) io_req_bits_fcsr_rm;

  Examples.Boom.Exec.UOPCodeFPUDecoder fp_decoder <- mkUOPCodeFPUDecoder;
  fp_decoder.io_uopc = io_req_bits_uop.uopc;
  FMADecoder fma_decoder <- mkFMADecoder;
  fma_decoder.io_uopc = io_req_bits_uop.uopc;

  Bit#(3) fp_rm = io_req_bits_uop.imm_packed[2 : 0] == 7 ? io_req_bits_fcsr_rm : io_req_bits_uop.imm_packed[2 : 0];
  Bool tagInD = fp_decoder.io_sigs_typeTagIn[0];
  Bool tagOutD = fp_decoder.io_sigs_typeTagOut == 1;

  -- rocket's unbox: a NaN-boxed single, its bits back in recoded-single order
  function Bool isBox(Bit#(65) x) = andR(x[64 : 60]);
  function Bit#(33) single(Bit#(65) x) = {x[31], x[52], x[30 : 0]};
  -- for the single FMA: the single, or the single's default NaN if not boxed
  function Bit#(65) unboxS(Bit#(65) x) = zeroExtend(single(x) | (isBox(x) ? 0 : 33'hE0400000));
  -- for FPToInt / FPToFP: by the operand's tag, a single widened to double
  UnsafeConvert in1S <- mkUnsafeConvert(8, 24, 11, 53);
  UnsafeConvert in2S <- mkUnsafeConvert(8, 24, 11, 53);
  in1S.io_in = single(io_req_bits_rs1_data);
  in2S.io_in = single(io_req_bits_rs2_data);
  Bit#(65) qNaN = 65'h0E008000000000000;
  Bit#(65) in1 = tagInD ? io_req_bits_rs1_data : (isBox(io_req_bits_rs1_data) ? in1S.io_out : qNaN);
  Bit#(65) in2 = tagInD ? io_req_bits_rs2_data : (isBox(io_req_bits_rs2_data) ? in2S.io_out : qNaN);

  Bool fma = io_req_valid && fp_decoder.io_sigs_fma;
  FPUFMAPipe dfma <- mkFPUFMAPipe(11, 53);
  dfma.reset = reset;
  dfma.io_in_valid = fma && tagOutD;
  dfma.io_in_bits = FPInput { ren3: fp_decoder.io_sigs_ren3, swap23: fp_decoder.io_sigs_swap23,
    rm: fp_rm, fmaCmd: fma_decoder.io_cmd, in1: io_req_bits_rs1_data, in2: io_req_bits_rs2_data,
    in3: fp_decoder.io_sigs_swap23 ? io_req_bits_rs2_data : io_req_bits_rs3_data };
  FPUFMAPipe sfma <- mkFPUFMAPipe(8, 24);
  sfma.reset = reset;
  sfma.io_in_valid = fma && fp_decoder.io_sigs_typeTagOut == 0;
  sfma.io_in_bits = FPInput { ren3: fp_decoder.io_sigs_ren3, swap23: fp_decoder.io_sigs_swap23,
    rm: fp_rm, fmaCmd: fma_decoder.io_cmd, in1: unboxS(io_req_bits_rs1_data),
    in2: unboxS(io_req_bits_rs2_data),
    in3: unboxS(fp_decoder.io_sigs_swap23 ? io_req_bits_rs2_data : io_req_bits_rs3_data) };

  Bool fpiu_valid = io_req_valid
    && (fp_decoder.io_sigs_toint || (fp_decoder.io_sigs_fastpipe && fp_decoder.io_sigs_wflags));
  Bool fpmu_valid = io_req_valid && fp_decoder.io_sigs_fastpipe;
  FPInput fpInput = FPInput { ren2: fp_decoder.io_sigs_ren2, typeTagOut: fp_decoder.io_sigs_typeTagOut,
    wflags: fp_decoder.io_sigs_wflags, rm: fp_rm, typ: io_req_bits_uop.imm_packed[9 : 8],
    fmt: io_req_bits_uop.uopc == 7'h46 ? 0 : zeroExtend(fp_decoder.io_sigs_typeTagIn != 0),
    in1: in1, in2: in2 };
  FPToInt fpiu <- mkFPToInt;
  fpiu.io_in_valid = fpiu_valid;
  fpiu.io_in_bits = fpInput;
  FPToFP fpmu <- mkFPToFP;
  fpmu.reset = reset;
  fpmu.io_in_valid = fpmu_valid;
  fpmu.io_in_bits = fpInput;
  fpmu.io_lt = fpiu.io_out_bits_lt;

  -- FPToInt's result padded to latency 4; FPToFP's format alongside it
  Reg#(Bool) fpiu_out_REG <- mkRegU;
  Reg#(Vector#(3, Bool)) fpiu_out_valid <- mkReg(0);
  Reg#(Vector#(3, Bit#(64))) fpiu_out_toint <- mkRegU;
  Reg#(Vector#(3, Bit#(5))) fpiu_out_exc <- mkRegU;
  Reg#(Vector#(3, Bool)) fpmu_double_valid <- mkReg(0);
  Reg#(Vector#(4, Bool)) fpmu_double <- mkRegU;

  function Bit#(65) boxS(Bit#(65) x) = {12'hFFF, x[31], 20'hFFFFF, x[32], x[30 : 0]};
  Bool fpiu_out_v = fpiu_out_valid[2];
  method Bit#(65) io_resp_bits_data =
    dfma.io_out_valid ? dfma.io_out_bits.data
    : (sfma.io_out_valid ? boxS(sfma.io_out_bits.data)
    : (fpiu_out_v ? zeroExtend(fpiu_out_toint[2])
    : (fpmu_double[3] ? fpmu.io_out_bits.data : boxS(fpmu.io_out_bits.data))));
  method Bool io_resp_bits_fflags_valid =
    fpiu_out_v || fpmu.io_out_valid || sfma.io_out_valid || dfma.io_out_valid;
  method Bit#(5) io_resp_bits_fflags_bits_flags =
    dfma.io_out_valid ? dfma.io_out_bits.exc
    : (sfma.io_out_valid ? sfma.io_out_bits.exc
    : (fpiu_out_v ? fpiu_out_exc[2] : fpmu.io_out_bits.exc));

  rule pad;
    fpiu_out_REG <= fpiu_valid && !fp_decoder.io_sigs_fastpipe;
    fpiu_out_valid <= vec(fpiu_out_REG, fpiu_out_valid[0], fpiu_out_valid[1]);
    if (fpiu_out_REG) begin
      fpiu_out_toint[0] <= fpiu.io_out_bits_toint;
      fpiu_out_exc[0] <= fpiu.io_out_bits_exc;
    end
    if (fpiu_out_valid[0]) begin
      fpiu_out_toint[1] <= fpiu_out_toint[0];
      fpiu_out_exc[1] <= fpiu_out_exc[0];
    end
    if (fpiu_out_valid[1]) begin
      fpiu_out_toint[2] <= fpiu_out_toint[1];
      fpiu_out_exc[2] <= fpiu_out_exc[1];
    end
    fpmu_double_valid <= vec(fpmu_valid, fpmu_double_valid[0], fpmu_double_valid[1]);
    if (fpmu_valid) fpmu_double[0] <= tagOutD;
    if (fpmu_double_valid[0]) fpmu_double[1] <= fpmu_double[0];
    if (fpmu_double_valid[1]) fpmu_double[2] <= fpmu_double[1];
    if (fpmu_double_valid[2]) fpmu_double[3] <= fpmu_double[2];
  endrule
  rule clear (reset);
    fpiu_out_valid <= 0;
    fpmu_double_valid <= 0;
  endrule
  schedule dfma.fma.preMul.schedule ≫ dfma.fma.postMul.schedule ≫ dfma.fma.round.schedule
    ≫ sfma.fma.preMul.schedule ≫ sfma.fma.postMul.schedule ≫ sfma.fma.round.schedule
    ≫ fpiu.conv.schedule ≫ fpiu.narrow.schedule ≫ fpiu.results ≫ fpmu.narrower.schedule ≫ interfaces
    ≫ (dfma.fma.multiplyAdd ∥ dfma.fma.normalize ∥ dfma.fma.advance ∥ dfma.capture ∥ dfma.result ∥ dfma.advance
       ∥ sfma.fma.multiplyAdd ∥ sfma.fma.normalize ∥ sfma.fma.advance ∥ sfma.capture ∥ sfma.result ∥ sfma.advance
       ∥ fpiu.capture ∥ fpmu.capture ∥ fpmu.results ∥ fpmu.advance ∥ pad)
    ≫ dfma.fma.clear ≫ dfma.clear ≫ sfma.fma.clear ≫ sfma.clear ≫ fpmu.clear ≫ clear;
endmodule

-- BOOM's FPUUnit: the FPU as a pipelined functional unit of latency 4; the
-- micro-op travels beside it and is dropped on a misprediction or a kill
xblue module mkFPUUnit;
  input Bool reset;
  input Bool io_req_valid;
  input MicroOp io_req_bits_uop;
  input Bit#(65) io_req_bits_rs1_data;
  input Bit#(65) io_req_bits_rs2_data;
  input Bit#(65) io_req_bits_rs3_data;
  input Bool io_req_bits_kill;
  input Bit#(8) io_brupdate_b1_resolve_mask;
  input Bit#(8) io_brupdate_b1_mispredict_mask;
  input Bit#(3) io_fcsr_rm;

  FPU fpu <- mkFPU;
  fpu.reset = reset;
  fpu.io_req_valid = io_req_valid;
  fpu.io_req_bits_uop = io_req_bits_uop;
  fpu.io_req_bits_rs1_data = io_req_bits_rs1_data;
  fpu.io_req_bits_rs2_data = io_req_bits_rs2_data;
  fpu.io_req_bits_rs3_data = io_req_bits_rs3_data;
  fpu.io_req_bits_fcsr_rm = io_fcsr_rm;

  Reg#(Vector#(4, Bool)) r_valids <- mkReg(0);
  Reg#(Vector#(4, MicroOp)) r_uops <- mkRegU;

  function Bool killedByBranch(Bit#(8) brMask) = (io_brupdate_b1_mispredict_mask & brMask) != 0;
  -- the micro-op with its branch mask updated (br_mask is bits 164:157)
  function MicroOp updated(MicroOp u) =
    {u[388 : 165], u[164 : 157] & ~io_brupdate_b1_resolve_mask, u[156 : 0]};
  function Bool survives(Bool v, MicroOp u) = v && !killedByBranch(u.br_mask) && !io_req_bits_kill;
  MicroOp last = r_uops[3];
  MicroOp resp_uop = updated(last);

  method Bool io_resp_valid = r_valids[3] && !killedByBranch(last.br_mask);
  method MicroOp io_resp_bits_uop = resp_uop;
  method Bit#(65) io_resp_bits_data = fpu.io_resp_bits_data;
  method Bool io_resp_bits_fflags_valid = fpu.io_resp_bits_fflags_valid;
  method MicroOp io_resp_bits_fflags_bits_uop = resp_uop;
  method Bit#(5) io_resp_bits_fflags_bits_flags = fpu.io_resp_bits_fflags_bits_flags;

  rule pipeline;
    r_valids <= vec(survives(io_req_valid, io_req_bits_uop), survives(r_valids[0], r_uops[0]),
                    survives(r_valids[1], r_uops[1]), survives(r_valids[2], r_uops[2]));
    r_uops <= vec(updated(io_req_bits_uop), updated(r_uops[0]), updated(r_uops[1]), updated(r_uops[2]));
  endrule
  rule clear (reset);
    r_valids <= 0;
  endrule
  schedule fpu.dfma.fma.preMul.schedule ≫ fpu.dfma.fma.postMul.schedule ≫ fpu.dfma.fma.round.schedule
    ≫ fpu.sfma.fma.preMul.schedule ≫ fpu.sfma.fma.postMul.schedule ≫ fpu.sfma.fma.round.schedule
    ≫ fpu.fpiu.conv.schedule ≫ fpu.fpiu.narrow.schedule ≫ fpu.fpiu.results ≫ fpu.fpmu.narrower.schedule ≫ interfaces
    ≫ (fpu.dfma.fma.multiplyAdd ∥ fpu.dfma.fma.normalize ∥ fpu.dfma.fma.advance ∥ fpu.dfma.capture ∥ fpu.dfma.result ∥ fpu.dfma.advance
       ∥ fpu.sfma.fma.multiplyAdd ∥ fpu.sfma.fma.normalize ∥ fpu.sfma.fma.advance ∥ fpu.sfma.capture ∥ fpu.sfma.result ∥ fpu.sfma.advance
       ∥ fpu.fpiu.capture ∥ fpu.fpmu.capture ∥ fpu.fpmu.results ∥ fpu.fpmu.advance ∥ fpu.pad ∥ pipeline)
    ≫ fpu.dfma.fma.clear ≫ fpu.dfma.clear ≫ fpu.sfma.fma.clear ≫ fpu.sfma.clear ≫ fpu.fpmu.clear  ≫ fpu.clear ≫ clear;
endmodule

end Examples.Boom.FPU
