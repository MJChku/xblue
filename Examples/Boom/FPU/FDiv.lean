-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.FPU.DivSqrt
import Examples.Boom.FPU.Decoders
import Examples.Boom.FPU.FMA
import Examples.Boom.MicroOp
open XBlue

/-
  BOOM's FDivSqrtUnit: a one-entry input buffer (singles are converted up to
  double), the double divide/sqrt unit, and a one-entry output buffer (a
  single result is rounded back down and NaN-boxed). Each stage holds its
  micro-op; a branch misprediction or a kill drops it. Only the micro-op
  fields this unit reads or returns are ports (the rest firtool removed).
-/

namespace Examples.Boom.FPU
set_option maxHeartbeats 0
set_option maxRecDepth 100000

xblue module mkFDivSqrtUnit;
  input Bool reset;
  input Bool io_req_valid;
  input MicroOp io_req_bits_uop only {uopc, br_mask, imm_packed, rob_idx, pdst, is_amo, uses_ldq, uses_stq, dst_rtype, fp_val};
  input Bit#(65) io_req_bits_rs1_data;
  input Bit#(65) io_req_bits_rs2_data;
  input Bool io_req_bits_kill;
  input Bool io_resp_ready;
  input Bit#(8) io_brupdate_b1_resolve_mask;
  input Bit#(8) io_brupdate_b1_mispredict_mask;
  input Bit#(3) io_fcsr_rm;

  Reg#(Bool) r_buffer_val <- mkReg(0);
  Reg#(MicroOp) r_buffer_uop <- mkRegU;
  Reg#(Bit#(8)) r_buffer_brMask <- mkRegU;
  Reg#(FPInput) r_buffer_fin <- mkRegU;
  Reg#(Bool) r_divsqrt_val <- mkReg(0);
  Reg#(Bool) r_divsqrt_killed <- mkRegU;
  Reg#(MicroOp) r_divsqrt_uop <- mkRegU;
  Reg#(Bit#(8)) r_divsqrt_brMask <- mkRegU;
  Reg#(FPInput) r_divsqrt_fin <- mkRegU;
  Reg#(Bool) r_out_val <- mkReg(0);
  Reg#(MicroOp) r_out_uop <- mkRegU;
  Reg#(Bit#(8)) r_out_brMask <- mkRegU;
  Reg#(Bit#(5)) r_out_flags_double <- mkRegU;
  Reg#(Bit#(65)) r_out_wdata_double <- mkRegU;

  function Bool killedByBranch(Bit#(8) brMask) = (io_brupdate_b1_mispredict_mask & brMask) != 0;
  function Bit#(8) newBrMask(Bit#(8) brMask) = brMask & ~io_brupdate_b1_resolve_mask;

  UOPCodeFDivDecoder fdiv_decoder <- mkUOPCodeFDivDecoder;
  fdiv_decoder.io_uopc = io_req_bits_uop.uopc;

  -- a single operand, unboxed (anything not NaN-boxed reads as the default
  -- NaN) and converted to double
  function Bit#(33) unboxS(Bit#(65) x) =
    {x[31], x[52], x[30 : 0]} | (andR(x[64 : 60]) ? 0 : 33'hE0400000);
  RecFNToRecFN in1_upconvert_s2d <- mkRecFNToRecFN(8, 24, 11, 53);
  RecFNToRecFN in2_upconvert_s2d <- mkRecFNToRecFN(8, 24, 11, 53);
  in1_upconvert_s2d.io_in = unboxS(io_req_bits_rs1_data);
  in1_upconvert_s2d.io_roundingMode = 0;
  in1_upconvert_s2d.io_detectTininess = False;
  in2_upconvert_s2d.io_in = unboxS(io_req_bits_rs2_data);
  in2_upconvert_s2d.io_roundingMode = 0;
  in2_upconvert_s2d.io_detectTininess = False;

  DivSqrtRecF64 divsqrt <- mkDivSqrtRecF64;
  Bool may_fire_input = r_buffer_val && (r_buffer_fin.div || r_buffer_fin.sqrt) && !r_divsqrt_val
    && !r_out_val;
  divsqrt.reset = reset;
  divsqrt.io_inValid = may_fire_input;
  divsqrt.io_sqrtOp = r_buffer_fin.sqrt;
  divsqrt.io_a = r_buffer_fin.in1;
  divsqrt.io_b = r_buffer_fin.sqrt ? r_buffer_fin.in1 : r_buffer_fin.in2;
  divsqrt.io_roundingMode = r_buffer_fin.rm;

  RecFNToRecFN downvert_d2s <- mkRecFNToRecFN(11, 53, 8, 24);
  downvert_d2s.io_in = r_out_wdata_double;
  downvert_d2s.io_roundingMode = r_divsqrt_fin.rm;
  downvert_d2s.io_detectTininess = False;

  Bool accept = io_req_valid && !killedByBranch(io_req_bits_uop.br_mask) && !io_req_bits_kill;
  Bool fire = may_fire_input && (r_buffer_fin.sqrt ? divsqrt.io_inReady_sqrt : divsqrt.io_inReady_div);
  Bool divsqrtDone = divsqrt.io_outValid_div || divsqrt.io_outValid_sqrt;
  Bool single = r_divsqrt_fin.typeTagIn == 0;
  Bit#(65) out = divsqrt.io_out;
  Bool resp_valid = r_out_val && !killedByBranch(r_out_brMask);
  -- box a single: its sign and exponent MSB placed under a NaN-boxed upper word
  Bit#(33) d2s = downvert_d2s.io_out;
  Bit#(65) data = single ? {12'hFFF, d2s[31], 20'hFFFFF, d2s[32], d2s[30 : 0]} : r_out_wdata_double;

  method Bool io_req_ready = !r_buffer_val;
  method Bool io_resp_valid = resp_valid;
  method MicroOp io_resp_bits_uop = r_out_uop only {rob_idx, pdst, is_amo, uses_ldq, uses_stq, dst_rtype, fp_val};
  method Bit#(65) io_resp_bits_data = data;
  method Bool io_resp_bits_fflags_valid = resp_valid;
  method Bit#(5) io_resp_bits_fflags_bits_uop_rob_idx = r_out_uop.rob_idx;
  method Bit#(5) io_resp_bits_fflags_bits_flags =
    r_out_flags_double | (single ? downvert_d2s.io_exceptionFlags : 0);

  rule buffer;
    r_buffer_val <= !fire && (accept || (!killedByBranch(r_buffer_brMask) && !io_req_bits_kill && r_buffer_val));
    r_buffer_brMask <= newBrMask(accept ? io_req_bits_uop.br_mask : r_buffer_brMask);
    if (accept) begin
      r_buffer_uop <= io_req_bits_uop;
      r_buffer_fin.typeTagIn <= fdiv_decoder.io_sigs_typeTagIn;
      r_buffer_fin.div <= fdiv_decoder.io_sigs_div;
      r_buffer_fin.sqrt <= fdiv_decoder.io_sigs_sqrt;
      r_buffer_fin.rm <= io_req_bits_uop.imm_packed[2 : 0] == 7 ? io_fcsr_rm : io_req_bits_uop.imm_packed[2 : 0];
      r_buffer_fin.in1 <= fdiv_decoder.io_sigs_typeTagIn == 0 ? in1_upconvert_s2d.io_out : io_req_bits_rs1_data;
      r_buffer_fin.in2 <= fdiv_decoder.io_sigs_typeTagIn == 0 ? in2_upconvert_s2d.io_out : io_req_bits_rs2_data;
    end
  endrule
  rule compute;
    r_divsqrt_val <= !divsqrtDone && (fire || r_divsqrt_val);
    r_divsqrt_killed <= fire ? killedByBranch(r_buffer_brMask) || io_req_bits_kill
      : r_divsqrt_killed || killedByBranch(r_divsqrt_brMask) || io_req_bits_kill;
    r_divsqrt_brMask <= newBrMask(fire ? r_buffer_brMask : r_divsqrt_brMask);
    if (fire) begin
      r_divsqrt_uop <= r_buffer_uop;
      r_divsqrt_fin.typeTagIn <= r_buffer_fin.typeTagIn;
      r_divsqrt_fin.rm <= r_buffer_fin.rm;
    end
  endrule
  rule respond;
    r_out_val <= divsqrtDone
      ? !r_divsqrt_killed && !killedByBranch(r_divsqrt_brMask) && !io_req_bits_kill
      : !(io_resp_ready || killedByBranch(r_out_brMask) || io_req_bits_kill) && r_out_val;
    r_out_brMask <= newBrMask(divsqrtDone ? r_divsqrt_brMask : r_out_brMask);
    if (divsqrtDone) begin
      r_out_uop <= r_divsqrt_uop;
      -- sanitizeNaN: a NaN's payload bits cleared
      r_out_wdata_double <= andR(out[63 : 61]) ? out & 65'h1EFEFFFFFFFFFFFFF : out;
      r_out_flags_double <= divsqrt.io_exceptionFlags;
    end
  endrule
  rule clear (reset);
    r_buffer_val <= False;
    r_divsqrt_val <= False;
    r_out_val <= False;
  endrule
  schedule divsqrt.ds.divSqrtRecF64ToRaw.handshake ≫ divsqrt.ds.divSqrtRecF64ToRaw.handshakePB
    ≫ divsqrt.ds.divSqrtRecF64ToRaw.handshakePA ≫ divsqrt.ds.divSqrtRecF64ToRaw.accept
    ≫ divsqrt.ds.divSqrtRecF64ToRaw.mulAdd9C ≫ divsqrt.ds.divSqrtRecF64ToRaw.mulAdd9
    ≫ divsqrt.ds.divSqrtRecF64ToRaw.complSigT ≫ divsqrt.ds.roundRawFNToRecFN.schedule
    ≫ in1_upconvert_s2d.schedule ≫ in2_upconvert_s2d.schedule ≫ downvert_d2s.schedule ≫ interfaces
    ≫ (divsqrt.ds.divSqrtRecF64ToRaw.counters ∥ divsqrt.ds.divSqrtRecF64ToRaw.stagePA
       ∥ divsqrt.ds.divSqrtRecF64ToRaw.stagePB ∥ divsqrt.ds.divSqrtRecF64ToRaw.stagePC
       ∥ divsqrt.ds.divSqrtRecF64ToRaw.approximate ∥ divsqrt.ds.divSqrtRecF64ToRaw.refine
       ∥ divsqrt.mul.s0 ∥ divsqrt.mul.s1 ∥ divsqrt.mul.s2 ∥ divsqrt.mul.advance
       ∥ buffer ∥ compute ∥ respond)
    ≫ divsqrt.ds.divSqrtRecF64ToRaw.clear ≫ clear;
endmodule

end Examples.Boom.FPU
