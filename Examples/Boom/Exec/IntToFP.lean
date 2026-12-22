-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.FPU.Round
import Examples.Boom.MicroOp
import Examples.Boom.FPU.DecodeTables
open XBlue

/-
  Integer to floating point (rocket-chip's `IntToFP`, BOOM's `IntToFPUnit`)
  and the HardFloat pieces under it.

  * Rounding: the FPU group's generic `mkRoundAnyRawFNToRecFN`
    (Examples/Boom/FPU/Round.lean) at INToRecFN's widths: a raw float
    with a 7-bit exponent and 64-bit significand whose top bit is always
    zero, to single or double. A 7-bit exponent always fits, so the direct
    path (no over- or underflow) is chosen at elaboration.
  * `mkINToRecFN#(iw, ie, e, s)`: HardFloat's INToRecFN(iw, e, s): an
    `iw`-bit integer (signed or not) as a raw float, then rounded. `ie` is
    HardFloat's log2(iw) + 1, the raw exponent's width (the front end has
    no logarithm of an `Integer`); `iw` is a power of two.
  * `mkIntToFP`: rocket's `IntToFP(latency 2)`: an input register, then
    either an integer converted to single and double (`wflags`, fcvt) or a
    bit pattern moved in (fmv) and recoded with NaN-boxing; one output
    register. Formats: tag 0 single (e8 s24), tag 1 double (e11 s53).
-/

namespace Examples.Boom.Exec
open Examples.Boom.FPU   -- its operators (orR, …), which its rounding module calls
-- Nested instances retain hardware names such as fpu.fpu and alu.alu.
set_option linter.dupNamespace false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

xblue module mkRoundAnyRawFNToRecFN_ie7_is64_oe8_os24 =
  RoundAnyRawFNToRecFN mkRoundAnyRawFNToRecFN(7, 64, 8, 24, 1, 1)
    except {io_invalidExc, io_infiniteExc, io_detectTininess, io_in_isNaN, io_in_isInf};
xblue module mkRoundAnyRawFNToRecFN_ie7_is64_oe11_os53 =
  RoundAnyRawFNToRecFN mkRoundAnyRawFNToRecFN(7, 64, 11, 53, 1, 1)
    except {io_invalidExc, io_infiniteExc, io_detectTininess, io_in_isNaN, io_in_isInf};

xblue module mkINToRecFN#(Integer iw, Integer ie, Integer e, Integer s);
  input Bool       io_signedIn;
  input Bit#(iw)   io_in;
  input Bit#(3)    io_roundingMode;

  -- rawFloatFromIN: the magnitude, normalized by its leading zeros
  Wire#(Bit#(iw)) absIn <- mkDWire(0);
  Bool sign = io_signedIn && io_in[iw - 1];
  -- the leading zeros (HardFloat's countLeadingZeros, a priority encoder from the top;
  -- all iw - 1 when there is no one)
  function Bit#(TSub#(ie, 1)) zerosAbove(Bit#(iw) x, Integer i) =
    i < 1 ? iw - 1 : (x[i] ? iw - 1 - i : zerosAbove(x, i - 1));
  Bit#(TSub#(ie, 1)) normDist = zerosAbove(absIn, iw - 1);
  Bit#(iw) sig = absIn << zeroExtend(normDist);
  RawFloat#(ie, iw) rawIn = { False, False, !sig[iw - 1], sign, {3'b010, ~normDist}, {1'b0, sig} };

  RoundAnyRawFNToRecFN round <- mkRoundAnyRawFNToRecFN(ie, iw, e, s, 1, 1);
  round.io_invalidExc     = False;
  round.io_infiniteExc    = False;
  round.io_in             = rawIn;
  round.io_roundingMode   = io_roundingMode;
  round.io_detectTininess = True;

  method Bit#(TAdd#(TAdd#(e, s), 1)) io_out = round.io_out;
  method Bit#(5) io_exceptionFlags = round.io_exceptionFlags;

  rule magnitude;
    absIn <= sign ? 0 - io_in : io_in;
  endrule
  schedule magnitude ≫ round.schedule ≫ interfaces;
endmodule

xblue module mkINToRecFN_i64_e8_s24  = INToRecFN mkINToRecFN(64, 7, 8, 24);
xblue module mkINToRecFN_i64_e11_s53 = INToRecFN mkINToRecFN(64, 7, 11, 53);

xblue module mkIntToFP;
  input Bool     reset;
  input Bool     io_in_valid;
  input Bit#(2)  io_in_bits_typeTagIn;
  input Bool     io_in_bits_wflags;
  input Bit#(3)  io_in_bits_rm;
  input Bit#(2)  io_in_bits_typ;
  input Bit#(64) io_in_bits_in1;

  Reg#(Bool)     in_v        <- mkReg(0);
  Reg#(Bit#(2))  in_typeTag  <- mkRegU;
  Reg#(Bool)     in_wflags   <- mkRegU;
  Reg#(Bit#(3))  in_rm       <- mkRegU;
  Reg#(Bit#(2))  in_typ      <- mkRegU;
  Reg#(Bit#(64)) in_in1      <- mkRegU;
  Reg#(Bool)     out_v       <- mkReg(0);
  Reg#(Bit#(65)) out_data    <- mkRegU;
  Reg#(Bit#(5))  out_exc     <- mkRegU;

  Bool double = in_typeTag[0];

  -- fcvt: the integer (a 32-bit one sign- or zero-extended) rounded to each format
  Bit#(64) intValue = in_typ[1] ? in_in1
                    : {in_typ[0] ? 32'h0 : (in_in1[31] ? 32'hffffffff : 32'h0), in_in1[31:0]};
  INToRecFN_i64_e8_s24  i2f   <- mkINToRecFN(64, 7, 8, 24);
  INToRecFN_i64_e11_s53 i2f_1 <- mkINToRecFN(64, 7, 11, 53);
  i2f.io_signedIn = !in_typ[0];
  i2f.io_in = intValue;
  i2f.io_roundingMode = in_rm;
  i2f_1.io_signedIn = !in_typ[0];
  i2f_1.io_in = intValue;
  i2f_1.io_roundingMode = in_rm;
  -- (rocket's sanitizeNaN is the identity here: a converted integer is never a NaN,
  -- its recoded exponent being at most 2^e + 64)
  Bit#(65) dResult = i2f_1.io_out;
  Bit#(33) sResult = i2f.io_out;

  -- fmv: recode a single (NaN-boxed into the double's upper bits) or a double.
  -- HardFloat's rawFloatFromFN + recFNFromFN, for each format:
  Wire#(Bit#(64)) x       <- mkDWire(0);
  Wire#(Bit#(6))  dNorm   <- mkDWire(0);
  Wire#(Bit#(12)) dAdjExp <- mkDWire(0);
  Wire#(Bit#(5))  sNorm   <- mkDWire(0);
  Wire#(Bit#(9))  sAdjExp <- mkDWire(0);
  Wire#(Bit#(65)) dRecoded <- mkDWire(0);
  Wire#(Bit#(33)) sRecoded <- mkDWire(0);
  -- the leading zeros of fraction bits top..0 (all top when it is zero)
  function Bit#(6) zerosAbove(Bit#(64) f, Integer top, Integer i) =
    i < 1 ? top : (f[i] ? top - i : zerosAbove(f, top, i - 1));
  -- double: exponent x[62:52], fraction x[51:0]
  Bool dZeroExp   = x[62:52] == 0;
  Bool dZeroFract = x[51:0] == 0;
  Bool dZero      = dZeroExp && dZeroFract;
  Bool dNaN       = dAdjExp[11:10] == 3 && !dZeroFract;
  Bit#(52) dSubnormFract = {(x[51:0] << zeroExtend(dNorm))[50:0], 1'b0};
  Bit#(65) dRecoded_v = {x[63], (dZero ? 3'b0 : dAdjExp[11:9]) | zeroExtend(dNaN), dAdjExp[8:0],
                       dZeroExp ? dSubnormFract : x[51:0]};
  -- single: exponent x[30:23], fraction x[22:0]
  Bool sZeroExp   = x[30:23] == 0;
  Bool sZeroFract = x[22:0] == 0;
  Bool sZero      = sZeroExp && sZeroFract;
  Bool sNaN       = sAdjExp[8:7] == 3 && !sZeroFract;
  Bit#(23) sSubnormFract = {(x[22:0] << zeroExtend(sNorm))[21:0], 1'b0};
  Bit#(33) sRecoded_v = {x[31], (sZero ? 3'b0 : sAdjExp[8:6]) | zeroExtend(sNaN), sAdjExp[5:0],
                       sZeroExp ? sSubnormFract : x[22:0]};
  -- box: a double NaN carries the single beneath it, swizzled
  Bit#(65) boxed = {dRecoded[64:61], dRecoded[63:61] == 7
    ? {dRecoded[51:32] == 20'hfffff, dRecoded[59:53], sRecoded[31], dRecoded[51:32], sRecoded[32], sRecoded[30:0]}
    : dRecoded[60:0]};

  method Bool     io_out_valid     = out_v;
  method Bit#(65) io_out_bits_data = out_data;
  method Bit#(5)  io_out_bits_exc  = out_exc;

  rule unbox;
    x <= (double ? 64'h0 : 64'hffffffff00000000) | in_in1;
  endrule
  rule normalize;
    dNorm <= zerosAbove(zeroExtend(x[51:0]), 51, 51);
    sNorm <= zerosAbove(zeroExtend(x[22:0]), 22, 22)[4:0];
  endrule
  rule rebias;
    dAdjExp <= (dZeroExp ? {6'h3f, ~dNorm} : zeroExtend(x[62:52])) + {10'h100, dZeroExp ? 2'd2 : 2'd1};
    sAdjExp <= (sZeroExp ? {4'hf, ~sNorm} : zeroExtend(x[30:23])) + {7'h20, sZeroExp ? 2'd2 : 2'd1};
  endrule
  rule recode;
    dRecoded <= dRecoded_v;
    sRecoded <= sRecoded_v;
  endrule
  rule request;
    in_v <= !reset && io_in_valid;
    if (io_in_valid) begin
      in_typeTag <= io_in_bits_typeTagIn;  in_wflags <= io_in_bits_wflags;
      in_rm <= io_in_bits_rm;  in_typ <= io_in_bits_typ;  in_in1 <= io_in_bits_in1;
    end
  endrule
  rule result;
    out_v <= !reset && in_v;
    if (in_v) begin
      out_data <= in_wflags ? (double ? dResult : {dResult[64:33], sResult}) : boxed;
      out_exc  <= in_wflags ? (double ? i2f_1.io_exceptionFlags : i2f.io_exceptionFlags) : 0;
    end
  endrule
  schedule unbox ≫ normalize ≫ rebias ≫ recode ≫ i2f.schedule ≫ i2f_1.schedule ≫ (request ∥ result);
endmodule

/-
  BOOM's `UOPCodeFPUDecoder`: the FPU control signals of a floating-point
  micro-op, by its code: BOOM's table (`fpu.scala`, in
  FPU/DecodeTables.lean, one row per micro-op; unlisted codes decode to 0),
  minimized by Chisel's own minimizer at elaboration; each output is a field
  of that PLA. Tag 0 is single, 1 double.
-/
xblue module mkUOPCodeFPUDecoder;
  input Bit#(7) io_uopc;
  method Bool    io_sigs_ren2       = FpDec.fpuRen2(io_uopc);
  method Bool    io_sigs_ren3       = FpDec.fpuRen3(io_uopc);
  method Bool    io_sigs_swap23     = FpDec.fpuSwap23(io_uopc);   -- fadd/fsub: rs2 is the addend
  method Bit#(2) io_sigs_typeTagIn  = zeroExtend(FpDec.fpuTagIn(io_uopc));
  method Bit#(2) io_sigs_typeTagOut = zeroExtend(FpDec.fpuTagOut(io_uopc));
  method Bool    io_sigs_fromint    = FpDec.fpuFromint(io_uopc);
  method Bool    io_sigs_toint      = FpDec.fpuToint(io_uopc);
  method Bool    io_sigs_fastpipe   = FpDec.fpuFastpipe(io_uopc);
  method Bool    io_sigs_fma        = FpDec.fpuFma(io_uopc);
  method Bool    io_sigs_wflags     = FpDec.fpuWflags(io_uopc);
  schedule interfaces;
endmodule

/-
  BOOM's `IntToFPUnit`: a 2-stage `PipelinedFunctionalUnit` around
  `IntToFP`. The micro-op travels beside it (killed by a mispredicted branch
  or `kill`); its code picks the formats; the rounding mode is the
  instruction's, or the CSR's for `dyn` (7). A single result is NaN-boxed
  into the recoded-double register format.
-/
xblue module mkIntToFPUnit;
  input Bool     reset;
  input Bool     io_req_valid;
  input MicroOp  io_req_bits_uop except {iw_p2_poisoned, iw_p1_poisoned};
  input Bit#(65) io_req_bits_rs1_data;
  input Bool     io_req_bits_kill;
  input Bit#(8)  io_brupdate_b1_resolve_mask;
  input Bit#(8)  io_brupdate_b1_mispredict_mask;
  input Bit#(3)  io_fcsr_rm;

  UOPCodeFPUDecoder fp_decoder <- mkUOPCodeFPUDecoder;
  fp_decoder.io_uopc = io_req_bits_uop.uopc;

  Bit#(3) instRm = io_req_bits_uop.imm_packed[2:0];
  IntToFP ifpu <- mkIntToFP;
  ifpu.reset                = reset;
  ifpu.io_in_valid          = io_req_valid;
  ifpu.io_in_bits_typeTagIn = fp_decoder.io_sigs_typeTagIn;
  ifpu.io_in_bits_wflags    = fp_decoder.io_sigs_wflags;
  ifpu.io_in_bits_rm        = instRm == 7 ? io_fcsr_rm : instRm;
  ifpu.io_in_bits_typ       = io_req_bits_uop.imm_packed[9:8];
  ifpu.io_in_bits_in1       = io_req_bits_rs1_data[63:0];

  Reg#(Bit#(2))             valids  <- mkReg(0);
  Reg#(Vector#(2, MicroOp)) uops    <- mkRegU;
  Reg#(Vector#(2, Bit#(8))) brMasks <- mkRegU;
  -- whether the result is a double, beside the unit's two stages
  Reg#(Bool) double_v <- mkReg(0);
  Reg#(Bool) double_1 <- mkRegU;
  Reg#(Bool) double_2 <- mkRegU;
  function Bool survives(Bit#(8) brMask) = (io_brupdate_b1_mispredict_mask & brMask) == 0;

  -- the micro-op with another branch mask (MicroOp.br_mask is bits 164:157)
  function MicroOp withBrMask(MicroOp u, Bit#(8) m) = {u[388:165], m, u[156:0]};
  Bit#(65) d = ifpu.io_out_bits_data;
  Bit#(8) respBrMask = brMasks[1] & ~io_brupdate_b1_resolve_mask;
  method Bool     io_resp_valid = valids[1] && survives(brMasks[1]);
  method MicroOp  io_resp_bits_uop = withBrMask(uops[1], respBrMask);
  method Bit#(65) io_resp_bits_data =
    double_2 ? d : {12'hfff, d[31], 20'hfffff, d[32], d[30:0]};
  method Bool     io_resp_bits_fflags_valid = ifpu.io_out_valid;
  method MicroOp  io_resp_bits_fflags_bits_uop = withBrMask(uops[1], respBrMask);
  method Bit#(5)  io_resp_bits_fflags_bits_flags = ifpu.io_out_bits_exc;

  rule advance;
    valids[0:0] <= !reset && io_req_valid && survives(io_req_bits_uop.br_mask) && !io_req_bits_kill;
    valids[1:1] <= !reset && valids[0] && survives(brMasks[0]) && !io_req_bits_kill;
    uops <= {uops[0], io_req_bits_uop};
    brMasks <= {brMasks[0] & ~io_brupdate_b1_resolve_mask,
                io_req_bits_uop.br_mask & ~io_brupdate_b1_resolve_mask};
    double_v <= !reset && io_req_valid;
    if (io_req_valid) double_1 <= fp_decoder.io_sigs_typeTagOut == 1;
    if (double_v) double_2 <= double_1;
  endrule
  schedule ifpu.schedule ∥ advance;
endmodule

end Examples.Boom.Exec
