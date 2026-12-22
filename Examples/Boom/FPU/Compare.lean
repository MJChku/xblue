-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.FPU.RecFN
open XBlue

/-
  HardFloat's CompareRecFN(expWidth, sigWidth): `lt` and `eq` of two recoded
  floats, with the invalid flag for signaling NaNs (or any NaN when
  `io_signaling`).
-/

namespace Examples.Boom.FPU
set_option maxHeartbeats 0
set_option maxRecDepth 100000

xblue module mkCompareRecFN#(Integer e, Integer s);
  input Bit#(TAdd#(TAdd#(e, s), 1)) io_a;
  input Bit#(TAdd#(TAdd#(e, s), 1)) io_b;
  input Bool io_signaling;

  RawFloatFromRecFN a <- mkRawFloatFromRecFN(e, s);
  RawFloatFromRecFN b <- mkRawFloatFromRecFN(e, s);
  a.io_in = io_a;
  b.io_in = io_b;
  RawFloat#(e, s) rawA = a.out;
  RawFloat#(e, s) rawB = b.out;

  Bool ordered = !rawA.isNaN && !rawB.isNaN;
  Bool bothInfs = rawA.isInf && rawB.isInf;
  Bool bothZeros = rawA.isZero && rawB.isZero;
  Bool eqExps = rawA.sExp == rawB.sExp;
  Bool common_ltMags = slt(rawA.sExp, rawB.sExp) || (eqExps && rawA.sig < rawB.sig);
  Bool common_eqMags = eqExps && rawA.sig == rawB.sig;
  Bool ordered_lt = !bothZeros && ((rawA.sign && !rawB.sign)
    || (!bothInfs && ((rawA.sign && !common_ltMags && !common_eqMags)
                      || (!rawB.sign && common_ltMags))));
  Bool ordered_eq = bothZeros || (rawA.sign == rawB.sign && (bothInfs || common_eqMags));
  Bool invalid = a.isSigNaN || b.isSigNaN || (io_signaling && !ordered);

  method Bool io_lt = ordered && ordered_lt;
  method Bool io_eq = ordered && ordered_eq;
  method Bit#(5) io_exceptionFlags = {invalid, 4'd0};
  schedule interfaces;
endmodule

xblue module mkCompareRecFN_e11_s53 = CompareRecFN mkCompareRecFN(11, 53);

end Examples.Boom.FPU
