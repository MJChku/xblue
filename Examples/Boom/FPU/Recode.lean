-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.FPU.RecFN
open XBlue

/-
  Into the recoded format:
  * HardFloat's rawFloatFromFN + recFNFromFN(expWidth, sigWidth): an IEEE
    float recoded (a subnormal normalized by its leading zeros).
  * rocket-chip's FPU.recode for S and D: a load of either width recoded as
    a double, a single NaN-boxed (the upper word filled with ones first, so
    a boxed single becomes a recoded double NaN carrying the single).
-/

namespace Examples.Boom.FPU
set_option maxHeartbeats 0
set_option maxRecDepth 100000

xblue module mkRecFNFromFN#(Integer e, Integer s);
  input Bit#(TAdd#(e, s)) io_in;
  Wire#(Bit#(TLog#(s))) normDist <- mkDWire(0);

  Bool sign = io_in[e + s - 1];
  Bit#(e) expIn = io_in[e + s - 2 : s - 1];
  Bit#(TSub#(s, 1)) fractIn = io_in[s - 2 : 0];
  Bool isZeroExpIn = expIn == 0;
  Bool isZeroFractIn = fractIn == 0;
  Bit#(TSub#(s, 1)) subnormFract = {(fractIn << zeroExtend(normDist))[s - 3 : 0], 1'b0};
  Bit#(TAdd#(e, 1)) adjustedExp =
    (isZeroExpIn ? zeroExtend(normDist) ^ (2 ** (e + 1) - 1) : zeroExtend(expIn))
    + (2 ** (e - 1) + (isZeroExpIn ? 2 : 1));
  Bool isZero = isZeroExpIn && isZeroFractIn;
  Bool isSpecial = adjustedExp[e : e - 1] == 3;
  Bool isNaN = isSpecial && !isZeroFractIn;
  Bit#(TAdd#(TAdd#(e, s), 1)) out =
    {sign, (isZero ? 0 : adjustedExp[e : e - 2]) | (isNaN ? 3'd1 : 0), adjustedExp[e - 3 : 0],
     isZeroExpIn ? subnormFract : fractIn};

  rule normalize;
    normDist <= countLeadingZeros(fractIn);
  endrule
  method Bit#(TAdd#(TAdd#(e, s), 1)) io_out = out;
endmodule

-- rocket's recode(x, tag) for S (tag 0) and D (tag 1), fLen 64
xblue module mkFPRecode;
  input Bit#(64) io_in;
  input Bool io_single;
  Bit#(64) x = (io_single ? 64'hFFFFFFFF00000000 : 0) | io_in;
  RecFNFromFN recD <- mkRecFNFromFN(11, 53);
  RecFNFromFN recS <- mkRecFNFromFN(8, 24);
  recD.io_in = x;
  recS.io_in = x[31 : 0];
  Bit#(65) d = recD.io_out;
  Bit#(33) sv = recS.io_out;
  -- box: a recoded single inside a recoded double NaN
  Bit#(65) swizzledNaN = {d[64 : 61], andR(d[51 : 32]), d[59 : 53], sv[31], d[51 : 32], sv[32], sv[30 : 0]};
  Bit#(65) out = andR(d[63 : 61]) ? swizzledNaN : d;
  method Bit#(65) io_out = out;
endmodule

end Examples.Boom.FPU
