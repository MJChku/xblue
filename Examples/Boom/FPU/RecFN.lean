-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.FPU.Prims
open XBlue

/-
  HardFloat's `rawFloatFromRecFN(expWidth, sigWidth, in)` as a small library
  module, instantiated once per operand: the top three bits of the recoded
  exponent classify the value (000 zero, 11x special, 111 NaN).
-/

namespace Examples.Boom.FPU

xblue module mkRawFloatFromRecFN#(Integer e, Integer s);
  input Bit#(TAdd#(TAdd#(e, s), 1)) io_in;
  Bit#(TAdd#(e, 1)) exp = io_in[e + s - 1 : s - 1];
  Bool isZero = exp[e : e - 2] == 0;
  Bool isSpecial = exp[e : e - 1] == 3;
  method RawFloat#(e, s) out =
    { isSpecial && exp[e - 2], isSpecial && !exp[e - 2], isZero, io_in[e + s],
      {1'd0, exp}, {1'd0, !isZero, io_in[s - 2 : 0]} };
  -- isSigNaNRawFloat: a NaN whose quiet bit is clear
  method Bool isSigNaN = isSpecial && exp[e - 2] && !io_in[s - 2];
endmodule

end Examples.Boom.FPU
