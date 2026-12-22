-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.BSV
import XBlue.Sim
/-! A shift amount of any width, as in Bluespec: `4'hF << pc[2:1]`. A
    narrower amount is zero-extended; a wider one shifts the value
    zero-extended to the amount's width and keeps the low bits, so a large
    amount gives 0. When the widths agree the shift is the plain `binop`. -/

namespace XBlue.Examples.BSV.Shifts

xblue module mkShifts;
  input Bit#(39) pc;
  input Bit#(8) x;
  input Bit#(16) big;
  method Bit#(4) mask = 4'hF << pc[2:1];
  method Bit#(8) down = x >> pc[1:0];
  method Bit#(8) wide = x << big;
  method Bit#(8) wide_r = x >> big;
  method Bit#(8) same = x << x;
  schedule interfaces;
endmodule

def o (pc x big : Nat) :=
  (XBlue.Sim.run mkShifts.design [[("pc", pc), ("x", x), ("big", big)]]).head!

#guard (o 0b110 0 0).lookup "mask" = some 0x8
#guard (o 0b010 0 0).lookup "mask" = some 0xe
#guard (o 3 0xf0 0).lookup "down" = some 0x1e
#guard (o 0 0x81 1).lookup "wide" = some 0x02
#guard (o 0 0x81 256).lookup "wide" = some 0
#guard (o 0 0x81 7).lookup "wide_r" = some 1
#guard (o 0 0x81 0x8001).lookup "wide_r" = some 0
#guard (o 0 3 3).lookup "same" = some 0x18

-- equal widths: exactly the shift the front end built before
example : mkShifts.interfaces.writes[4]? =
    some (XBlue.Common.putW mkShifts.same
      (.binop .shl (.var (.inp mkShifts.x)) (.var (.inp mkShifts.x)))) := rfl

end XBlue.Examples.BSV.Shifts
