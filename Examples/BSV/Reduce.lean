-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.BSV
import XBlue.Sim
/-! Reduction operators: `^x` (parity), `&x`, `|x`, and Bluespec's
    `reduceXor`/`reduceAnd`/`reduceOr`. -/

namespace XBlue.Examples.BSV.Reduce

xblue module mkReduce;
  input Bit#(8) a;
  method Bool par = ^a;
  method Bool par_lo = reduceXor(a[6:0]);
  method Bool all = &a;
  method Bool all_lo = reduceAnd(a[3:0]);
  method Bool any = |a;
  method Bool none = !(|a);
  method Bool any_hi = reduceOr(a[7:4]);
  schedule interfaces;
endmodule

def o (a : Nat) := (XBlue.Sim.run mkReduce.design [[("a", a)]]).head!

#guard (o 0b10110001).lookup "par" = some 0
#guard (o 0b10110011).lookup "par" = some 1
#guard (o 0b10110011).lookup "par_lo" = some 0
#guard (o 0xff).lookup "all" = some 1 ∧ (o 0xfe).lookup "all" = some 0
#guard (o 0x0f).lookup "all_lo" = some 1 ∧ (o 0xf7).lookup "all_lo" = some 0
#guard (o 0).lookup "any" = some 0 ∧ (o 0x40).lookup "any" = some 1
#guard (o 0).lookup "none" = some 1 ∧ (o 0x40).lookup "none" = some 0
#guard (o 0x0f).lookup "any_hi" = some 0 ∧ (o 0x10).lookup "any_hi" = some 1

end XBlue.Examples.BSV.Reduce
