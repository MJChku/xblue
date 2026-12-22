-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.BSV
import XBlue.Sim
/-! Compile-time `Integer`s: `%`, `fromInteger`, `valueOf`, and comparisons
    (with `!`, `&&`, `||`) used as Bool values. -/

namespace XBlue.Examples.BSV.IntegerOps

xblue module mkIntOps#(Integer entries, numeric type n);
  input Bit#(4) i;
  Integer half = entries / 2;
  Bool odd = entries % 2 == 1;
  Bit#(4) last = fromInteger(entries - 1);
  method Bool is_odd = odd;
  method Bool small = entries < 8 && !(entries == 0);
  method Bool big = entries >= 8 || valueOf(n) > 4;
  method Bit#(4) wrap = fromInteger((entries + 3) % entries);
  method Bit#(4) top = last;
  method Bit#(4) n_out = fromInteger(valueOf(n));
  method Bool at_half = i == fromInteger(half);
  method Bool sel = (entries % 3 == 1) ? i[0] == 1 : i[1] == 1;
  schedule interfaces;
endmodule

xblue module mkIntOps4 = IntOps mkIntOps(4, 3);
xblue module mkIntOps5 = IntOps mkIntOps(5, 3);
xblue module mkIntOps12 = IntOps mkIntOps(12, 3);

def o4 (i : Nat) := (XBlue.Sim.run mkIntOps4.design [[("i", i)]]).head!
def o5 (i : Nat) := (XBlue.Sim.run mkIntOps5.design [[("i", i)]]).head!
def o12 (i : Nat) := (XBlue.Sim.run mkIntOps12.design [[("i", i)]]).head!

#guard (o5 0).lookup "is_odd" = some 1 ∧ (o12 0).lookup "is_odd" = some 0
#guard (o5 0).lookup "small" = some 1 ∧ (o12 0).lookup "small" = some 0
#guard (o5 0).lookup "big" = some 0 ∧ (o12 0).lookup "big" = some 1
#guard (o5 0).lookup "wrap" = some 3 ∧ (o12 0).lookup "wrap" = some 3
#guard (o5 0).lookup "top" = some 4 ∧ (o12 0).lookup "top" = some 11
#guard (o5 0).lookup "n_out" = some 3
#guard (o5 2).lookup "at_half" = some 1 ∧ (o12 6).lookup "at_half" = some 1
#guard (o5 3).lookup "at_half" = some 0
-- 4 % 3 = 1 picks bit 0 of i; 5 % 3 = 2 picks bit 1
#guard (o4 1).lookup "sel" = some 1 ∧ (o4 2).lookup "sel" = some 0
#guard (o5 2).lookup "sel" = some 1 ∧ (o5 1).lookup "sel" = some 0

end XBlue.Examples.BSV.IntegerOps
