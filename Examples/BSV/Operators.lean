-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.BSV
import XBlue.Sim
xblue module mkOps;
  input Bit#(8) a;
  input Bit#(8) b;
  method Bit#(8) shr = a >> 2;
  method Bool gt = a > b;
  method Bool le = a <= b;
  method Bool ge = a >= b;
  method Bit#(16) rep = {2{a}};
  method Bit#(12) rep2 = {2{a[1:0], 4'd5}};
  Reg#(Bit#(8)) r <- mkReg(0);
  rule w (a >= b); r <= a >> 1; endrule
  schedule w;
endmodule
def o (a b : Nat) := (XBlue.Sim.run mkOps.design [[("a", a), ("b", b)]]).head!
#guard (o 200 7).lookup "shr" = some 50
#guard (o 200 7).lookup "gt" = some 1 ∧ (o 7 7).lookup "gt" = some 0
#guard (o 7 7).lookup "le" = some 1 ∧ (o 8 7).lookup "le" = some 0
#guard (o 7 7).lookup "ge" = some 1 ∧ (o 6 7).lookup "ge" = some 0
#guard (o 0xab 0).lookup "rep" = some 0xabab
#guard (o 0x03 0).lookup "rep2" = some 0xd75
