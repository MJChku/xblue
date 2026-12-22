-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.BSV
import XBlue.Sim
/-! A field of a field of a function parameter (`s.uop.prs1`), and
    `e with { f = v, … }` on any struct value in an expression, with nested
    fields (`uop.prs1 = …`). -/

namespace XBlue.Examples.BSV.Fields

xblue typedef struct { Bit#(6) prs1; Bit#(6) prs2; Bool valid; } Uop;
xblue typedef struct { Uop uop; Bit#(3) tag; } Slot;

xblue module mkFields;
  input Slot s_in;
  input Bit#(6) p;
  function Bit#(6) prs1Of(Slot s) = s.uop.prs1;
  function Bool ready(Slot s) = s.uop.valid && s.uop.prs2 == p;
  function Slot retag(Slot s, Bit#(3) t) = s with { tag = t };
  Reg#(Slot) r <- mkReg(0);
  method Bit#(6) prs1 = prs1Of(s_in);
  method Bool rdy = ready(s_in);
  method Bit#(16) retagged = retag(s_in, 3'd5);
  method Bit#(16) bumped = s_in with { uop.prs1 = p, tag = 3'd1 };
  method Bit#(6) moved = (s_in with { uop.prs2 = p }).uop.prs2;
  method Bit#(16) held = r;
  rule capture; r <= s_in with { uop.valid = False }; endrule
  schedule interfaces ≫ capture;
endmodule

-- Slot = {uop = {prs1 [15:10], prs2 [9:4], valid [3]}, tag [2:0]}
def slot (prs1 prs2 valid tag : Nat) : Nat := prs1 * 1024 + prs2 * 16 + valid * 8 + tag

def drive (s p : Nat) : List (String × Nat) :=
  [("s_in_uop_prs1", s / 1024), ("s_in_uop_prs2", s / 16 % 64), ("s_in_uop_valid", s / 8 % 2),
   ("s_in_tag", s % 8), ("p", p)]
def o (s p : Nat) := (XBlue.Sim.run mkFields.design [drive s p]).head!

#guard (o (slot 9 4 1 2) 4).lookup "prs1" = some 9
#guard (o (slot 9 4 1 2) 4).lookup "rdy" = some 1 ∧ (o (slot 9 4 0 2) 4).lookup "rdy" = some 0
#guard (o (slot 9 4 1 2) 4).lookup "retagged" = some (slot 9 4 1 5)
#guard (o (slot 9 4 1 2) 33).lookup "bumped" = some (slot 33 4 1 1)
#guard (o (slot 9 4 1 2) 33).lookup "moved" = some 33
#guard ((XBlue.Sim.run mkFields.design [drive (slot 9 4 1 2) 0, []]).getLast!).lookup "held" =
  some (slot 9 4 0 2)

end XBlue.Examples.BSV.Fields
