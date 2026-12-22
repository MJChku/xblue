-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.BSV
import XBlue.Sim
/-! Writing one field of a struct register or one element of a vector. -/

namespace XBlue.Examples.BSV.FieldWrites

xblue typedef struct { Bit#(4) hi; Bit#(4) lo; } Pair;
xblue typedef struct { Pair p; Bool flag; } Outer;

xblue module mkFieldWrites;
  input Bool go;
  input Bit#(2) i;
  input Bit#(4) v;
  Reg#(Outer) o <- mkReg(0);
  Reg#(Vector#(4, Bit#(4))) vec <- mkReg(0);
  method Bit#(9) out = o;
  method Bit#(16) outv = vec;
  rule fields (go);
    o.p.lo <= v;
    o.flag <= True;
  endrule
  rule element (go);
    vec[i] <= v;
  endrule
  rule first (go);
    vec[0] <= 4'd9;
  endrule
  -- a dynamic index writes every element (each keeps its value unless chosen),
  -- so another write to the vector goes in a later rule
  schedule fields ∥ (element ≫ first);
endmodule

def outs (script : List (List (String × Nat))) := (XBlue.Sim.run mkFieldWrites.design script).getLast!

-- after one cycle with v = 5, i = 2: o = {hi 0, lo 5, flag 1}, vec = {0, 5, 0, 9}
#guard (outs [[("go",1),("i",2),("v",5)], []]).lookup "out" = some ((0 <<< 5) ||| (5 <<< 1) ||| 1)
#guard (outs [[("go",1),("i",2),("v",5)], []]).lookup "outv" = some ((5 <<< 8) ||| 9)

end XBlue.Examples.BSV.FieldWrites
