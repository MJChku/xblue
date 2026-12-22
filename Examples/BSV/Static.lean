-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.BSV
import XBlue.Sim
xblue typedef struct { Bit#(4) a; Bit#(4) b; } P;
xblue module mkK2#(Integer rtype);
  input Bit#(3) i;
  input Bit#(5) j;
  Integer depth = 6;
  Integer bits = clog2(depth);
  Reg#(Vector#(6, P)) v <- mkReg(0);
  Reg#(Bit#(3)) cnt <- mkReg(0);
  method Bit#(4) out_b = v[i].b;
  method Bit#(4) out_wide = v[j].a;
  method Bit#(2) out_rt = rtype;
  method Bit#(4) out_bits = bits;
  rule fill; v[cnt] <= P { a: zeroExtend(cnt), b: zeroExtend(cnt) + 8 }; cnt <= cnt + 1; endrule
  schedule fill;
endmodule
xblue module mkK2top = K2 mkK2(2);
def o (n : Nat) (inp : List (String × Nat)) := (XBlue.Sim.run mkK2top.design (List.replicate n [] ++ [inp])).getLast!
#guard (o 6 [("i",3)]).lookup "out_b" = some 11
#guard (o 6 [("i",7)]).lookup "out_b" = some 8
#guard (o 6 [("j",4)]).lookup "out_wide" = some 4
#guard (o 6 [("j",20)]).lookup "out_wide" = some 0
#guard (o 0 []).lookup "out_rt" = some 2
#guard (o 0 []).lookup "out_bits" = some 3
