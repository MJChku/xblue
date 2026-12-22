-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.BSV
/-
  Where `≫` costs logic depth. `produce` writes `r`; `consume` reads `r`.

  * `produce ≫ consume`: `consume` sees `produce`'s new `r` this cycle
    (forwarding), so its adder sits after `produce`'s adder and mux.
  * `consume ≫ produce`: `consume` reads the cycle-start `r`; the two adders
    are side by side.

  Two rules that both read and write the same register forward in either
  order. `tools/depth.py` reports the difference.
-/

namespace XBlue.Examples.BSV

xblue module mkForwarding;
  input Bool go;
  Reg#(Bit#(8)) r <- mkReg(0);
  Reg#(Bit#(8)) s <- mkReg(0);
  method Bit#(8) out = s;
  rule produce (go); r <= r + 1; endrule
  rule consume;      s <= s + r; endrule
  schedule produce ≫ consume;
endmodule

xblue module mkReaderFirst;
  input Bool go;
  Reg#(Bit#(8)) r <- mkReg(0);
  Reg#(Bit#(8)) s <- mkReg(0);
  method Bit#(8) out = s;
  rule produce (go); r <= r + 1; endrule
  rule consume;      s <= s + r; endrule
  schedule consume ≫ produce;
endmodule

end XBlue.Examples.BSV
