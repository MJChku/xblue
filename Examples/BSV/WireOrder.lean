-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.BSV
/-
  The wire-order check. A wire holds its default until a rule writes it in
  the cycle, so a rule scheduled before the writer (earlier in a `≫` chain,
  or on the other side of a `∥`) reads the default. The front end warns,
  naming the rule, the wire and the writer, also through a value, a
  submodule's schedule and an `Action` method. `interfaces` runs first
  unless the schedule places it.
-/

namespace XBlue.Examples.BSV.WireOrder

xblue module mkChild;
  Wire#(Bit#(1)) rdy <- mkDWire(0);
  Reg#(Bit#(4)) c <- mkReg(0);
  Bit#(4) nxt = c + zeroExtend(rdy);
  method Bit#(4) count = c;
  method Action poke(Bit#(1) v);
    rdy <= v;
  endmethod
  rule step;
    c <= nxt;
  endrule
  schedule step;
endmodule

/--
warning: mkLate: rule s reads wire w, which b writes on the other side of ∥; s reads the wire's default, not b's value. Schedule b first.
---
warning: mkLate: rule a reads wire w, which b writes later in the ≫ chain; a reads the wire's default, not b's value. Schedule b first.
---
warning: mkLate: rule ch.step reads wire ch_rdy, which p writes later in the ≫ chain; ch.step reads the wire's default, not p's value. Schedule p first.
---
warning: mkLate: rule interfaces reads wire w, which b writes later in the ≫ chain; interfaces reads the wire's default, not b's value. Schedule b first.
-/
#guard_msgs in
xblue module mkLate;
  input Bool go;
  Wire#(Bit#(4)) w <- mkDWire(0);
  Reg#(Bit#(4)) r <- mkReg(0);
  Reg#(Bit#(4)) q <- mkReg(0);
  Child ch <- mkChild;
  Bit#(4) v = w + 1;
  method Bit#(4) io_w = w;
  rule a;
    r <= v;
  endrule
  rule b (go);
    w <= r;
  endrule
  rule p;
    ch.poke(1);
  endrule
  rule s;
    q <= w;
  endrule
  schedule a ≫ (b ∥ s) ≫ ch.schedule ≫ p;
endmodule

-- writers first: no warning
#guard_msgs in
xblue module mkOrdered;
  input Bool go;
  Wire#(Bit#(4)) w <- mkDWire(0);
  Reg#(Bit#(4)) r <- mkReg(0);
  Reg#(Bit#(4)) q <- mkReg(0);
  Child ch <- mkChild;
  Bit#(4) v = w + 1;
  method Bit#(4) io_w = w;
  rule a;
    r <= v;
  endrule
  rule b (go);
    w <= r;
  endrule
  rule p;
    ch.poke(1);
  endrule
  rule s;
    q <= w;
  endrule
  schedule b ≫ interfaces ≫ (a ∥ s) ≫ p ≫ ch.schedule;
endmodule

/--
error: mkStrict: rule a reads wire w, which b writes later in the ≫ chain; a reads the wire's default, not b's value. Schedule b first.
-/
#guard_msgs in
set_option xblue.wireOrder.error true in
xblue module mkStrict;
  Wire#(Bit#(4)) w <- mkDWire(0);
  Reg#(Bit#(4)) r <- mkReg(0);
  method Bit#(4) out = r;
  rule a;
    r <= w;
  endrule
  rule b;
    w <= r + 1;
  endrule
  schedule interfaces ≫ a ≫ b;
endmodule

end XBlue.Examples.BSV.WireOrder
