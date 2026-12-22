-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.BSV

/-
  Rules across a module hierarchy. Two counters with their own rules and
  schedule. The parent's schedule names `a`'s rules one by one, interleaving
  them with its own (`a.tick` runs before `relay`, which reads `a`'s new
  count in the same cycle), and places `b`'s whole schedule as one step.
  Everything flattens into one design; each rule appears exactly once.
-/
namespace XBlue.Examples.BSV

xblue module mkCounter;
  Reg#(Bit#(4)) count <- mkReg(0);
  Wire#(Bool)   bump  <- mkDWire(0);
  method Bit#(4) value = count;
  method Action request();
    bump <= 1;
  endmethod
  rule tick (bump);
    count <= count + 1;
  endrule
  rule wrap (count == 4'd15);
    count <= 0;
  endrule
  schedule tick ≫ wrap;
endmodule

xblue module mkPair;
  input Bool go;
  Counter a <- mkCounter;
  Counter b <- mkCounter;
  Reg#(Bool) full <- mkReg(0);
  method Bit#(4) io_a = a.value;
  method Bit#(4) io_b = b.value;
  rule start (go);
    a.request();
  endrule
  rule relay (a.value == 4'd3);
    b.request();
  endrule
  rule note;
    full <= b.value == 4'd15;
  endrule
  schedule start ≫ a.tick ≫ relay ≫ b.schedule ≫ a.wrap ≫ note;
endmodule

/-- The flattened order: `interfaces` first, then the rules as placed. -/
example : mkPair.design.sched =
    .seq (.rule "interfaces" mkPair.interfaces)
      (.seq (.seq (.seq (.seq (.seq (.rule "start" mkPair.rules.start)
        (.rule "a.tick" mkPair.rules.a.tick)) (.rule "relay" mkPair.rules.relay))
        (.seq (.rule "b.tick" mkPair.rules.b.tick) (.rule "b.wrap" mkPair.rules.b.wrap)))
        (.rule "a.wrap" mkPair.rules.a.wrap)) (.rule "note" mkPair.rules.note)) := rfl

end XBlue.Examples.BSV
