-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.Lib.Queue
/-
  Decoupled interfaces (XBlue/BSV/Decoupled.lean): `interface Decoupled#(T)`
  and `interface Flipped#(Decoupled#(T))` ports, `p.f = e;` drives,
  `p.fire`, `inst.p.fire`, and `mkConnection` between own ports and
  children's. They elaborate to flat `p_valid`/`p_ready`/`p_bits_*`
  ports. XBlue/Lib/Queue.lean is
  the worked examples; this file checks the rest.
-/

namespace XBlue.Examples.BSV.Decoupled

xblue typedef struct { Bit#(4) tag; Bit#(8) data; } Pkt;

-- A two-deep queue then a one-entry queue, counting the packets delivered
-- and the ones moved between the queues.
xblue module mkPipe;
  input Bool reset;
  interface Flipped#(Decoupled#(Pkt)) io_in;
  interface Decoupled#(Pkt) io_out except {tag};

  Queue#(Pkt)  a <- mkQueue(2);
  Queue1#(Pkt) b <- mkQueue1(0);
  a.reset = reset;
  b.reset = reset;
  mkConnection(io_in, a.io_enq);
  mkConnection(a.io_deq, b.io_enq);
  mkConnection(b.io_deq, io_out);

  Reg#(Bit#(8)) delivered <- mkReg(0);
  Reg#(Bit#(8)) moved     <- mkReg(0);
  Reg#(Bit#(8)) last      <- mkReg(0);
  method Bit#(8) io_delivered = delivered;
  method Bit#(8) io_moved = moved;

  rule deliver (io_out.fire);
    delivered <= delivered + 1;
    last <= io_out.bits.data;
  endrule
  rule move (a.io_deq.fire);
    moved <= moved + 1;
  endrule

  schedule interfaces ≫ (a.schedule ∥ b.schedule ∥ deliver ∥ move);
endmodule

def names : {ws : List Nat} → XBlue.HList (fun _ => String) ws → List String
  | _, .nil => []
  | _, .cons x xs => x :: names xs

-- the flat ports, inputs and outputs in declaration order
example : names mkPipe.design.inpNames =
    ["reset", "io_in_valid", "io_in_bits_data", "io_in_bits_tag", "io_out_ready"] := rfl
example : mkPipe.design.outputs.map (fun o => mkPipe.design.wireNames.get o.2) =
    ["io_in_ready", "io_out_valid", "io_out_bits_data", "io_delivered", "io_moved"] := rfl

-- A pass-through: two own ports connected, the drive read back through `fire`.
xblue module mkWire;
  interface Flipped#(Decoupled#(Bit#(8))) io_in;
  interface Decoupled#(Bit#(8)) io_out;
  mkConnection(io_in, io_out);
  Reg#(Bit#(8)) n <- mkReg(0);
  rule count (io_in.fire);
    n <= n + 1;
  endrule
  schedule count;
endmodule

example : names mkWire.design.inpNames = ["io_in_valid", "io_in_bits", "io_out_ready"] := rfl
example : mkWire.design.outputs.map (fun o => mkWire.design.wireNames.get o.2) =
    ["io_out_valid", "io_out_bits", "io_in_ready"] := rfl

/-- error: io_in.valid is an input of this module -/
#guard_msgs in
xblue module mkBadDrive;
  interface Flipped#(Decoupled#(Bit#(8))) io_in;
  io_in.valid = True;
  schedule interfaces;
endmodule

/-- error: io_out is a consumer port; a sink here is a plain `Decoupled` one -/
#guard_msgs in
xblue module mkBadSink;
  interface Flipped#(Decoupled#(Bit#(8))) io_in;
  interface Flipped#(Decoupled#(Bit#(8))) io_out;
  mkConnection(io_in, io_out);
  schedule interfaces;
endmodule

/-- error: io_out.valid is read but never driven -/
#guard_msgs in
xblue module mkUndriven;
  interface Decoupled#(Bit#(8)) io_out;
  Reg#(Bit#(8)) n <- mkReg(0);
  rule count (io_out.fire);
    n <= n + 1;
  endrule
  schedule count;
endmodule

/-- error: an interface is `Decoupled#(T)` or `Flipped#(Decoupled#(T))` -/
#guard_msgs in
xblue module mkBadType;
  interface Bit#(8) io_x;
  schedule interfaces;
endmodule

end XBlue.Examples.BSV.Decoupled
