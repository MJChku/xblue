-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.BSV
import XBlue.Sim
/-
  Generic XBlue: parameterized structs, aliases, nested structs, vectors, a
  queue generic in its depth and payload type, and specializations of it that
  match firtool's per-instance modules.
-/

namespace XBlue.Examples.BSV.Generic

-- Bus request and response payloads, generic in their widths.
xblue typedef struct {
  Bool corrupt; Bit#(d) data; Bit#(TDiv#(d, 8)) mask; Bit#(a) address;
  Bit#(s) source; Bit#(z) size; Bit#(3) param; Bit#(3) opcode;
} DemoBusBundleA#(numeric type a, numeric type d, numeric type s, numeric type z);

xblue typedef struct {
  Bool corrupt; Bit#(d) data; Bool denied; Bit#(k) sink;
  Bit#(s) source; Bit#(z) size; Bit#(2) param; Bit#(3) opcode;
} DemoBusBundleD#(numeric type d, numeric type s, numeric type k, numeric type z);

-- one instance: 32-bit addresses, 64-bit data
xblue typedef DemoBusBundleA#(32, 64, 3, 4) DemoBusA;
xblue typedef DemoBusBundleD#(64, 3, 2, 4) DemoBusD;

-- A nested struct
xblue typedef struct { Bool valid; DemoBusA bits; } DemoDecoupledA;

-- Chisel's `Queue(entries)`: two pointers counting down, a `maybe_full` bit
-- and a RAM of `entries` elements of `t`.
xblue module mkDemoQueue#(Integer entries, type t);
  input Bool reset;
  input Bool io_enq_valid;
  input t    io_enq_bits;
  input Bool io_deq_ready;

  Reg#(Bit#(TLog#(entries))) wrap   <- mkReg(0);
  Reg#(Bit#(TLog#(entries))) wrap_1 <- mkReg(0);
  Reg#(Bool) maybe_full <- mkReg(0);
  RegFile#(Bit#(TLog#(entries)), t) ram <- mkRegFileFull;

  Bool ptr_match = wrap == wrap_1;
  Bool empty  = ptr_match && !maybe_full;
  Bool full   = ptr_match && maybe_full;
  Bool do_enq = !full && io_enq_valid;
  Bool do_deq = io_deq_ready && !empty;

  method Bool io_enq_ready = !full;
  method Bool io_deq_valid = !empty;
  method t    io_deq_bits  = ram.sub(wrap_1);

  rule enq (do_enq);
    ram.upd(wrap, io_enq_bits);
    wrap <= wrap - 1;
  endrule
  rule deq (do_deq);
    wrap_1 <= wrap_1 - 1;
  endrule
  rule occupancy (do_enq != do_deq);
    maybe_full <= do_enq;
  endrule
  rule clear (reset);
    wrap <= 0;
    wrap_1 <= 0;
    maybe_full <= False;
  endrule

  schedule (enq ∥ deq ∥ occupancy) ≫ clear;
endmodule

-- firtool's two tile-buffer queues: the A queue never sees `corrupt` on enqueue
xblue module mkQ2_BusBundleA = DemoQueue#(DemoBusA) mkDemoQueue(2) except {io_enq_bits_corrupt};
xblue module mkQ2_BusBundleD = DemoQueue#(DemoBusD) mkDemoQueue(2);

-- Vectors, nested structs and a type-parameterized submodule
xblue module mkVectorDemo;
  input Bool reset;
  input Vector#(4, Bool) io_in;
  input Bit#(2) sel;
  input DemoDecoupledA a;

  DemoQueue#(DemoBusA) q <- mkDemoQueue(4);
  q.reset = reset;
  q.io_enq_valid = a.valid;
  q.io_enq_bits = a.bits;
  q.io_deq_ready = True;

  Reg#(Vector#(4, Bit#(3))) ops <- mkReg(0);

  method Vector#(4, Bool) io_out = vec(io_in[3], io_in[2], io_in[1], io_in[0]);
  method Bool picked = io_in[sel];
  method Bit#(3) op = a.bits.opcode;
  method Bit#(3) lastOp = ops[0];
  method DemoBusA head = q.io_deq_bits except {data, mask};
  method Bool headValid = q.io_deq_valid;
  method DemoBusA literal = DemoBusA { opcode: 6, size: 6, address: 32'h80000040 } except {data};

  -- shift opcodes in at element 0
  rule record (a.valid);
    ops <= vec(a.bits.opcode, ops[0], ops[1], ops[2]);
  endrule

  schedule q.schedule ≫ record;
endmodule

def script : List (List (String × Nat)) :=
  [ [("reset", 1)],
    [("io_in_0", 1), ("io_in_2", 1), ("sel", 2), ("a_valid", 1), ("a_bits_opcode", 4),
     ("a_bits_address", 0x1234)],
    [("io_in_1", 1), ("sel", 2), ("a_valid", 1), ("a_bits_opcode", 6)],
    [] ]

def trace := XBlue.Sim.run mkVectorDemo.design script
def out (k : Nat) (port : String) : Nat := ((trace.getD k []).lookup port).getD 999

-- io_out reverses io_in; picked is io_in[sel]
#guard out 1 "io_out_3" = 1 ∧ out 1 "io_out_1" = 1 ∧ out 1 "io_out_0" = 0 ∧ out 1 "picked" = 1
#guard out 2 "io_out_2" = 1 ∧ out 2 "picked" = 0
-- nested field access, and a vector register shifting at element 0
#guard out 1 "op" = 4 ∧ out 2 "lastOp" = 4 ∧ out 3 "lastOp" = 6
-- the generic queue holds the first beat at its head
#guard out 2 "headValid" = 1 ∧ out 2 "head_opcode" = 4 ∧ out 2 "head_address" = 0x1234
-- struct literal of an alias of a parameterized struct
#guard out 0 "literal_opcode" = 6 ∧ out 0 "literal_size" = 6 ∧ out 0 "literal_address" = 0x80000040

end XBlue.Examples.BSV.Generic
