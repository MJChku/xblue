-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.BSV
/-
  Chisel's `Queue`.

  `mkQueue#(entries, t)`, `entries` ≥ 2: a RAM of `entries` elements of `t`,
  an enqueue and a dequeue pointer, and `maybe_full` to tell full from empty
  when the pointers meet. The RAM is read combinationally at the dequeue
  pointer (firtool's `ram_NxW` macro); enqueue, dequeue and the occupancy
  update all read the cycle-start state; reset then clears the pointers.
  RAM writes are not gated by reset, as in the SV.

  `mkQueue1#(flow, t)`: Chisel's `Queue(1)`, one entry in a register and a
  `full` bit. With `flow` = 1 an empty queue hands an enqueued element
  straight to a ready consumer (`io_deq_valid` follows `io_enq_valid`, and
  the element is stored only if it is not taken).

  Both take a `Flipped#(Decoupled#(t)) io_enq` and give a `Decoupled#(t)
  io_deq` (flat ports `io_enq_valid`, `io_enq_bits_*`, `io_enq_ready`, …;
  see XBlue/BSV/Decoupled.lean); a parent binds them field by field
  (`q.io_enq_valid = …;`) or whole (`mkConnection(src, q.io_enq);`).

  (Output methods read `Integer` parameters through named values: the front
  end elaborates a design's outputs without the parameters in scope.)
-/

xblue module mkQueue#(Integer entries, type t);
  input Bool reset;
  interface Flipped#(Decoupled#(t)) io_enq;
  interface Decoupled#(t)           io_deq;

  Reg#(Bit#(TLog#(entries))) enq_ptr    <- mkReg(0);
  Reg#(Bit#(TLog#(entries))) deq_ptr    <- mkReg(0);
  Reg#(Bool)                 maybe_full <- mkReg(0);
  RegFile#(Bit#(TLog#(entries)), t) ram <- mkRegFileFull;

  Bool ptr_match = enq_ptr == deq_ptr;
  Bool empty  = ptr_match && !maybe_full;
  Bool full   = ptr_match && maybe_full;
  -- pointers wrap after the last entry
  function Bit#(TLog#(entries)) next(Bit#(TLog#(entries)) p) = p == entries - 1 ? 0 : p + 1;

  io_enq.ready = !full;
  io_deq.valid = !empty;
  io_deq.bits  = ram.sub(deq_ptr);
  Bool do_enq = io_enq.fire;
  Bool do_deq = io_deq.fire;

  rule enq (do_enq);
    ram.upd(enq_ptr, io_enq.bits);
    enq_ptr <= next(enq_ptr);
  endrule
  rule deq (do_deq);
    deq_ptr <= next(deq_ptr);
  endrule
  rule occupancy (do_enq != do_deq);
    maybe_full <= do_enq;
  endrule
  rule clear (reset);
    enq_ptr <= 0;
    deq_ptr <= 0;
    maybe_full <= False;
  endrule

  schedule (enq ∥ deq ∥ occupancy) ≫ clear;
endmodule

xblue module mkQueue1#(Integer flow, type t);
  input Bool reset;
  interface Flipped#(Decoupled#(t)) io_enq;
  interface Decoupled#(t)           io_deq;

  Reg#(t)    ram  <- mkRegU;
  Reg#(Bool) full <- mkReg(0);

  Bool deq_valid = flow == 1 ? io_enq.valid || full : full;
  t    deq_bits  = flow == 1 ? (full ? ram : io_enq.bits) : ram;
  io_enq.ready = !full;
  io_deq.valid = deq_valid;
  io_deq.bits  = deq_bits;
  -- with `flow`, a beat taken straight through is not stored
  Bool do_enq = io_enq.fire && (flow == 1 ? !io_deq.ready : True);
  -- the stored entry leaves
  Bool do_deq = io_deq.ready && full;

  rule enq (do_enq);
    ram <= io_enq.bits;
  endrule
  rule occupancy (do_enq != do_deq);
    full <= do_enq;
  endrule
  rule clear (reset);
    full <= False;
  endrule

  schedule (enq ∥ occupancy) ≫ clear;
endmodule

/-
  `mkQueueBank#(ib, pb, w, depths)`: one FIFO of `w`-bit entries per id of
  `ib` bits, as a `Vec` of Chisel `Queue`s indexed by an AXI id (the user
  yanker's per-id echo queues, the deinterleaver's per-id beat queues).
  FIFO `k` holds up to `depths` digit k (a hex digit, id 0 lowest; at most
  2^pb); a FIFO of depth 0 does not exist: it is never ready and shows a
  zero head. Each FIFO behaves as `mkQueue(depth)` (depth 1 as
  `mkQueue1(0)`): its pointers wrap after its last entry.

  Storage is one slot register per (id, entry). A slot past its FIFO's depth
  is never written and pointer bits past the depth are always 0, so
  synthesis removes them: the bank costs what its FIFOs hold. Reads choose
  through balanced trees on the index bits (a head is slot {id, pointer}).
  `headAt(id)` is the same value read the other way round: each FIFO's entry
  at its own dequeue pointer (a register) first, then the FIFO by `id`, so
  `id` does not wait for a pointer to be selected. It is one level shallower
  per pointer bit when `id` arrives late (the user yanker's response id),
  but ABC maps it to more cells inside the deinterleaver, which registers
  the head, so that one keeps `head`.

  One enqueue (`enq_valid` at `enq_id`) and one dequeue (`deq_ready` at
  `deq_id`) per cycle; `canEnq(id)`, `nonEmpty(id)`, `head(id)` and `headAt(id)` read the
  cycle-start state. The bank's whole schedule runs in a parent's update
  phase (its `decide` rule only feeds its own updates).
-/
xblue module mkQueueBank#(numeric type ib, numeric type pb, numeric type w, Integer depths);
  input Bool reset;
  input Bool     enq_valid;
  input Bit#(ib) enq_id;
  input Bit#(w)  enq_bits;
  input Bool     deq_ready;
  input Bit#(ib) deq_id;

  Reg#(Vector#(TExp#(ib), Bit#(pb)))          enq_ptr    <- mkReg(0);
  Reg#(Vector#(TExp#(ib), Bit#(pb)))          deq_ptr    <- mkReg(0);
  Reg#(Bit#(TExp#(ib)))                       maybe_full <- mkReg(0);
  Reg#(Bit#(TMul#(TExp#(TAdd#(ib, pb)), w))) ram        <- mkRegU;   -- slot k·2^pb + j

  Vector#(TExp#(ib), Bit#(4)) depth = depths;
  -- the pointer bits FIFO k uses: those of depth - 1
  function Bit#(4) smear(Bit#(4) f) = f | {1'b0, f[3:1]} | {2'b0, f[3:2]} | {3'b0, f[3]};
  function Bit#(pb) ptrMask(Integer k) = smear(depth[k] - 1)[pb - 1 : 0];
  -- (a power-of-two depth wraps by the mask alone; the choice is a constant)
  function Bit#(pb) next(Integer k, Bit#(pb) p) = zeroExtend(ptrMask(k)) == depth[k] - 1
    ? (p + 1) & ptrMask(k)
    : (zeroExtend(p) == depth[k] - 1 ? 0 : p + 1) & ptrMask(k);
  function Bool fullAt(Integer k)  = enq_ptr[k] == deq_ptr[k] && maybe_full[k];
  function Bool emptyAt(Integer k) = enq_ptr[k] == deq_ptr[k] && !maybe_full[k];
  function Bit#(w) slot(Integer s) = ram[s * w + w - 1 : s * w];
  -- FIFO `id`'s state, through a tree on its bits (b bits left, from FIFO k)
  function Bool canEnqBy(Bit#(ib) id, Integer b, Integer k) = b == 0
    ? depth[k] != 0 && !fullAt(k)
    : (id[b - 1] ? canEnqBy(id, b - 1, k + 2 ** (b - 1)) : canEnqBy(id, b - 1, k));
  function Bool nonEmptyBy(Bit#(ib) id, Integer b, Integer k) = b == 0
    ? depth[k] != 0 && !emptyAt(k)
    : (id[b - 1] ? nonEmptyBy(id, b - 1, k + 2 ** (b - 1)) : nonEmptyBy(id, b - 1, k));
  function Bit#(pb) deqPtrBy(Bit#(ib) id, Integer b, Integer k) = b == 0
    ? deq_ptr[k]
    : (id[b - 1] ? deqPtrBy(id, b - 1, k + 2 ** (b - 1)) : deqPtrBy(id, b - 1, k));
  -- slot `x` of the RAM, through a tree on its bits (b bits left, from slot s)
  function Bit#(w) slotBy(Bit#(TAdd#(ib, pb)) x, Integer b, Integer s) = b == 0
    ? slot(s)
    : (x[b - 1] ? slotBy(x, b - 1, s + 2 ** (b - 1)) : slotBy(x, b - 1, s));
  -- entry `p` of the FIFO whose slots start at `s` (b pointer bits left)
  function Bit#(w) entryBy(Bit#(pb) p, Integer b, Integer s) = b == 0
    ? slot(s)
    : (p[b - 1] ? entryBy(p, b - 1, s + 2 ** (b - 1)) : entryBy(p, b - 1, s));
  -- FIFO k's entry at its dequeue pointer, chosen by `id` (b bits left)
  function Bit#(w) headAtBy(Bit#(ib) id, Integer b, Integer k) = b == 0
    ? (depth[k] != 0 ? entryBy(deq_ptr[k], pb, k * 2 ** pb) : 0)
    : (id[b - 1] ? headAtBy(id, b - 1, k + 2 ** (b - 1)) : headAtBy(id, b - 1, k));
  function Bool presentBy(Bit#(ib) id, Integer b, Integer k) = b == 0
    ? depth[k] != 0
    : (id[b - 1] ? presentBy(id, b - 1, k + 2 ** (b - 1)) : presentBy(id, b - 1, k));

  method Bool    canEnq(Bit#(ib) id)   = canEnqBy(id, ib, 0);
  method Bool    nonEmpty(Bit#(ib) id) = nonEmptyBy(id, ib, 0);
  -- the head of FIFO `id`: slot {id, its dequeue pointer}
  method Bit#(w) head(Bit#(ib) id) =
    presentBy(id, ib, 0) ? slotBy({id, deqPtrBy(id, ib, 0)}, ib + pb, 0) : 0;
  -- the same value, each FIFO's head first (see the header)
  method Bit#(w) headAt(Bit#(ib) id) = headAtBy(id, ib, 0);

  -- this cycle's enqueue and dequeue, decided once (`decide`), and FIFO k's part in them
  Wire#(Bool)     enqs    <- mkDWire(0);
  Wire#(Bit#(ib)) enqId   <- mkDWire(0);
  Wire#(Bit#(w))  enqBits <- mkDWire(0);
  Wire#(Bool)     deqs    <- mkDWire(0);
  Wire#(Bit#(ib)) deqId   <- mkDWire(0);
  -- FIFO k's enqueue pointer, one-hot: the slot it writes
  function Bit#(TExp#(pb)) enqSlot(Integer k) = 1 << (zeroExtend(enq_ptr[k]) : Bit#(TExp#(pb)));
  function Bool enqAt(Integer k) = enqs && enqId == k && depth[k] != 0 && !fullAt(k);
  function Bool deqAt(Integer k) = deqs && deqId == k && depth[k] != 0 && !emptyAt(k);

  rule decide;
    enqs <= enq_valid;
    enqId <= enq_id;
    enqBits <= enq_bits;
    deqs <= deq_ready;
    deqId <= deq_id;
  endrule
  rule step;
    for (Integer k = 0; k < 2 ** ib; k = k + 1) begin
      if (enqAt(k)) enq_ptr[k * pb + pb - 1 : k * pb] <= next(k, enq_ptr[k]);
      if (deqAt(k)) deq_ptr[k * pb + pb - 1 : k * pb] <= next(k, deq_ptr[k]);
      if (enqAt(k) != deqAt(k)) maybe_full[k:k] <= enqAt(k);
      for (Integer j = 0; j < 2 ** pb; j = j + 1)
        if (enqAt(k) && enqSlot(k)[j])
          ram[(k * 2 ** pb + j) * w + w - 1 : (k * 2 ** pb + j) * w] <= enqBits;
    end
  endrule
  rule clear (reset);
    enq_ptr <= 0;
    deq_ptr <= 0;
    maybe_full <= 0;
  endrule

  schedule decide ≫ step ≫ clear;
endmodule
