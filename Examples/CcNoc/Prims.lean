-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.BSV
/-
  The Bluespec library, as the CcNoc design uses it, in XBlue.

  bsc compiles the BSV library to a few Verilog primitives (FIFO1.v, FIFO2.v,
  SizedFIFO.v, BRAM1Load.v, BRAM1BE.v) plus BSV-level glue (SpecialFIFOs,
  BRAM's server adapter, CRegs, DRegs). Each module here is one of them,
  register for register, so a port can be compared with bsc's Verilog state
  by state.

  Two kinds of state:

  * A Verilog primitive reads its registers at the start of the cycle and
    updates them at the clock edge. Here its methods only drive wires
    (`enqW`, `enqD`, `deqW`) and one rule, `commit`, does the update; the
    parent schedules every `commit` after the rules that call the methods.
  * A CReg / EHR (`mkCReg`, `mkBypassFIFO`, `mkPipelineFIFO`, the design's
    `Ehr`) is a plain XBlue register: a write is seen by the rules after it
    in the schedule, exactly the port order bsc imposes.

  Don't-care values (`?` in BSV) are the `AAAA…` pattern bsc's Verilog uses;
  the registers bsc leaves without reset start at it too: their `mkReg`
  value is that pattern, 1100 bits wide, cut to the register's width.
-/

namespace XBlue.Examples.CcNoc



/-- The `AAAA…` pattern (odd bits set) bsc's Verilog gives a don't-care (`?`) of
    width `w`. -/
def dcPattern (w : Nat) : Nat := (List.range w).foldl (fun acc i => if i % 2 == 1 then acc + 2 ^ i else acc) 0
def dc {S : XBlue.Sig} (w : Nat) : XBlue.RExpr S w := .const (BitVec.ofNat w (dcPattern w))
def dc4 {S : XBlue.Sig} : XBlue.RExpr S 4 := dc 4
def dc5 {S : XBlue.Sig} : XBlue.RExpr S 5 := dc 5
def dc26 {S : XBlue.Sig} : XBlue.RExpr S 26 := dc 26
def dc32 {S : XBlue.Sig} : XBlue.RExpr S 32 := dc 32
def dc512 {S : XBlue.Sig} : XBlue.RExpr S 512 := dc 512
def dc513 {S : XBlue.Sig} : XBlue.RExpr S 513 := dc 513
def dc568 {S : XBlue.Sig} : XBlue.RExpr S 568 := dc 568

/-- Signed less-than (BSV `signedLT`). -/
def signedLT {S : XBlue.Sig} {w : Nat} (a b : XBlue.RExpr S w) : XBlue.RExpr S 1 := .cmp .slt a b

/-- Arithmetic right shift (BSV `signedShiftRight`), amount the same width. -/
def signedShiftRight {S : XBlue.Sig} {w : Nat} (a b : XBlue.RExpr S w) : XBlue.RExpr S w :=
  .binop .ashr a b

/-- Each enable bit of `m` widened to the 8 bits of its byte (bit 0 → bits 7:0). -/
def byteMask {S : XBlue.Sig} : {n : Nat} → XBlue.RExpr S n → XBlue.RExpr S (n * 8)
  | 0, _ => .const 0
  | 1, m => cast (by simp [XBlue.sliceWidth]) (XBlue.Expr.repeat_ 8 (XBlue.Expr.slice m 0 0))
  | n + 2, m =>
    have h : (n + 1) * 8 + 8 = (n + 2) * 8 := by omega
    h ▸ XBlue.Expr.concat (byteMask (cast (by simp [XBlue.sliceWidth]) (XBlue.Expr.slice m (n + 1) 1) :
        XBlue.RExpr S (n + 1)))
      (cast (by simp [XBlue.sliceWidth]) (XBlue.Expr.repeat_ 8 (XBlue.Expr.slice m 0 0)) : XBlue.RExpr S 8)

-- FIFO2.v: two entries; `notFull`/`notEmpty` from registers.
xblue module mkFIFO2#(type t);
  Reg#(Bool) full_reg  <- mkReg(1);
  Reg#(Bool) empty_reg <- mkReg(0);
  Reg#(t)    data0_reg <- mkReg(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa);
  Reg#(t)    data1_reg <- mkReg(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa);
  Wire#(Bool) enqW <- mkDWire(0);
  Wire#(t)    enqD <- mkDWire(0);
  Wire#(Bool) deqW <- mkDWire(0);

  method Bool notFull  = full_reg;
  method Bool notEmpty = empty_reg;
  method t    first    = data0_reg;
  method Action enq(t x);
    enqW <= 1;
    enqD <= x;
  endmethod
  method Action deq();
    deqW <= 1;
  endmethod

  rule commit;
    let d0di = (enqW && !empty_reg) || (enqW && deqW && full_reg);
    let d0d1 = deqW && !full_reg;
    let d0h  = (!deqW && !enqW) || (!deqW && empty_reg) || (!enqW && full_reg);
    data0_reg <= (d0di ? enqD : 0) | (d0d1 ? data1_reg : 0) | (d0h ? data0_reg : 0);
    if (enqW && empty_reg) data1_reg <= enqD;
    if (enqW && !deqW) begin
      empty_reg <= 1;
      full_reg  <= !empty_reg;
    end else if (deqW && !enqW) begin
      full_reg  <= 1;
      empty_reg <= !full_reg;
    end
  endrule
endmodule

-- FIFO1.v: one entry.
xblue module mkFIFO1#(type t);
  Reg#(Bool) empty_reg <- mkReg(0);
  Reg#(t)    dout      <- mkReg(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa);
  Wire#(Bool) enqW <- mkDWire(0);
  Wire#(t)    enqD <- mkDWire(0);
  Wire#(Bool) deqW <- mkDWire(0);

  method Bool notFull  = !empty_reg;
  method Bool notEmpty = empty_reg;
  method t    first    = dout;
  method Action enq(t x);
    enqW <= 1;
    enqD <= x;
  endmethod
  method Action deq();
    deqW <= 1;
  endmethod

  rule commit;
    if (enqW) begin
      empty_reg <= 1;
      dout <= enqD;
    end else if (deqW) empty_reg <= 0;
  endrule
endmodule

-- SizedFIFO.v with `depth` ≥ 3 entries: the output register `dout` and a
-- ring of `depth - 1` registers indexed by `cw`-bit pointers.
xblue module mkSizedFIFO#(Integer depth, Integer cw, type t);
  Reg#(Bool)     not_ring_full <- mkReg(1);
  Reg#(Bool)     ring_empty    <- mkReg(1);
  Reg#(Bool)     hasodata      <- mkReg(0);
  Reg#(Bit#(cw)) head          <- mkReg(0);
  Reg#(Bit#(cw)) tail          <- mkReg(0);
  Reg#(t)        dout          <- mkReg(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa);
  Reg#(Vector#(TSub#(depth, 1), t)) arr <- mkReg(0);
  Wire#(Bool) enqW <- mkDWire(0);
  Wire#(t)    enqD <- mkDWire(0);
  Wire#(Bool) deqW <- mkDWire(0);

  method Bool notFull  = not_ring_full;
  method Bool notEmpty = hasodata;
  method t    first    = dout;
  method Action enq(t x);
    enqW <= 1;
    enqD <= x;
  endmethod
  method Action deq();
    deqW <= 1;
  endmethod

  Bit#(cw) last = depth - 2;
  Bit#(cw) nextHead = head == last ? 0 : head + 1;
  Bit#(cw) nextTail = tail == last ? 0 : tail + 1;

  rule commit;
    if (deqW && enqW && !ring_empty) begin
      tail <= nextTail;
      head <= nextHead;
      dout <= arr[head];
    end else if (deqW && enqW && ring_empty) dout <= enqD;
    else if (deqW && !enqW && ring_empty) hasodata <= 0;
    else if (deqW && !enqW && !ring_empty) begin
      head <= nextHead;
      not_ring_full <= 1;
      ring_empty <= nextHead == tail;
      dout <= arr[head];
    end else if (!deqW && enqW && !hasodata) begin
      hasodata <= 1;
      dout <= enqD;
    end else if (!deqW && enqW && hasodata && not_ring_full) begin
      tail <= nextTail;
      ring_empty <= 0;
      not_ring_full <= !(nextTail == head);
    end
    if (enqW && ((deqW && !ring_empty) || (!deqW && hasodata && not_ring_full)))
      arr[tail] <= enqD;
  endrule
endmodule

-- SpecialFIFOs' `mkSizedBypassFIFOF(depth)` for depth ≥ 3 (an unguarded
-- SizedFIFO `ff` behind a bypass: an element enqueued into an empty FIFO
-- can be dequeued in the same cycle, by a later rule). Its two BSV rules,
-- `enqueue` and `dequeue`, are folded into `commit`.
xblue module mkSizedBypassFIFOF#(Integer depth, Integer cw, type t);
  SizedFIFO#(t) ff <- mkSizedFIFO(depth, cw);
  Wire#(Bool) enqW <- mkDWire(0);
  Wire#(t)    enqD <- mkDWire(0);
  Wire#(Bool) deqW <- mkDWire(0);
  Bool empty = !ff.notEmpty;

  method Bool notFull  = ff.notFull;
  method Bool notEmpty = ff.notEmpty || enqW;
  method t    first    = empty ? enqD : ff.first;
  method Action enq(t x);
    enqW <= 1;
    enqD <= x;
  endmethod
  method Action deq();
    deqW <= 1;
  endmethod

  rule commit;
    if (enqW && !(deqW && empty)) ff.enq(enqD);
    if (deqW && !empty) ff.deq();
  endrule
endmodule

-- `mkSizedBypassFIFOF(1)`: the same bypass around FIFO1.v.
xblue module mkBypassFIFOF1#(type t);
  FIFO1#(t) ff <- mkFIFO1;
  Wire#(Bool) enqW <- mkDWire(0);
  Wire#(t)    enqD <- mkDWire(0);
  Wire#(Bool) deqW <- mkDWire(0);
  Bool empty = !ff.notEmpty;

  method Bool notFull  = ff.notFull;
  method Bool notEmpty = ff.notEmpty || enqW;
  method t    first    = empty ? enqD : ff.first;
  method Action enq(t x);
    enqW <= 1;
    enqD <= x;
  endmethod
  method Action deq();
    deqW <= 1;
  endmethod

  rule commit;
    if (enqW && !(deqW && empty)) ff.enq(enqD);
    if (deqW && !empty) ff.deq();
  endrule
endmodule

-- BRAM.bsv's `mkBRAM1Server` (latency 1, an output FIFO of 3): the BRAM
-- core (BRAM1Load.v: `ram` and its read register `dout`), the server
-- adapter's 3-entry bypass FIFO `outData`, the credit counter `cnt` (a
-- request is accepted only while fewer than 3 responses are owed) and the
-- DReg `s1` that marks a request in flight ({valid, response needed}).
-- `put` is a request, `get` takes a response. The adapter's rules
-- `stageReadResponseAlways` and `moveToOutFIFO` keep their names and
-- places; `commit` is the BRAM, the counter's `finalAdd` and the DReg.
xblue module mkBRAM1Server#(Integer aw, type t);
  Reg#(Bit#(2)) s1  <- mkReg(0);
  Reg#(Bit#(3)) cnt <- mkReg(0);
  Reg#(t)    dout   <- mkReg(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa);
  RegFile#(Bit#(aw), t) ram <- mkRegFileFull;
  SizedBypassFIFOF#(t) outData <- mkSizedBypassFIFOF(3, 1);
  Wire#(Bool)     putW    <- mkDWire(0);
  Wire#(Bool)     putWe   <- mkDWire(0);
  Wire#(Bit#(aw)) putAddr <- mkDWire(0);
  Wire#(t)        putData <- mkDWire(0);
  Wire#(Bit#(2))  s1w     <- mkDWire(0);
  Wire#(Bool)     addA    <- mkDWire(0);
  Wire#(Bool)     addB    <- mkDWire(0);

  method Bool rdyPut = cnt < 3;
  method Bool rdyGet = outData.notEmpty;
  method t    resp   = outData.first;
  method Action put(Bool we, Bit#(aw) addr, t data);
    putW <= 1;
    putWe <= we;
    putAddr <= addr;
    putData <= data;
  endmethod
  method Action get();
    outData.deq();
    addB <= 1;
  endmethod

  rule stageReadResponseAlways (putW);
    s1w <= { 1'b1, !putWe };
    if (!putWe) addA <= 1;
  endrule
  rule moveToOutFIFO (s1[1] && (!s1[0] || outData.notFull));
    if (s1[0]) outData.enq(dout);
  endrule
  rule commit;
    s1 <= s1w;
    cnt <= cnt + (addA ? 1 : 0) - (addB ? 1 : 0);
    if (putW) begin
      dout <= putWe ? putData : ram.sub(putAddr);
      if (putWe) ram.upd(putAddr, putData);
    end
  endrule
endmodule

-- `mkBRAM1ServerBE` with `n` byte enables (BRAM1BE.v): a write merges the
-- enabled bytes; a request with no enable is a read and owes a response.
xblue module mkBRAM1ServerBE#(Integer aw, Integer n, type t);
  Reg#(Bit#(2)) s1  <- mkReg(0);
  Reg#(Bit#(3)) cnt <- mkReg(0);
  Reg#(t)    dout   <- mkReg(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa);
  RegFile#(Bit#(aw), t) ram <- mkRegFileFull;
  SizedBypassFIFOF#(t) outData <- mkSizedBypassFIFOF(3, 1);
  Wire#(Bool)     putW    <- mkDWire(0);
  Wire#(Bit#(n))  putWe   <- mkDWire(0);
  Wire#(Bit#(aw)) putAddr <- mkDWire(0);
  Wire#(t)        putData <- mkDWire(0);
  Wire#(Bit#(2))  s1w     <- mkDWire(0);
  Wire#(Bool)     addA    <- mkDWire(0);
  Wire#(Bool)     addB    <- mkDWire(0);

  method Bool rdyPut = cnt < 3;
  method Bool rdyGet = outData.notEmpty;
  method t    resp   = outData.first;
  method Action put(Bit#(n) we, Bit#(aw) addr, t data);
    putW <= 1;
    putWe <= we;
    putAddr <= addr;
    putData <= data;
  endmethod
  method Action get();
    outData.deq();
    addB <= 1;
  endmethod

  rule stageReadResponseAlways (putW);
    s1w <= { 1'b1, putWe == 0 };
    if (putWe == 0) addA <= 1;
  endrule
  rule moveToOutFIFO (s1[1] && (!s1[0] || outData.notFull));
    if (s1[0]) outData.enq(dout);
  endrule
  rule commit;
    let mask = byteMask(putWe);
    let merged = (putData & mask) | (ram.sub(putAddr) & ~mask);
    s1 <= s1w;
    cnt <= cnt + (addA ? 1 : 0) - (addB ? 1 : 0);
    if (putW) begin
      dout <= merged;
      if (putWe != 0) ram.upd(putAddr, merged);
    end
  endrule
endmodule

-- `mkBRAM1Server` whose RAM is outside the design (a memory macro): the
-- request of a cycle is registered (`mem_*`) and the RAM answers it during
-- the next cycle on `rdata` (RAM[mem_addr] before a write there, as a
-- BRAM1Load reads). The read register of BRAM1Load.v is this pair. Main
-- memory (2^26 lines of 512 bits) is too big for an XBlue array, whose
-- semantics is one bit vector.
xblue module mkBRAM1ServerExt#(Integer aw, type t);
  input t rdata;
  Reg#(Bit#(2)) s1  <- mkReg(0);
  Reg#(Bit#(3)) cnt <- mkReg(0);
  Reg#(Bool)     mem_en    <- mkReg(0);
  Reg#(Bool)     mem_we    <- mkReg(0);
  Reg#(Bit#(aw)) mem_addr  <- mkReg(0);
  Reg#(t)        mem_wdata <- mkReg(0);
  SizedBypassFIFOF#(t) outData <- mkSizedBypassFIFOF(3, 1);
  Wire#(Bool)     putW    <- mkDWire(0);
  Wire#(Bool)     putWe   <- mkDWire(0);
  Wire#(Bit#(aw)) putAddr <- mkDWire(0);
  Wire#(t)        putData <- mkDWire(0);
  Wire#(Bit#(2))  s1w     <- mkDWire(0);
  Wire#(Bool)     addA    <- mkDWire(0);
  Wire#(Bool)     addB    <- mkDWire(0);
  t dout = mem_we ? mem_wdata : rdata;

  method Bool rdyPut = cnt < 3;
  method Bool rdyGet = outData.notEmpty;
  method t    resp   = outData.first;
  method Bool memEn = mem_en;
  method Bool memWe = mem_we;
  method Bit#(aw) memAddr = mem_addr;
  method t memWdata = mem_wdata;
  method Action put(Bool we, Bit#(aw) addr, t data);
    putW <= 1;
    putWe <= we;
    putAddr <= addr;
    putData <= data;
  endmethod
  method Action get();
    outData.deq();
    addB <= 1;
  endmethod

  rule stageReadResponseAlways (putW);
    s1w <= { 1'b1, !putWe };
    if (!putWe) addA <= 1;
  endrule
  rule moveToOutFIFO (s1[1] && (!s1[0] || outData.notFull));
    if (s1[0]) outData.enq(dout);
  endrule
  rule commit;
    s1 <= s1w;
    cnt <= cnt + (addA ? 1 : 0) - (addB ? 1 : 0);
    mem_en <= putW;
    if (putW) begin
      mem_we <= putWe;
      mem_addr <= putAddr;
      mem_wdata <= putData;
    end
  endrule
endmodule

end XBlue.Examples.CcNoc
