-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.CcNoc.Prims
/-
  The test driver: a 4-stage pipelined RV32I core (pipelined.bsv, RVUtil.bsv).

      fetch → f2d → decode → d2e → execute → e2w → writeback

  Fetch predicts with a 64-entry BTB; execute redirects on a misprediction
  and flips the epoch, so younger instructions are squashed there; a
  scoreboard stalls decode on registers still being written. Memory and
  MMIO requests leave through one-entry bypass FIFOs (`toImem`, `toDmem`,
  `toMMIO`) and come back through `fromImem`, `fromDmem`, `fromMMIO`.

  bsc's EHRs (`pc`, `epoch`, `scoreboard`) are plain registers here: the
  rules run in bsc's order (writeback ≫ execute ≫ fetch ≫ decode), so a later
  port sees an earlier one's write. The register file and the BTB are
  arrays, which read the start of the cycle, plus the one write of the cycle
  forwarded (`rfW…`, `btbW…`), which is what their EHR ports do.

  Not ported: the Konata pipeline log ($fopen/$fdisplay); its counters
  `fresh_id`/`commit_id` and FIFOs `retired`/`squashed` are kept, since they
  take part in the schedule.
-/

namespace XBlue.Examples.CcNoc

xblue typedef struct { Bit#(4) byte_en; Bit#(32) addr; Bit#(32) data; } Mem;
xblue typedef struct { Bool valid; Mem v; } MaybeMem;
xblue typedef struct { Bit#(32) pc; Bit#(32) ppc; Bit#(1) epoch; Bit#(48) k_id; } F2D;
xblue typedef struct {
  Bool legal; Bool valid_rs1; Bool valid_rs2; Bool valid_rd;
  Bit#(4) immediateType;     -- Maybe#(ImmediateType): {valid, ImmI..ImmJ}
  Bit#(32) inst;
} DecodedInst;
xblue typedef struct {
  DecodedInst dinst; Bit#(32) pc; Bit#(32) ppc; Bit#(1) epoch;
  Bit#(32) rv1; Bit#(32) rv2; Bit#(48) k_id;
} D2E;
xblue typedef struct { Bool isUnsigned; Bit#(2) size; Bit#(2) offset; Bool mmio; } MemBusiness;
xblue typedef struct { MemBusiness mem_business; Bit#(32) data; DecodedInst dinst; Bit#(48) k_id; } E2W;

xblue module mkPipelined;
  input Bit#(2) coreId;

  Reg#(MaybeMem) toImem_rv   <- mkReg(0);
  Reg#(MaybeMem) fromImem_rv <- mkReg(0);
  Reg#(MaybeMem) toDmem_rv   <- mkReg(0);
  Reg#(MaybeMem) fromDmem_rv <- mkReg(0);
  Reg#(MaybeMem) toMMIO_rv   <- mkReg(0);
  Reg#(MaybeMem) fromMMIO_rv <- mkReg(0);
  FIFO2#(F2D) f2d <- mkFIFO2;
  FIFO2#(D2E) d2e <- mkFIFO2;
  FIFO2#(E2W) e2w <- mkFIFO2;
  FIFO2#(Bit#(48)) retired  <- mkFIFO2;
  FIFO2#(Bit#(48)) squashed <- mkFIFO2;
  Reg#(Bit#(32)) pc         <- mkReg(0);
  Reg#(Bit#(1))  epoch      <- mkReg(0);
  Reg#(Bit#(32)) scoreboard <- mkReg(0);
  Reg#(Bit#(32)) count      <- mkReg(0);
  Reg#(Bit#(48)) fresh_id   <- mkReg(0);
  Reg#(Bit#(48)) commit_id  <- mkReg(0);
  Reg#(Bool)     starting   <- mkReg(1);
  RegFile#(Bit#(5), Bit#(32)) rf <- mkRegFileFull;
  Wire#(Bool)     rfW     <- mkDWire(0);
  Wire#(Bit#(5))  rfWIdx  <- mkDWire(0);
  Wire#(Bit#(32)) rfWData <- mkDWire(0);
  RegFile#(Bit#(6), Bool)     btb_valid  <- mkRegFileFull;
  RegFile#(Bit#(6), Bit#(5))  btb_tag    <- mkRegFileFull;
  RegFile#(Bit#(6), Bit#(32)) btb_target <- mkRegFileFull;
  Wire#(Bool)     btbW      <- mkDWire(0);
  Wire#(Bool)     btbWTaken <- mkDWire(0);
  Wire#(Bit#(6))  btbWIdx   <- mkDWire(0);
  Wire#(Bit#(5))  btbWTag   <- mkDWire(0);
  Wire#(Bit#(32)) btbWTarget <- mkDWire(0);

  ---- decoding (RVUtil.bsv) ----
  function Bool f3in(Bit#(3) f, Integer a, Integer b, Integer c) = f == a || f == b || f == c;
  function Bool isLegal(Bit#(32) i) =
    i[6:0] == 7'b0000011 ? (f3in(i[14:12], 0, 1, 2) || f3in(i[14:12], 4, 5, 5)) :
    i[6:0] == 7'b0010011 ? (f3in(i[14:12], 0, 2, 3) || f3in(i[14:12], 4, 6, 7) ||
                            (i[14:12] == 1 && i[31:25] == 0) ||
                            (i[14:12] == 5 && (i[31:26] == 0 || i[31:26] == 6'b010000) && !i[25])) :
    i[6:0] == 7'b0010111 ? 1 :
    i[6:0] == 7'b0100011 ? f3in(i[14:12], 0, 1, 2) :
    i[6:0] == 7'b0110011 ? ((i[14:12] == 0 || i[14:12] == 5) ? (i[31:25] == 0 || i[31:25] == 7'b0100000)
                                                             : i[31:25] == 0) :
    i[6:0] == 7'b0110111 ? 1 :
    i[6:0] == 7'b1100011 ? (f3in(i[14:12], 0, 1, 4) || f3in(i[14:12], 5, 6, 7)) :
    i[6:0] == 7'b1100111 ? i[14:12] == 0 :
    i[6:0] == 7'b1101111 ? 1 :
    i[6:0] == 7'b1110011 ? (i[14:12] == 0 ? (i[11:7] == 0 && i[19:15] == 0 &&
                              ({i[31:25], i[24:20]} == 0 || {i[31:25], i[24:20]} == 1 ||
                               {i[31:25], i[24:20]} == 12'h302 || {i[31:25], i[24:20]} == 12'h105))
                          : (i[14:12] == 2 && i[19:15] == 0)) : 0;
  function Bool immValid(Bit#(5) o) = o == 0 || o == 1 || o == 4 || o == 6 || o == 25 || o == 5 ||
    o == 13 || o == 8 || o == 9 || o == 24 || o == 27;
  -- ImmI 0, ImmS 1, ImmB 2, ImmU 3, ImmJ 4 (bsc folds the no-immediate case into 4)
  function Bit#(3) immKind(Bit#(5) o) =
    (o == 0 || o == 1 || o == 4 || o == 6 || o == 25) ? 0 : ((o == 5 || o == 13) ? 3 :
    ((o == 8 || o == 9) ? 1 : (o == 24 ? 2 : 4)));
  function Bool usesRD(Bit#(5) o) = o == 13 || o == 27 || o == 0 || o == 12 || o == 25 || o == 4 ||
    o == 5 || o == 28;
  function Bool usesRS1(Bit#(5) o) = o == 24 || o == 0 || o == 8 || o == 12 || o == 25 || o == 4 || o == 28;
  function Bool usesRS2(Bit#(5) o) = o == 24 || o == 8 || o == 12;
  function DecodedInst decodeInst(Bit#(32) i) = DecodedInst { legal: isLegal(i),
    valid_rs1: usesRS1(i[6:2]), valid_rs2: usesRS2(i[6:2]), valid_rd: usesRD(i[6:2]),
    immediateType: { immValid(i[6:2]), immKind(i[6:2]) }, inst: i };
  function Bit#(32) getImmediate(DecodedInst d) =
    !d.immediateType[3] ? 0 :
    (d.immediateType[2:0] == 0 ? signExtend(d.inst[31:20]) :
    (d.immediateType[2:0] == 1 ? signExtend({ d.inst[31:25], d.inst[11:7] }) :
    (d.immediateType[2:0] == 2 ? signExtend({ d.inst[31], d.inst[7], d.inst[30:25], d.inst[11:8], 1'b0 }) :
    (d.immediateType[2:0] == 3 ? { d.inst[31:12], 12'b0 } :
    (d.immediateType[2:0] == 4 ? signExtend({ d.inst[31], d.inst[19:12], d.inst[20], d.inst[30:21], 1'b0 }) : 0)))));

  ---- execution (RVUtil.bsv) ----
  function Bit#(32) alu32(Bit#(3) f3, Bit#(1) i30, Bit#(32) a, Bit#(32) b) =
    f3 == 0 ? (i30 == 1 ? a - b : a + b) :
    (f3 == 1 ? a << b[4:0] :
    (f3 == 2 ? zeroExtend(signedLT(a, b)) :
    (f3 == 3 ? zeroExtend(a < b) :
    (f3 == 4 ? a ^ b :
    (f3 == 5 ? (i30 == 1 ? signedShiftRight(a, zeroExtend(b[4:0])) : a >> b[4:0]) :
    (f3 == 6 ? a | b : a & b))))));
  function Bit#(32) execALU32(Bit#(32) i, Bit#(32) a, Bit#(32) b, Bit#(32) imm, Bit#(32) pcv) =
    (i[2] && i[5]) ? imm :
    ((i[2] && !i[5]) ? pcv + imm :
    alu32(i[14:12], (i[14:12] == 0 && !i[5]) ? 1'b0 : i[30:30], a, !i[5] ? imm : b));
  -- a reserved branch funct3 behaves as BGEU, as bsc compiles the case
  function Bool branchTaken(Bit#(3) f3, Bit#(32) a, Bit#(32) b) =
    f3 == 0 ? a == b : (f3 == 1 ? a != b : (f3 == 4 ? signedLT(a, b) :
    (f3 == 5 ? !signedLT(a, b) : (f3 == 6 ? a < b : !(a < b)))));
  function Bool ctrlTaken(Bit#(32) i, Bit#(32) a, Bit#(32) b) =
    i[6:4] != 3'b110 ? 0 : (i[2] ? 1 : branchTaken(i[14:12], a, b));
  function Bit#(32) ctrlNext(Bit#(32) i, Bit#(32) a, Bit#(32) b, Bit#(32) imm, Bit#(32) pcv) =
    i[6:4] != 3'b110 ? pcv + 4 :
    ((i[2] && i[3]) ? pcv + imm :
    ((i[2] && !i[3]) ? ((a + imm) & 32'hfffffffe) :
    (branchTaken(i[14:12], a, b) ? pcv + imm : pcv + 4)));
  function Bool isMemoryInst(Bit#(32) i) = !i[6] && i[4:3] == 0;
  function Bool isMMIO(Bit#(32) a) = a == 32'hf000fff0 || a == 32'hf000fff4 || a == 32'hf000fff8;

  ---- the BTB (64 entries, 5-bit tags), with this cycle's update forwarded ----
  function Bool btbHit(Bit#(32) p) =
    (btbW && btbWIdx == p[7:2]) ? (btbWTaken && btbWTag == p[12:8])
                                : (btb_valid.sub(p[7:2]) && btb_tag.sub(p[7:2]) == p[12:8]);
  function Bit#(32) btbTarget(Bit#(32) p) =
    (btbW && btbWIdx == p[7:2] && btbWTaken) ? btbWTarget : btb_target.sub(p[7:2]);
  function Bit#(32) nap(Bit#(32) p) = btbHit(p) ? btbTarget(p) : p + 4;
  function Bit#(32) rfRead(Bit#(5) r) = (rfW && rfWIdx == r) ? rfWData : rf.sub(r);
  function Bool busy(Bit#(5) r) = scoreboard[r];
  function Bool stalled(Bit#(32) i) =
    (usesRS1(i[6:2]) && i[19:15] != 0 && busy(i[19:15])) ||
    (usesRS2(i[6:2]) && i[24:20] != 0 && busy(i[24:20])) ||
    (usesRD(i[6:2]) && i[11:7] != 0 && busy(i[11:7]));

  ---- the memory interface ----
  method Bool rdyIReq = toImem_rv.valid;
  method Mem  iReq    = toImem_rv.v;
  method Bool rdyIResp = !fromImem_rv.valid;
  method Bool rdyDReq = toDmem_rv.valid;
  method Mem  dReq    = toDmem_rv.v;
  method Bool rdyDResp = !fromDmem_rv.valid;
  method Bool rdyMMIOReq = toMMIO_rv.valid;
  method Mem  mmioReq    = toMMIO_rv.v;
  method Bool rdyMMIOResp = !fromMMIO_rv.valid;
  method Action getIReq();
    toImem_rv <= 0;
  endmethod
  method Action getIResp(Mem a);
    fromImem_rv <= MaybeMem { valid: 1, v: a };
  endmethod
  method Action getDReq();
    toDmem_rv <= 0;
  endmethod
  method Action getDResp(Mem a);
    fromDmem_rv <= MaybeMem { valid: 1, v: a };
  endmethod
  method Action getMMIOReq();
    toMMIO_rv <= 0;
  endmethod
  method Action getMMIOResp(Mem a);
    fromMMIO_rv <= MaybeMem { valid: 1, v: a };
  endmethod

  ---- the pipeline ----
  rule writeback (e2w.notEmpty && retired.notFull &&
      (!isMemoryInst(e2w.first.dinst.inst) ||
       (e2w.first.mem_business.mmio ? fromMMIO_rv.valid
                                    : (e2w.first.dinst.inst[6:0] == 7'b0100011 || fromDmem_rv.valid))));
    let x = e2w.first;
    let mb = x.mem_business;
    let inst = x.dinst.inst;
    let isStore = inst[6:0] == 7'b0100011;
    let mem_data = fromDmem_rv.v.data >> { mb.offset, 3'b0 };
    let ld = { mb.isUnsigned, mb.size };
    let loaded = ld == 0 ? signExtend(mem_data[7:0]) : (ld == 1 ? signExtend(mem_data[15:0]) :
      (ld == 4 ? zeroExtend(mem_data[7:0]) : (ld == 5 ? zeroExtend(mem_data[15:0]) :
      (ld == 2 ? mem_data : x.data))));
    let data = (isMemoryInst(inst) && !mb.mmio && !isStore) ? loaded : x.data;
    e2w.deq();
    retired.enq(x.k_id);
    if (isMemoryInst(inst)) begin
      if (mb.mmio) fromMMIO_rv <= 0;
      else if (!isStore) fromDmem_rv <= 0;
    end
    if (!x.dinst.legal) pc <= 0;
    if (x.dinst.valid_rd && inst[11:7] != 0) begin
      rf.upd(inst[11:7], data);
      rfW <= 1;
      rfWIdx <= inst[11:7];
      rfWData <= data;
      scoreboard[inst[11:7]] <= 0;
    end
  endrule

  rule execute (d2e.notEmpty &&
      (epoch == d2e.first.epoch
        ? (e2w.notFull && (!isMemoryInst(d2e.first.dinst.inst) ||
            (isMMIO({ (d2e.first.rv1 + getImmediate(d2e.first.dinst))[31:2], 2'b0 })
               ? !toMMIO_rv.valid : !toDmem_rv.valid)))
        : squashed.notFull));
    let x = d2e.first;
    let inst = x.dinst.inst;
    let imm = getImmediate(x.dinst);
    let f3 = inst[14:12];
    let size = f3[1:0];
    let ea = x.rv1 + imm;
    let offset = ea[1:0];
    let addr = { ea[31:2], 2'b0 };
    let byte_en = size == 0 ? 4'b0001 << offset : (size == 1 ? 4'b0011 << offset :
      (size == 2 ? 4'b1111 << offset : 4'b0000));
    let req = Mem { byte_en: inst[5] ? byte_en : 0, addr: addr, data: x.rv2 << { offset, 3'b0 } };
    let mem = isMemoryInst(inst);
    let mmio = mem && isMMIO(addr);
    let alu = execALU32(inst, x.rv1, x.rv2, imm, x.pc);
    let csrv = inst[31:20] == 12'hc00 ? count : (inst[31:20] == 12'hf14 ? zeroExtend(coreId) : alu);
    let isCsr = inst[6:0] == 7'b1110011 && (f3 == 1 || f3 == 2);
    let data = mem ? req.data : (isCsr ? ((f3 == 2 && x.rv1 == 0) ? csrv : alu) :
      (inst[6:4] == 3'b110 ? x.pc + 4 : alu));
    let nextPc = ctrlNext(inst, x.rv1, x.rv2, imm, x.pc);
    d2e.deq();
    if (epoch == x.epoch) begin
      if (mem) begin
        if (mmio) toMMIO_rv <= MaybeMem { valid: 1, v: req };
        else toDmem_rv <= MaybeMem { valid: 1, v: req };
      end
      if (x.ppc != nextPc) begin
        epoch <= 1 - epoch;
        pc <= nextPc;
        btbW <= 1;
        btbWIdx <= x.pc[7:2];
        btbWTaken <= ctrlTaken(inst, x.rv1, x.rv2);
        btbWTag <= x.pc[12:8];
        btbWTarget <= nextPc;
        if (ctrlTaken(inst, x.rv1, x.rv2)) begin
          btb_valid.upd(x.pc[7:2], 1);
          btb_tag.upd(x.pc[7:2], x.pc[12:8]);
          btb_target.upd(x.pc[7:2], nextPc);
        end else btb_valid.upd(x.pc[7:2], 0);
      end
      e2w.enq(E2W { mem_business: MemBusiness { isUnsigned: mem && f3[2], size: size,
                                                offset: offset, mmio: mmio },
                    data: data, dinst: x.dinst, k_id: x.k_id });
    end else begin
      squashed.enq(x.k_id);
      if (inst[11:7] != 0) scoreboard[inst[11:7]] <= 0;
    end
  endrule

  rule count_up;
    count <= count + 1;
  endrule

  rule fetch (!starting && !toImem_rv.valid && f2d.notFull);
    toImem_rv <= MaybeMem { valid: 1, v: Mem { byte_en: 0, addr: pc, data: 0 } };
    f2d.enq(F2D { pc: pc, ppc: nap(pc), epoch: epoch, k_id: fresh_id });
    pc <= nap(pc);
    fresh_id <= fresh_id + 1;
  endrule

  -- read-after-write and write-after-write hazards stall decode
  rule decode (!starting && fromImem_rv.valid && f2d.notEmpty &&
      (stalled(fromImem_rv.v.data) || d2e.notFull));
    let instr = fromImem_rv.v.data;
    let d = decodeInst(instr);
    let from_fetch = f2d.first;
    if (!stalled(instr)) begin
      f2d.deq();
      fromImem_rv <= 0;
      d2e.enq(D2E { dinst: d, pc: from_fetch.pc, ppc: from_fetch.ppc, epoch: from_fetch.epoch,
                    rv1: instr[19:15] == 0 ? 0 : rfRead(instr[19:15]),
                    rv2: instr[24:20] == 0 ? 0 : rfRead(instr[24:20]),
                    k_id: from_fetch.k_id });
      if (instr[11:7] != 0 && d.valid_rd) scoreboard[instr[11:7]] <= 1;
    end
  endrule

  rule administrative_konata_commit (retired.notEmpty);
    retired.deq();
    commit_id <= commit_id + 1;
  endrule
  rule administrative_konata_flush (squashed.notEmpty);
    squashed.deq();
  endrule
  rule do_tic_logging;
    starting <= 0;
  endrule
endmodule

end XBlue.Examples.CcNoc
