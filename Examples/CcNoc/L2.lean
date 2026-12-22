-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.CcNoc.Prims
/-
  One node's slice of the shared L2 (Cache512.bsv, `mkCache`): 256 direct-mapped
  lines of 512 bits, write-back, blocking. A request (`putFromProc`) that hits
  reads or writes the data BRAM; a miss walks the MSHR states

      Ready → StartMiss → (SendWriteBackReq →) SendFillReq → (WaitFillResp →) Ready

  writing the dirty victim back and fetching the line (a whole-line write
  needs no fetch). Reads answer through `hitQ`, a bypass FIFO, so a hit's
  data is taken (`getToProc`) the cycle after the request.

  The miss states are exclusive rules on `mshr`. bsc may order a rule that
  changes `mshr` before one that tests it, because they never fire in the
  same cycle; here every test reads `mshr0`, the value at the start of the
  cycle (the rule `snapshot`), so they still never do.
-/

namespace XBlue.Examples.CcNoc

xblue typedef struct {
  Bit#(1)   write;
  Bit#(26)  addr;     -- line address
  Bit#(512) data;
} MainMemReq;

xblue module mkL2Cache;
  -- line metadata {state (0 Invalid, 1 Clean, 2 Dirty), tag}: bsc's 256
  -- registers. An array reads the start-of-cycle value, as a register does;
  -- unlike them it is not cleared by reset (it starts cleared).
  RegFile#(Bit#(8), Bit#(20)) clMeta <- mkRegFileFull;
  BRAM1Server#(Bit#(512)) clData <- mkBRAM1Server(8);
  Reg#(Bit#(513)) hitQ_rv <- mkReg(0);          -- mkBypassFIFO: {valid, line}
  FIFO2#(MainMemReq) outterReqQ <- mkFIFO2;
  FIFO2#(Bit#(512)) outterRespQ <- mkFIFO2;
  Reg#(MainMemReq) mshr_req <- mkReg(0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa);
  Reg#(Bit#(3)) mshr <- mkReg(0);               -- 0 Ready … 4 WaitFillResp
  Wire#(Bit#(3)) mshr0 <- mkDWire(0);

  Bit#(8)  idx = mshr_req.addr[7:0];
  Bit#(18) tag = mshr_req.addr[25:8];
  function Bit#(2) stateAt(Bit#(8) i) = clMeta.sub(i)[19:18];
  function Bit#(18) tagAt(Bit#(8) i) = clMeta.sub(i)[17:0];

  method Bool rdyPutFromProc = mshr0 == 0 && clData.rdyPut;
  method Bool rdyGetToProc = hitQ_rv[512];
  method Bit#(512) toProc = hitQ_rv[511:0];
  method Bool rdyGetToMem = outterReqQ.notEmpty;
  method MainMemReq toMem = outterReqQ.first;
  method Bool rdyPutFromMem = outterRespQ.notFull;

  method Action putFromProc(MainMemReq e);
    let i = e.addr[7:0];
    if (stateAt(i) != 0 && tagAt(i) == e.addr[25:8]) begin
      clData.put(e.write, i, e.data);
      if (e.write) clMeta.upd(i, { 2'd2, tagAt(i) });
    end else begin
      mshr <= 1;
      mshr_req <= e;
    end
  endmethod
  method Action getToProc();
    hitQ_rv <= 0;
  endmethod
  method Action getToMem();
    outterReqQ.deq();
  endmethod
  method Action putFromMem(Bit#(512) e);
    outterRespQ.enq(e);
  endmethod

  rule snapshot;
    mshr0 <= mshr;
  endrule

  -- read the victim if it is dirty
  rule handleMiss (mshr0 == 1 && (stateAt(idx) != 2 || clData.rdyPut));
    if (stateAt(idx) == 2) begin
      clData.put(0, idx, mshr_req.data);
      mshr <= 2;
    end else mshr <= 3;
  endrule

  -- a whole-line write fills the line; a read asks memory for it
  rule handleSendMiss (mshr0 == 3 && (mshr_req.write ? clData.rdyPut : outterReqQ.notFull));
    if (mshr_req.write) begin
      clMeta.upd(idx, { 2'd2, tag });
      clData.put(1, idx, mshr_req.data);
      mshr <= 0;
    end else begin
      outterReqQ.enq(mshr_req with { write = 0 });
      mshr <= 4;
    end
  endrule

  rule handleWaitFill (mshr0 == 4 && clData.rdyPut && outterRespQ.notEmpty && !hitQ_rv[512]);
    outterRespQ.deq();
    hitQ_rv <= { 1'b1, outterRespQ.first };
    clMeta.upd(idx, { 2'd1, tag });
    clData.put(1, idx, outterRespQ.first);
    mshr <= 0;
  endrule

  rule handleWriteBack (mshr0 == 2 && clData.rdyGet && outterReqQ.notFull);
    clData.get();
    outterReqQ.enq(MainMemReq { write: 1, addr: { tagAt(idx), idx }, data: clData.resp });
    mshr <= 3;
    clMeta.upd(idx, { 2'd0, tagAt(idx) });
  endrule

  rule enqHitQ (mshr0 == 0 && clData.rdyGet && !hitQ_rv[512]);
    clData.get();
    hitQ_rv <= { 1'b1, clData.resp };
  endrule
endmodule

end XBlue.Examples.CcNoc
