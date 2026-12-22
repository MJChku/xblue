-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.CcNoc.Prims
/-
  The private L1 caches (Cache32.bsv, CAU.bsv, MessageFifo.bsv).

  A blocking, direct-mapped, 128-line MSI cache. The cache array unit (CAU)
  holds the metadata and a byte-enabled data BRAM: `req` looks a request up
  and starts the BRAM access, and one cycle later `afterBramResp` turns it
  into a response (LdHit with the word, StHit, or Miss with the dirty victim
  and the state to ask for); `update` installs a line.

  The cache (`mkCache32`) talks to its directory through two message FIFOs,
  `inMsgQueue` and `outMsgQueue` (a request FIFO and a response FIFO each,
  responses first). A miss sends the victim (`Resp`, data if it was M) and an
  upgrade request (`Req` to S or M), then waits in `WaitFillResp` for the
  answer; a downgrade request from the directory is looked up
  (`processInMsgReq`) and answered with the line (`afterCAUInMsgReq`).

  Messages are `CacheMemMessage` packed as bsc packs the tagged union
  (545 bits; bit 544 = Resp):
    Req   {fromChild[30], core[29:28], addr[27:2], state[1:0]}, padded
    Resp  {fromChild[543], core[542:541], addr[540:515], state[514:513],
           valid[512], data[511:0]}
  MSI states are I = 0, S = 1, M = 2. Fields bsc leaves as don't-care hold its
  `AAAA…` pattern (`dc…`) or, where bsc reuses a nearby value, that value.
-/

namespace XBlue.Examples.CcNoc

xblue typedef struct { Bit#(4) word_byte; Bit#(32) addr; Bit#(32) data; } CacheReq;
xblue typedef struct {
  Bit#(4) reqId; Bit#(19) tag; Bit#(7) index; Bit#(4) offset; Bit#(4) writeen;
  Bool isLoad; Bit#(32) data;
} TagIndexReq;
xblue typedef struct { Bit#(2) state; Bit#(19) tag; Bit#(512) data; } Cline;
xblue typedef struct {
  Bit#(2) hitMiss;        -- LdHit 0, StHit 1, Miss 2
  Bit#(2) dstMSI;
  Bit#(32) ldValue;
  Bool clValid;
  Cline cl;
} CAUResp;
xblue typedef struct { Bool valid; CAUResp v; } MaybeCAUResp;

-- MessageFifo#(6): requests and responses in two 6-entry FIFOs; `first`
-- and `deq` serve the responses first.
xblue module mkMessageFifo;
  SizedFIFO#(Bit#(545)) req_fifo  <- mkSizedFIFO(6, 3);
  SizedFIFO#(Bit#(545)) resp_fifo <- mkSizedFIFO(6, 3);
  method Bool canEnqResp = resp_fifo.notFull;
  method Bool canEnqReq  = req_fifo.notFull;
  method Bool hasResp  = resp_fifo.notEmpty;
  method Bool hasReq   = req_fifo.notEmpty;
  method Bool notEmpty = resp_fifo.notEmpty || req_fifo.notEmpty;
  method Bit#(545) first = resp_fifo.notEmpty ? resp_fifo.first : req_fifo.first;
  method Action enqResp(Bit#(545) m);
    resp_fifo.enq(m);
  endmethod
  method Action enqReq(Bit#(545) m);
    req_fifo.enq(m);
  endmethod
  method Action deq();
    if (resp_fifo.notEmpty) resp_fifo.deq();
    else req_fifo.deq();
  endmethod
endmodule

-- CAU#(7, 19): 128 lines {state, 19-bit tag} and their data.
xblue module mkCAU;
  RegFile#(Bit#(7), Bit#(21)) clMeta <- mkRegFileFull;   -- {state, tag}
  BRAM1ServerBE#(Bit#(512)) clData <- mkBRAM1ServerBE(7, 64);
  FIFO2#(TagIndexReq) reqFifo <- mkFIFO2;
  Reg#(MaybeCAUResp) respQ_rv <- mkReg(0);               -- mkBypassFIFO
  Reg#(Bit#(32)) count <- mkReg(0);

  function Bit#(2)  stateOf(Bit#(7) i) = clMeta.sub(i)[20:19];
  function Bit#(19) tagOf(Bit#(7) i) = clMeta.sub(i)[18:0];
  function Bool rLoad(CacheReq r) = r.word_byte == 0;
  function Bool rMatch(CacheReq r) = tagOf(r.addr[12:6]) == r.addr[31:13];
  function Bool rLoadHit(CacheReq r) = rLoad(r) && stateOf(r.addr[12:6]) != 0 && rMatch(r);
  function Bool rStoreHit(CacheReq r) = !rLoad(r) && stateOf(r.addr[12:6]) == 2 && rMatch(r);
  function Bool rVictim(CacheReq r) = !rMatch(r) && stateOf(r.addr[12:6]) == 2;

  -- req: implicit condition, hit status (the ActionValue's result), action
  method Bool canReq(CacheReq r) = reqFifo.notFull &&
    (!(rLoadHit(r) || rStoreHit(r) || rVictim(r)) || clData.rdyPut);
  method Bool reqHit(CacheReq r) = rLoadHit(r) || rStoreHit(r);
  -- the same condition for a caller that cannot look at the request first
  -- (bsc does not lift a condition on an ActionValue's result)
  method Bool canReqAny = reqFifo.notFull && clData.rdyPut;
  method Action req(CacheReq r);
    if (rLoadHit(r) || (!rStoreHit(r) && rVictim(r))) clData.put(0, r.addr[12:6], 0);
    else if (rStoreHit(r))
      clData.put(zeroExtend(r.word_byte) << { r.addr[5:2], 2'b0 }, r.addr[12:6],
                 zeroExtend(r.data) << { r.addr[5:2], 5'b0 });
    reqFifo.enq(TagIndexReq { reqId: dc4(), tag: r.addr[31:13], index: r.addr[12:6],
      offset: r.addr[5:2], writeen: r.word_byte, isLoad: rLoad(r), data: r.data });
  endmethod

  method Bool rdyResp = respQ_rv.valid;
  method CAUResp respV = respQ_rv.v;
  method Action deqResp();
    respQ_rv <= respQ_rv with { valid = 0 };
  endmethod

  method Bool rdyUpdate = clData.rdyPut;
  method Action update(Bit#(7) index, Cline line);
    clData.put(64'hffffffffffffffff, index, line.data);
    clMeta.upd(index, { line.state, line.tag });
  endmethod

  -- the access started by `req`, one cycle later, against the metadata then
  Bit#(7) qi = reqFifo.first.index;
  Bool qMatch = tagOf(qi) == reqFifo.first.tag;
  Bool qLoadHit = reqFifo.first.isLoad && stateOf(qi) != 0 && qMatch;
  Bool qStoreHit = !reqFifo.first.isLoad && stateOf(qi) == 2 && qMatch;
  Bool qVictim = !qMatch && stateOf(qi) == 2;
  rule afterBramResp (reqFifo.notEmpty && !respQ_rv.valid &&
      (!(qLoadHit || (!qStoreHit && qVictim)) || clData.rdyGet));
    let line = Cline { state: stateOf(qi), tag: tagOf(qi), data: clData.resp };
    reqFifo.deq();
    if (qLoadHit || (!qStoreHit && qVictim)) clData.get();
    if (qLoadHit)
      respQ_rv <= MaybeCAUResp { valid: 1, v: CAUResp { hitMiss: 0, dstMSI: 2,
        ldValue: clData.resp[{ reqFifo.first.offset, 5'b0 } +: 32], clValid: 1, cl: line } };
    else if (qStoreHit)
      respQ_rv <= { 1'b1, 2'b01, dc568() };
    else
      respQ_rv <= MaybeCAUResp { valid: 1, v: CAUResp { hitMiss: 2,
        dstMSI: reqFifo.first.isLoad ? 1 : 2, ldValue: dc32(), clValid: qVictim, cl: line } };
  endrule

  rule updateCount;
    count <= count + 1;
  endrule
endmodule

xblue module mkCache32;
  input Bit#(2) nth_node;
  CAU cau <- mkCAU;
  MessageFifo inMsgQueue  <- mkMessageFifo;
  MessageFifo outMsgQueue <- mkMessageFifo;
  Reg#(Bit#(33)) hitQ_rv <- mkReg(0);          -- mkBypassFIFO: {valid, word}
  Reg#(Bool) cau_upto_date <- mkReg(1);
  FIFO2#(CacheReq) currReqQ <- mkFIFO2;
  Reg#(Bit#(2)) mshr <- mkReg(0);              -- WaitCAUResp 0, WaitFillResp 2
  Reg#(Bit#(32)) count <- mkReg(0);
  Reg#(Bool) reqSent <- mkReg(0);
  Wire#(Bit#(2)) mshr0 <- mkDWire(0);
  Wire#(Bool) reqSent0 <- mkDWire(0);
  Wire#(Bool) waitFired <- mkDWire(0);

  Bit#(545) m = inMsgQueue.first;
  Bool headIsReq = inMsgQueue.notEmpty && !m[544];
  Bool headIsResp = inMsgQueue.notEmpty && m[544];
  CAUResp r = cau.respV;
  function CacheReq downgradeReq(Bit#(26) a) = CacheReq { word_byte: 0, addr: { a, 6'b0 }, data: 0 };
  function Bit#(545) respMsg(Bit#(26) a, Bit#(2) st, Bool v, Bit#(512) d) =
    { 1'b1, 1'b1, nth_node, a, st, v, d };
  function Bit#(545) reqMsg(Bit#(26) a, Bit#(2) st) = { 1'b0, dc513(), 1'b1, nth_node, a, st };

  -- the processor side
  method Bool rdyPutFromProc =
    !inMsgQueue.notEmpty && cau_upto_date && cau.canReqAny && currReqQ.notFull;
  method Bool rdyGetToProc = hitQ_rv[32];
  method Bit#(32) toProc = hitQ_rv[31:0];
  method Action putFromProc(CacheReq e);
    cau.req(e);
    cau_upto_date <= cau.reqHit(e);
    currReqQ.enq(e);
  endmethod
  method Action getToProc();
    hitQ_rv <= { 1'b0, dc32() };
  endmethod
  -- the directory side
  method Bool canEnqReq = inMsgQueue.canEnqReq;
  method Bool canEnqResp = inMsgQueue.canEnqResp;
  method Action enqReq(Bit#(545) x);
    inMsgQueue.enqReq(x);
  endmethod
  method Action enqResp(Bit#(545) x);
    inMsgQueue.enqResp(x);
  endmethod
  method Bool outNotEmpty = outMsgQueue.notEmpty;
  method Bit#(545) outFirst = outMsgQueue.first;
  method Action outDeq();
    outMsgQueue.deq();
  endmethod

  rule snapshot;
    mshr0 <= mshr;
    reqSent0 <= reqSent;
  endrule

  -- a downgrade request from the directory: look the line up
  rule processInMsgReq (headIsReq && !reqSent0 && cau.canReq(downgradeReq(m[27:2])));
    reqSent <= 1;
    cau.req(downgradeReq(m[27:2]));
  endrule

  -- the processor's request, looked up
  rule waitCAUResp (cau.rdyResp && mshr0 == 0 &&
      (r.hitMiss == 0 ? !hitQ_rv[32] && currReqQ.notEmpty :
      (r.hitMiss == 1 ? currReqQ.notEmpty :
      (r.hitMiss == 2 ? currReqQ.notEmpty && outMsgQueue.canEnqReq &&
                        (!r.clValid || outMsgQueue.canEnqResp) : 1))));
    let q = currReqQ.first;
    waitFired <= 1;
    cau.deqResp();
    if (r.hitMiss == 0) begin
      hitQ_rv <= { 1'b1, r.ldValue };
      currReqQ.deq();
    end else if (r.hitMiss == 1) currReqQ.deq();
    else if (r.hitMiss == 2) begin
      -- the victim goes back (with its data if it was M), then ask for the line
      if (r.clValid)
        outMsgQueue.enqResp(r.cl.state == 2 ? respMsg({ r.cl.tag, q.addr[12:6] }, 0, 1, r.cl.data)
                                            : respMsg({ r.cl.tag, q.addr[12:6] }, 0, 0, dc512()));
      outMsgQueue.enqReq(reqMsg(q.addr[31:6], r.dstMSI));
      mshr <= 2;
    end
  endrule

  -- the downgrade request, looked up: answer with the line, if we have it
  rule afterCAUInMsgReq (!waitFired && cau.rdyResp && headIsReq && reqSent0 &&
      (r.hitMiss == 2 ? outMsgQueue.canEnqResp :
       (r.hitMiss != 0 || !r.clValid || (outMsgQueue.canEnqResp && cau.rdyUpdate))));
    cau.deqResp();
    reqSent <= 0;
    inMsgQueue.deq();
    if (r.hitMiss == 2) outMsgQueue.enqResp(respMsg(m[27:2], 0, 0, dc512()));
    else if (r.hitMiss == 0 && r.clValid) begin
      cau.update(m[8:2], Cline { state: m[1:0], tag: r.cl.tag, data: r.cl.data });
      outMsgQueue.enqResp(respMsg(m[27:2], m[1:0], r.cl.state == 2, r.cl.data));
    end
  endrule

  -- the line arrives: merge a store, answer a load, install it
  rule handleWaitFill (mshr0 == 2 && headIsResp && currReqQ.notEmpty && cau.rdyUpdate &&
      (currReqQ.first.word_byte != 0 || !hitQ_rv[32]));
    let q = currReqQ.first;
    let sh = { q.addr[5:2], 5'b0 };
    let line = m[511:0];
    let old = m[sh +: 32];
    let word = (q.data & byteMask(q.word_byte)) | (old & byteMask(~q.word_byte));
    let merged = (line & ~(zeroExtend(32'hffffffff) << sh)) | (zeroExtend(word) << sh);
    inMsgQueue.deq();
    currReqQ.deq();
    if (q.word_byte == 0) hitQ_rv <= { 1'b1, old };
    cau.update(q.addr[12:6], Cline { state: m[514:513], tag: q.addr[31:13],
                                     data: q.word_byte != 0 ? merged : line });
    cau_upto_date <= 1;
    mshr <= 0;
  endrule

  rule counter;
    count <= count + 1;
  endrule
endmodule

end XBlue.Examples.CcNoc
