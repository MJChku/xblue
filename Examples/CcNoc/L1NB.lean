-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.CcNoc.L1
/-
  A non-blocking L1 data cache for the CcNoc system (stage 2), with the
  ports of the blocking `mkCache32`: the processor side (`putFromProc`,
  `getToProc`, load answers in program order) and the two message FIFOs to
  the directory, with the same messages. The node, the NoC and the directory
  are unchanged.

  * Misses go to `nMSHR` miss registers (MSHRs), at most one per set (the
    directory tracks one line per L1 set). A miss allocates one, evicts the
    set's line (a writeback `Resp` with data if it was M, a notice if S) and
    asks for the line (`Req` to S for a load, M for a store); an upgrade
    S → M keeps the line. A later access to a line with an MSHR (a secondary
    miss) waits on that MSHR: it is satisfied by the same fill.
  * Loads wait in a 4-entry load queue (`lq`, oldest first). Any waiting load
    whose line is present performs (reads its word), the oldest first, also
    while misses are outstanding (hit-under-miss); a load that misses
    allocates its own MSHR (miss-under-miss). Answers leave in program order
    from the head of `lq`.
  * Stores wait in a 4-entry store queue (`sq`) and perform in program order
    when their line is in M (write-back: the line is written, memory later).
    A load waits for older stores to its word (`older`, a mask over `sq`).
  * A load that has performed but not left keeps its value only while its
    line stays: when the line goes (a downgrade to I from the directory, or
    an eviction), the load performs again (`replay`). So loads keep their
    order and stores theirs; a load may pass an older store to another word
    (TSO), which the repo's programs allow.
  * A downgrade request from the directory is answered at once from the
    line's state, with data if it was M. A request for a line the cache does
    not hold crossed its eviction of that line, which the directory gets
    first: it is not answered (see `downgrade`).

  The arrays read the start of the cycle; this cycle's earlier writes (the
  fill or downgrade, the store, the eviction) are forwarded (`metaNow`,
  `lineNow`), so the rules see one consistent cache:

      fill / downgrade ≫ storeHead ≫ loadPerform ≫ getToProc ≫ putFromProc
                       ≫ writeLines

  The data array has two read ports (A: a downgrade, else the head store;
  B: the picked load) and one write port (`writeLines`: the fill or the
  store), like the blocking cache's one-port BRAM plus one: a store waits
  beside a downgrade, and beside a fill of another set.

  `dbg*` outputs report what happened in the cycle, for the invariant
  monitor in the testbench (tests/sys_nb.py).
-/

namespace XBlue.Examples.CcNoc

xblue typedef struct { Bool valid; Bit#(26) lineA; Bit#(2) want; } NbMSHR;
xblue typedef struct { Bool valid; Bool done; Bit#(32) addr; Bit#(32) value; Bit#(4) older; } NbLQE;
xblue typedef struct { Bool valid; Bit#(32) addr; Bit#(4) be; Bit#(32) data; } NbSQE;

xblue module mkCacheNB#(Integer nMSHR);
  input Bit#(2) nth_node;
  MessageFifo inMsgQueue  <- mkMessageFifo;
  MessageFifo outMsgQueue <- mkMessageFifo;
  RegFile#(Bit#(7), Bit#(21))  tagsA <- mkRegFileFull;   -- {state, tag}
  RegFile#(Bit#(7), Bit#(512)) lines <- mkRegFileFull;
  Reg#(Vector#(nMSHR, NbMSHR)) mshr <- mkReg(0);
  Reg#(Vector#(4, NbLQE)) lq <- mkReg(0);                  -- lq[0] is the oldest
  Reg#(Vector#(4, NbSQE)) sq <- mkReg(0);                  -- sq[0] is the oldest
  -- this cycle's array writes, for the rules after them
  Wire#(Bool)      iW    <- mkDWire(0);                  -- fill or downgrade
  Wire#(Bit#(7))   iSet  <- mkDWire(0);
  Wire#(Bit#(21))  iMeta <- mkDWire(0);
  Wire#(Bool)      iData <- mkDWire(0);
  Wire#(Bit#(512)) iLine <- mkDWire(0);
  Wire#(Bool)      sW    <- mkDWire(0);                  -- a store
  Wire#(Bit#(7))   sSet  <- mkDWire(0);
  Wire#(Bit#(512)) sLine <- mkDWire(0);
  Wire#(Bool)      aW    <- mkDWire(0);                  -- an eviction
  Wire#(Bit#(7))   aSet  <- mkDWire(0);
  Wire#(Bool)      respUsed  <- mkDWire(0);
  Wire#(Bool)      allocUsed <- mkDWire(0);
  -- events for the monitor
  Wire#(Bool)      dbgLoad     <- mkDWire(0);
  Wire#(Bit#(32))  dbgLoadAddr <- mkDWire(0);
  Wire#(Bit#(32))  dbgLoadVal  <- mkDWire(0);
  Wire#(Bool)      dbgStore    <- mkDWire(0);
  Wire#(Bit#(32))  dbgStoreAddr <- mkDWire(0);
  Wire#(Bit#(4))   dbgStoreBe  <- mkDWire(0);
  Wire#(Bit#(32))  dbgStoreData <- mkDWire(0);
  Wire#(Bool)      dbgIn       <- mkDWire(0);          -- a line's state changed by a message
  Wire#(Bit#(26))  dbgInLine   <- mkDWire(0);
  Wire#(Bit#(2))   dbgInState  <- mkDWire(0);
  Wire#(Bool)      dbgEvict    <- mkDWire(0);
  Wire#(Bit#(26))  dbgEvictLine <- mkDWire(0);
  Wire#(Bool)      dbgAlloc    <- mkDWire(0);
  Wire#(Bool)      dbgReplay   <- mkDWire(0);
  Wire#(Bit#(2))   dbgLoadIdx  <- mkDWire(0);
  Wire#(Bool)      dbgAccLoad  <- mkDWire(0);
  Wire#(Bool)      dbgAccStore <- mkDWire(0);
  Wire#(Bit#(68))  dbgAccReq   <- mkDWire(0);
  Wire#(Bool)      dbgRelease  <- mkDWire(0);
  Wire#(Bit#(32))  dbgRelVal   <- mkDWire(0);

  ---- the cache as the rules so far have left it ----
  function Bit#(21) metaNow(Bit#(7) s) =
    (aW && aSet == s) ? 0 : ((iW && iSet == s) ? iMeta : tagsA.sub(s));
  function Bit#(512) lineNow(Bit#(7) s) =
    (sW && sSet == s) ? sLine : ((iW && iData && iSet == s) ? iLine : lines.sub(s));
  function Bit#(2) stateOf(Bit#(26) l) =
    metaNow(l[6:0])[18:0] == l[25:7] ? metaNow(l[6:0])[20:19] : 0;
  function Bool holds(Integer i, Bit#(26) l) = mshr[i].valid && mshr[i].lineA == l;
  function Bool setBusyAt(Integer i, Bit#(7) s) = mshr[i].valid && mshr[i].lineA[6:0] == s;
  function Bool pending(Bit#(26) l) = anyHolds(nMSHR - 1, l);
  function Bool anyHolds(Integer i, Bit#(26) l) = i < 0 ? 0 : (holds(i, l) || anyHolds(i - 1, l));
  function Bool setBusy(Bit#(7) s) = anyBusy(nMSHR - 1, s);
  function Bool anyBusy(Integer i, Bit#(7) s) = i < 0 ? 0 : (setBusyAt(i, s) || anyBusy(i - 1, s));
  function Bool anyFree(Integer i) = i < 0 ? 0 : (!mshr[i].valid || anyFree(i - 1));
  -- the line's set holds another valid line, which a miss must evict
  function Bool victim(Bit#(26) l) = metaNow(l[6:0])[20:19] != 0 && metaNow(l[6:0])[18:0] != l[25:7];
  function Bool canAlloc(Bit#(26) l) = !allocUsed && anyFree(nMSHR - 1) && !setBusy(l[6:0]) &&
    outMsgQueue.canEnqReq && (!victim(l) || (outMsgQueue.canEnqResp && !respUsed));
  function Bit#(545) respMsg(Bit#(26) a, Bit#(2) st, Bool v, Bit#(512) d) =
    { 1'b1, 1'b1, nth_node, a, st, v, d };
  function Bit#(545) reqMsg(Bit#(26) a, Bit#(2) st) = { 1'b0, dc513(), 1'b1, nth_node, a, st };
  function Bit#(32) wordOf(Bit#(512) x, Bit#(4) w) = x[{ w, 5'b0 } +: 32];

  -- a store to the word of load i is older than it
  function Bool sqHits(Integer k, Integer i) =
    lq[i].older[k] && sq[k].valid && sq[k].addr[31:2] == lq[i].addr[31:2];
  function Bool blocked(Integer i) = sqHits(0, i) || sqHits(1, i) || sqHits(2, i) || sqHits(3, i);
  function Bool ready(Integer i) = lq[i].valid && !lq[i].done && !blocked(i) && !pending(lq[i].addr[31:6]);
  -- the oldest load that can go now (4 = none)
  Bit#(3) pick = ready(0) ? 0 : (ready(1) ? 1 : (ready(2) ? 2 : (ready(3) ? 3 : 4)));
  NbLQE pl = lq[pick[1:0]];
  Bit#(26) pLine = pl.addr[31:6];

  ---- the processor side ----
  method Bool rdyPutFromProc(CacheReq e) = e.word_byte == 0 ? !lq[3].valid : !sq[3].valid;
  method Bool rdyGetToProc = lq[0].valid && lq[0].done;
  method Bit#(32) toProc = lq[0].value;
  -- (no `else` around a vector-element write: the front end mis-sizes
  -- the element in an else branch, so each write has its own condition)
  method Action putFromProc(CacheReq e);
    -- {valid, done, addr, value, older}
    let newLoad = { 1'b1, 1'b0, e.addr, 32'd0, sq[3].valid, sq[2].valid, sq[1].valid, sq[0].valid };
    let newStore = { 1'b1, e.addr, e.word_byte, e.data };   -- {valid, addr, be, data}
    let ld = e.word_byte == 0;
    dbgAccLoad <= ld;
    dbgAccStore <= !ld;
    dbgAccReq <= e;
    if (ld && !lq[0].valid) lq[0] <= newLoad;
    if (ld && lq[0].valid && !lq[1].valid) lq[1] <= newLoad;
    if (ld && lq[1].valid && !lq[2].valid) lq[2] <= newLoad;
    if (ld && lq[2].valid) lq[3] <= newLoad;
    if (!ld && !sq[0].valid) sq[0] <= newStore;
    if (!ld && sq[0].valid && !sq[1].valid) sq[1] <= newStore;
    if (!ld && sq[1].valid && !sq[2].valid) sq[2] <= newStore;
    if (!ld && sq[2].valid) sq[3] <= newStore;
  endmethod
  method Action getToProc();
    dbgRelease <= 1;
    dbgRelVal <= lq[0].value;
    lq <= vec(lq[1], lq[2], lq[3], NbLQE { valid: 1'b0 });
  endmethod
  ---- the directory side (as mkCache32) ----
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
  ---- monitor events ----
  method Bool dbg_load = dbgLoad;
  method Bit#(32) dbg_load_addr = dbgLoadAddr;
  method Bit#(32) dbg_load_val = dbgLoadVal;
  method Bool dbg_store = dbgStore;
  method Bit#(32) dbg_store_addr = dbgStoreAddr;
  method Bit#(4) dbg_store_be = dbgStoreBe;
  method Bit#(32) dbg_store_data = dbgStoreData;
  method Bool dbg_in = dbgIn;
  method Bit#(26) dbg_in_line = dbgInLine;
  method Bit#(2) dbg_in_state = dbgInState;
  method Bool dbg_evict = dbgEvict;
  method Bit#(26) dbg_evict_line = dbgEvictLine;
  method Bool dbg_alloc = dbgAlloc;
  method Bool dbg_replay = dbgReplay;
  method Bit#(2) dbg_load_idx = dbgLoadIdx;
  method Bool dbg_acc_load = dbgAccLoad;
  method Bool dbg_acc_store = dbgAccStore;
  method Bit#(68) dbg_acc_req = dbgAccReq;
  method Bool dbg_release = dbgRelease;
  method Bit#(32) dbg_rel_val = dbgRelVal;

  Bit#(545) m = inMsgQueue.first;
  Bool headIsReq  = inMsgQueue.notEmpty && !m[544];
  Bool headIsResp = inMsgQueue.notEmpty && m[544];
  Bit#(26) fLine = m[540:515];
  Bit#(26) dLine = m[27:2];
  Bit#(2) dState = stateOf(dLine);
  -- two read ports on the data array: A for a downgrade or else the store at
  -- the head of sq, B for loads
  Bit#(512) lineA = lineNow(headIsReq ? dLine[6:0] : sq[0].addr[12:6]);
  Bit#(512) lineB = lineNow(lq[pick[1:0]].addr[12:6]);

  -- performed loads of a line that is leaving perform again
  function NbLQE replayed(NbLQE e, Bit#(26) l) = (e.valid && e.done && e.addr[31:6] == l) ? (e with { done = 1'b0 }) : e;
  function Vector#(4, NbLQE) replayAll(Bit#(26) l) =
    vec(replayed(lq[0], l), replayed(lq[1], l), replayed(lq[2], l), replayed(lq[3], l));
  -- the picked load, performed (one read of the data array per cycle for loads)
  function NbLQE performed(NbLQE e) = e with { done = 1'b1, value = wordOf(lineB, pl.addr[5:2]) };
  function Bool replays(Bit#(26) l) =
    (lq[0].valid && lq[0].done && lq[0].addr[31:6] == l) || (lq[1].valid && lq[1].done && lq[1].addr[31:6] == l) ||
    (lq[2].valid && lq[2].done && lq[2].addr[31:6] == l) || (lq[3].valid && lq[3].done && lq[3].addr[31:6] == l);

  -- the answer to a miss: install the line, free its MSHR
  rule fill (headIsResp);
    inMsgQueue.deq();
    for (Integer i = 0; i < nMSHR; i = i + 1)
      if (holds(i, fLine)) mshr[i] <= NbMSHR { valid: 1'b0 };
    tagsA.upd(fLine[6:0], { m[514:513], fLine[25:7] });
    iW <= 1;
    iSet <= fLine[6:0];
    iMeta <= { m[514:513], fLine[25:7] };
    iData <= 1;
    iLine <= m[511:0];
    dbgIn <= 1;
    dbgInLine <= fLine;
    dbgInState <= m[514:513];
  endrule

  -- a downgrade request (to I or S) from the directory
  rule downgrade (headIsReq && (dState == 0 || outMsgQueue.canEnqResp));
    inMsgQueue.deq();
    if (dState != 0) begin
      respUsed <= 1;
      outMsgQueue.enqResp(respMsg(dLine, m[1:0], dState == 2, lineA));
      tagsA.upd(dLine[6:0], { m[1:0], dLine[25:7] });
      iW <= 1;
      iSet <= dLine[6:0];
      iMeta <= { m[1:0], dLine[25:7] };
      dbgIn <= 1;
      dbgInLine <= dLine;
      dbgInState <= m[1:0];
      if (m[1:0] == 0) begin
        lq <= replayAll(dLine);
        if (replays(dLine)) dbgReplay <= 1;
      end
    end
    -- a line we do not hold: the request crossed our eviction of it, which
    -- tells the directory already. No answer: an answer `I` reaching the
    -- directory after that would find every copy invalid, and PP.bsv's
    -- processInMsgResp never dequeues such a response (the original L1
    -- answers, and the system deadlocks when this race happens).
  endrule

  -- allocate an MSHR for line l: evict the set's line, ask for l
  Bit#(26) sLineA = sq[0].addr[31:6];
  Bit#(7) vSetS = sLineA[6:0];
  Bit#(26) vLineS = { metaNow(vSetS)[18:0], vSetS };
  Bit#(7) vSetL = pLine[6:0];
  Bit#(26) vLineL = { metaNow(vSetL)[18:0], vSetL };
  function Bit#(nMSHR) freeOne(Integer i) = i < 0 ? 0 : (!mshr[i].valid ? (1 << i) : freeOne(i - 1));

  -- the oldest store, in order, once its line is M. Not beside a downgrade
  -- (they share read port A), and beside a fill only into the line being
  -- filled (the one write port then writes the filled line with the store
  -- merged in): a store waiting for its line performs in the cycle the line
  -- arrives, before the next downgrade can take it away again.
  rule storeHead (!headIsReq && (!headIsResp || fLine[6:0] == sLineA[6:0]) && sq[0].valid && (stateOf(sLineA) == 2 || (!pending(sLineA) && canAlloc(sLineA))));
    let stHit = stateOf(sLineA) == 2;
    if (stHit) begin
      let stSet = sLineA[6:0];
      let oldLine = lineA;
      let stWord = sq[0].addr[5:2];
      let merged = (wordOf(oldLine, stWord) & ~byteMask(sq[0].be)) | (sq[0].data & byteMask(sq[0].be));
      let newLine = (oldLine & ~(zeroExtend(32'hffffffff) << { stWord, 5'b0 })) |
                    (zeroExtend(merged) << { stWord, 5'b0 });
      sW <= 1;
      sSet <= stSet;
      sLine <= newLine;
      sq <= vec(sq[1], sq[2], sq[3], NbSQE { valid: 1'b0 });
      dbgStore <= 1;
      dbgStoreAddr <= sq[0].addr;
      dbgStoreBe <= sq[0].be;
      dbgStoreData <= sq[0].data;
    end
    if (!stHit) begin
      allocUsed <= 1;
      dbgAlloc <= 1;
      for (Integer i = 0; i < nMSHR; i = i + 1)
        if (freeOne(nMSHR - 1)[i]) mshr[i] <= { 1'b1, sLineA, 2'd2 };
      if (victim(sLineA)) begin
        outMsgQueue.enqResp(respMsg(vLineS, 0, metaNow(vSetS)[20:19] == 2,
                                    metaNow(vSetS)[20:19] == 2 ? lineA : dc512()));
        tagsA.upd(vSetS, 0);
        aW <= 1;
        aSet <= vSetS;
        dbgEvict <= 1;
        dbgEvictLine <= vLineS;
        if (replays(vLineS)) dbgReplay <= 1;
      end
      outMsgQueue.enqReq(reqMsg(sLineA, 2));
    end
    -- one write of lq: the older-store masks move with sq, or an eviction replays
    lq <= stHit ? vec((lq[0] with { older = lq[0].older >> 1 }), (lq[1] with { older = lq[1].older >> 1 }),
                      (lq[2] with { older = lq[2].older >> 1 }), (lq[3] with { older = lq[3].older >> 1 }))
                : (victim(sLineA) ? replayAll(vLineS) : lq);
  endrule

  -- the oldest load that can go: read its word, or allocate its miss
  rule loadPerform (pick != 4 && (stateOf(pLine) != 0 || canAlloc(pLine)));
    let ldHit = stateOf(pLine) != 0;
    if (ldHit) begin
      let ldVal = wordOf(lineB, pl.addr[5:2]);
      dbgLoad <= 1;
      dbgLoadAddr <= pl.addr;
      dbgLoadVal <= ldVal;
      dbgLoadIdx <= pick[1:0];
    end
    if (!ldHit) begin
      allocUsed <= 1;
      dbgAlloc <= 1;
      for (Integer i = 0; i < nMSHR; i = i + 1)
        if (freeOne(nMSHR - 1)[i]) mshr[i] <= { 1'b1, pLine, 2'd1 };
      if (victim(pLine)) begin
        outMsgQueue.enqResp(respMsg(vLineL, 0, metaNow(vSetL)[20:19] == 2,
                                    metaNow(vSetL)[20:19] == 2 ? lineB : dc512()));
        tagsA.upd(vSetL, 0);
        aW <= 1;
        aSet <= vSetL;
        dbgEvict <= 1;
        dbgEvictLine <= vLineL;
        if (replays(vLineL)) dbgReplay <= 1;
      end
      outMsgQueue.enqReq(reqMsg(pLine, 1));
    end
    lq <= ldHit ? vec(pick == 0 ? performed(lq[0]) : lq[0], pick == 1 ? performed(lq[1]) : lq[1],
                      pick == 2 ? performed(lq[2]) : lq[2], pick == 3 ? performed(lq[3]) : lq[3])
                : (victim(pLine) ? replayAll(vLineL) : lq);
  endrule

  -- the data array's one write port: this cycle's store (with the fill it
  -- read through, if any) or fill
  rule writeLines (iData || sW);
    lines.upd(sW ? sSet : iSet, sW ? sLine : iLine);
  endrule
endmodule

end XBlue.Examples.CcNoc
