-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.CcNoc.L1NB
import Examples.CcNoc.L2
/-
  Generated from Node.lean by tests/gen_top.py: the node with the
  non-blocking L1 data cache (mkCacheNB) in place of mkCache32.

  One node of the system (Node.bsv, PP.bsv, PPUtil.bsv): the core's L1 data
  and instruction caches, this node's slice of the shared L2 with its
  directory, and the protocol processor (PP) that keeps the L1 data caches
  coherent (MSI). Lines whose address bit 7 is the node's id live here.

  The directory keeps, for each L1 data cache and each of its 128 sets, the
  tag and {state, status} of the line it holds; status Y marks a downgrade
  request in flight. A request from an L1 (`parentInMsgQueue`) goes through
  three exclusive phases (`ppReqState`):

      InvalidateOthers  ask the other owner to downgrade, until none must
      SendL2            read the line from the L2 slice
      WaitL2            answer the requester with the line

  and a response from an L1 (a downgrade answer or a voluntary writeback)
  updates the directory and writes dirty data back to the L2.

  The instruction caches are not coherent: their misses go straight to main
  memory (`handleICacheOut`/`handleICacheIn`), interleaved with the L2's
  (`sendL2ToMem`/`getMemResp`), one outstanding request at a time.

  The message FIFOs of the L1s live in the L1 modules (`cacheD`, `cacheI`);
  the PP's state and rules are the node's, as bsc names them. The node also
  owns its two memory FIFOs (bsc's `memHostReq<n>`/`memHostResp<n>` in the
  top module).
-/

namespace XBlue.Examples.CcNoc

xblue module mkNodeNB#(Integer nMSHR);
  input Bit#(2) coreId;
  L2Cache cacheL2 <- mkL2Cache;
  CacheNB cacheD <- mkCacheNB(nMSHR);
  Cache32 cacheI <- mkCache32;
  cacheD.nth_node = coreId;
  cacheI.nth_node = coreId;
  MessageFifo parentInMsgQueue  <- mkMessageFifo;
  MessageFifo parentOutMsgQueue <- mkMessageFifo;
  FIFO2#(MainMemReq) memHostReq  <- mkFIFO2;
  FIFO2#(Bit#(512))  memHostResp <- mkFIFO2;
  Reg#(Bit#(32)) count      <- mkReg(0);
  Reg#(Bool)     trackIMem  <- mkReg(0);
  Reg#(Bool)     trackL2Mem <- mkReg(0);
  Wire#(Bool)    trackIMem0  <- mkDWire(0);
  Wire#(Bool)    trackL2Mem0 <- mkDWire(0);
  Wire#(Bool)    iOutFired   <- mkDWire(0);

  -- the directory: per L1 data cache, 128 entries {state, status} and tags
  RegFile#(Bit#(7), Bit#(3))  childState_0 <- mkRegFileFull;
  RegFile#(Bit#(7), Bit#(3))  childState_1 <- mkRegFileFull;
  RegFile#(Bit#(7), Bit#(19)) childTag_0   <- mkRegFileFull;
  RegFile#(Bit#(7), Bit#(19)) childTag_1   <- mkRegFileFull;
  Reg#(Bit#(2)) ppReqState  <- mkReg(0);   -- InvalidateOthers 0, SendL2 1, WaitL2 2
  Wire#(Bit#(2)) ppReqState0 <- mkDWire(0);

  ---- the message at the head of parentInMsgQueue ----
  Bit#(545) m = parentInMsgQueue.first;
  Bool headIsReq  = parentInMsgQueue.notEmpty && !m[544];
  Bool headIsResp = parentInMsgQueue.notEmpty && m[544];
  -- Req {fromChild[30], core[29:28], addr[27:2], state[1:0]};
  -- Resp {fromChild[543], core[542:541], addr[540:515], state[514:513], data}
  Bit#(26) qAddr = m[27:2];
  Bit#(2)  qCore = m[29:28];
  Bit#(2)  qState = m[1:0];
  Bit#(26) sAddr = m[540:515];
  Bit#(2)  sCore = m[542:541];
  Bit#(2)  sState = m[514:513];

  -- the directory's view of a line: each L1's state, I unless the tag matches
  function Bit#(3) entryOf(Integer c, Bit#(26) a) =
    c == 0 ? (childTag_0.sub(a[6:0]) == a[25:7] ? childState_0.sub(a[6:0]) : 0)
           : (childTag_1.sub(a[6:0]) == a[25:7] ? childState_1.sub(a[6:0]) : 0);
  function Bit#(2) stOf(Integer c, Bit#(26) a) = entryOf(c, a)[2:1];
  function Bool pendingOf(Integer c, Bit#(26) a) = entryOf(c, a)[0];
  function Bit#(2) stCore(Bit#(2) c, Bit#(26) a) = c == 0 ? stOf(0, a) : (c == 1 ? stOf(1, a) : 0);
  function Bool allInvalid(Bit#(26) a) = stOf(0, a) == 0 && stOf(1, a) == 0;
  -- calWaitForOtherCores
  function Bool mustWait(Bit#(2) c, Bit#(2) want, Bit#(26) a) =
    stCore(c, a) == want ? 0 :
    ((want == 2 && stCore(c, a) < 2) ? ((c != 0 && stOf(0, a) > 0) || (c != 1 && stOf(1, a) > 0)) :
    ((want == 1 && stCore(c, a) < 1) ? ((c != 0 && stOf(0, a) == 2) || (c != 1 && stOf(1, a) == 2)) : 0));
  -- whom to downgrade (the last core that qualifies), and to what
  function Bool needM(Bit#(2) c, Bit#(2) want, Bit#(26) a) = want == 2 && stCore(c, a) < 2;
  function Bool needS(Bit#(2) c, Bit#(2) want, Bit#(26) a) = !needM(c, want, a) && want == 1 && stCore(c, a) < 1;
  function Bool victimOk(Integer i, Bit#(2) c, Bit#(2) want, Bit#(26) a) = c != i && !pendingOf(i, a) &&
    (needM(c, want, a) ? stOf(i, a) > 0 : (needS(c, want, a) && stOf(i, a) == 2));
  Bool sendDown = !allInvalid(qAddr) && (victimOk(0, qCore, qState, qAddr) || victimOk(1, qCore, qState, qAddr));
  Bit#(2) downId = victimOk(1, qCore, qState, qAddr) ? 1 : 0;
  Bool answerNow = allInvalid(qAddr) || !mustWait(qCore, qState, qAddr);


  ---- the router side ----
  method Bool canAccept = parentInMsgQueue.canEnqReq && cacheD.canEnqResp && cacheD.canEnqReq
    && parentInMsgQueue.canEnqResp;
  method Bool hasFromParent = parentOutMsgQueue.notEmpty;
  method Bool hasFromChild = cacheD.outNotEmpty;
  method Bit#(545) fromParentV = parentOutMsgQueue.first;
  method Bit#(545) fromChildV = cacheD.outFirst;
  method Action fromParent();
    parentOutMsgQueue.deq();
  endmethod
  method Action fromChild();
    cacheD.outDeq();
  endmethod
  -- a message from the network; bsc keeps the network's bits as the union pad
  method Action toParent(Bit#(545) x);
    if (x[544]) parentInMsgQueue.enqResp({ 1'b1, x[543:0] });
    else parentInMsgQueue.enqReq({ 1'b0, x[543:0] });
  endmethod
  method Action toChild(Bit#(545) x);
    if (x[544]) cacheD.enqResp({ 1'b1, x[543:0] });
    else cacheD.enqReq({ 1'b0, x[543:0] });
  endmethod
  ---- the core side ----
  method Bool rdySendReqData(CacheReq r) = cacheD.rdyPutFromProc(r);
  method Bool dbg_load = cacheD.dbg_load;
  method Bit#(32) dbg_load_addr = cacheD.dbg_load_addr;
  method Bit#(32) dbg_load_val = cacheD.dbg_load_val;
  method Bool dbg_store = cacheD.dbg_store;
  method Bit#(32) dbg_store_addr = cacheD.dbg_store_addr;
  method Bit#(4) dbg_store_be = cacheD.dbg_store_be;
  method Bit#(32) dbg_store_data = cacheD.dbg_store_data;
  method Bool dbg_in = cacheD.dbg_in;
  method Bit#(26) dbg_in_line = cacheD.dbg_in_line;
  method Bit#(2) dbg_in_state = cacheD.dbg_in_state;
  method Bool dbg_evict = cacheD.dbg_evict;
  method Bit#(26) dbg_evict_line = cacheD.dbg_evict_line;
  method Bool dbg_alloc = cacheD.dbg_alloc;
  method Bool dbg_replay = cacheD.dbg_replay;
  method Bit#(2) dbg_load_idx = cacheD.dbg_load_idx;
  method Bool dbg_acc_load = cacheD.dbg_acc_load;
  method Bool dbg_acc_store = cacheD.dbg_acc_store;
  method Bit#(68) dbg_acc_req = cacheD.dbg_acc_req;
  method Bool dbg_release = cacheD.dbg_release;
  method Bit#(32) dbg_rel_val = cacheD.dbg_rel_val;
  method Bool rdySendReqInstr = cacheI.rdyPutFromProc;
  method Bool rdyGetRespData = cacheD.rdyGetToProc;
  method Bool rdyGetRespInstr = cacheI.rdyGetToProc;
  method Bit#(32) respData = cacheD.toProc;
  method Bit#(32) respInstr = cacheI.toProc;
  method Action sendReqData(CacheReq r);
    cacheD.putFromProc(r);
  endmethod
  method Action sendReqInstr(CacheReq r);
    cacheI.putFromProc(r);
  endmethod
  method Action getRespData();
    cacheD.getToProc();
  endmethod
  method Action getRespInstr();
    cacheI.getToProc();
  endmethod
  ---- the memory side ----
  method Bool memReqNotEmpty = memHostReq.notEmpty;
  method MainMemReq memReqFirst = memHostReq.first;
  method Bool memRespNotFull = memHostResp.notFull;
  method Action memReqDeq();
    memHostReq.deq();
  endmethod
  method Action memRespEnq(Bit#(512) x);
    memHostResp.enq(x);
  endmethod

  rule snapshot;
    ppReqState0 <= ppReqState;
    trackIMem0 <= trackIMem;
    trackL2Mem0 <= trackL2Mem;
  endrule

  ---- the protocol processor ----
  -- WaitL2: the line is read; answer the requester and record its state
  rule processInMsgReqReceiveL2 (headIsReq && ppReqState0 == 2 &&
      (!answerNow || (cacheL2.rdyGetToProc && parentOutMsgQueue.canEnqResp)));
    if (answerNow) begin
      cacheL2.getToProc();
      if (qCore[0]) begin
        childState_1.upd(qAddr[6:0], { qState, 1'b0 });
        childTag_1.upd(qAddr[6:0], qAddr[25:7]);
      end else begin
        childState_0.upd(qAddr[6:0], { qState, 1'b0 });
        childTag_0.upd(qAddr[6:0], qAddr[25:7]);
      end
      parentInMsgQueue.deq();
      parentOutMsgQueue.enqResp({ 1'b1, 1'b0, qCore, qAddr, qState, 1'b1, cacheL2.toProc });
    end
    ppReqState <= answerNow ? 0 : 2;
  endrule

  -- SendL2: no other copy is in the way any more; read the line
  rule processInMsgReqWithOnlyL2Cache (headIsReq && ppReqState0 == 1 &&
      (!answerNow || cacheL2.rdyPutFromProc));
    if (answerNow) cacheL2.putFromProc(MainMemReq { write: 0, addr: qAddr, data: dc512() });
    ppReqState <= answerNow ? 2 : 1;
  endrule

  -- InvalidateOthers: ask one other L1 to downgrade (to I for M, to S for S)
  rule processInMsgReqAndSendOutMsg (headIsReq && ppReqState0 == 0 &&
      (!sendDown || parentOutMsgQueue.canEnqReq));
    if (sendDown) begin
      parentOutMsgQueue.enqReq({ 1'b0, dc513(), 1'b0, downId, qAddr,
                                 needM(qCore, qState, qAddr) ? 2'd0 : 2'd1 });
      if (downId[0]) childState_1.upd(qAddr[6:0], { childState_1.sub(qAddr[6:0])[2:1], 1'b1 });
      else childState_0.upd(qAddr[6:0], { childState_0.sub(qAddr[6:0])[2:1], 1'b1 });
    end
    ppReqState <= sendDown ? 0 : 1;
  endrule

  -- a response from an L1: record its new state; write dirty data back
  Bit#(2) oldSt = stCore(sCore, sAddr);
  Bool dirtyDown = oldSt == 2 && sState < 2;
  Bool down = !(oldSt <= sState) && (dirtyDown || (oldSt == 1 && sState < 1));
  rule processInMsgResp (headIsResp && !allInvalid(sAddr) &&
      (!(dirtyDown && !(oldSt <= sState) && m[512]) || cacheL2.rdyPutFromProc));
    if (oldSt <= sState || down) parentInMsgQueue.deq();
    if (dirtyDown && !(oldSt <= sState) && m[512])
      cacheL2.putFromProc(MainMemReq { write: 1, addr: sAddr, data: m[511:0] });
    if (sCore[0]) begin
      childState_1.upd(sAddr[6:0], { down ? sState : oldSt, 1'b0 });
      childTag_1.upd(sAddr[6:0], sAddr[25:7]);
    end else begin
      childState_0.upd(sAddr[6:0], { down ? sState : oldSt, 1'b0 });
      childTag_0.upd(sAddr[6:0], sAddr[25:7]);
    end
  endrule

  ---- memory ----
  -- the I-cache's request (it is not coherent: straight to memory)
  rule handleICacheOut (!trackIMem0 && !trackL2Mem0 && cacheI.outNotEmpty &&
      (cacheI.outFirst[544] || memHostReq.notFull));
    iOutFired <= 1;
    cacheI.outDeq();
    if (!cacheI.outFirst[544]) begin
      trackIMem <= 1;
      memHostReq.enq(MainMemReq { write: 0, addr: cacheI.outFirst[27:2], data: dc512() });
    end
  endrule
  rule sendL2ToMem (!iOutFired && !trackIMem0 && !trackL2Mem0 && cacheL2.rdyGetToMem && memHostReq.notFull);
    cacheL2.getToMem();
    memHostReq.enq(cacheL2.toMem);
    trackL2Mem <= 1;
  endrule
  rule getMemResp (!trackIMem0 && trackL2Mem0 && cacheL2.rdyPutFromMem && memHostResp.notEmpty);
    memHostResp.deq();
    cacheL2.putFromMem(memHostResp.first);
    trackL2Mem <= 0;
  endrule
  rule handleICacheIn (trackIMem0 && !trackL2Mem0 && memHostResp.notEmpty && cacheI.canEnqResp);
    memHostResp.deq();
    cacheI.enqResp({ 1'b1, 1'b0, coreId, dc26(), 2'd1, 1'b1, memHostResp.first });
    trackIMem <= 0;
  endrule
  rule increment;
    count <= count + 1;
  endrule
endmodule

end XBlue.Examples.CcNoc
