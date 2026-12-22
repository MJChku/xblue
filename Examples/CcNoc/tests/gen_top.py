# Generates Examples/CcNoc/Top.lean (the system top module and its schedule).
import sys
out = sys.argv[1]
NB = len(sys.argv) > 2 and sys.argv[2] == 'nb'

def node_internal(n):
    L2 = f'{n}.cacheL2'
    s = [f'{L2}.handleMiss', f'{L2}.handleSendMiss', f'{L2}.handleWaitFill', f'{L2}.clData.moveToOutFIFO',
         f'{L2}.handleWriteBack', f'{L2}.enqHitQ',
         f'{n}.processInMsgReqReceiveL2', f'{n}.processInMsgReqWithOnlyL2Cache', f'{n}.processInMsgReqAndSendOutMsg',
         f'{n}.processInMsgResp', f'{n}.handleICacheOut', f'{n}.sendL2ToMem', f'{n}.getMemResp']
    for c in ('cacheD', 'cacheI'):
        C = f'{n}.{c}'
        if NB and c == 'cacheD':
            s += [f'{C}.fill', f'{C}.downgrade', f'{C}.storeHead', f'{C}.loadPerform', f'{C}.writeLines']
            continue
        s += [f'{C}.processInMsgReq', f'{C}.cau.clData.moveToOutFIFO', f'{C}.cau.afterBramResp', f'{C}.waitCAUResp',
              f'{C}.afterCAUInMsgReq', f'{C}.handleWaitFill', f'{C}.cau.updateCount']
    return s

def router_internal(r):
    return [f'{r}.rl_Switch_Arbitration', f'{r}.rl_Switch_Traversal'] + \
           [f'{r}.rl_enqOutLatch'] + [f'{r}.rl_enqOutLatch_{k}' for k in range(1, 5)] + [f'{r}.doInitialize']

def core(i, n):
    rv = f'core{i}_rv_core'
    return [f'core{i}_responseI', f'core{i}_responseD', f'core{i}_responseMMIO',
            f'{rv}.writeback', f'{rv}.execute', f'{rv}.count_up', f'{rv}.fetch',
            f'core{i}_requestI', f'{n}.handleICacheIn', f'{n}.increment', f'{n}.cacheI.counter',
            f'core{i}_requestD', f'putMsgFromRemoteNode' + ('' if i == 0 else '_1')] + ([] if NB else [f'{n}.cacheD.counter']) + [
            f'core{i}_requestMMIO', f'core{i}_tic',
            f'{rv}.decode', f'{rv}.administrative_konata_commit', f'{rv}.administrative_konata_flush',
            f'{rv}.do_tic_logging']

def commits():
    s = ['mainMem.bram.stageReadResponseAlways']
    for n in ('node0', 'node1'):
        s += [f'{n}.cacheL2.clData.stageReadResponseAlways'] + \
             ([] if NB else [f'{n}.cacheD.cau.clData.stageReadResponseAlways']) + \
             [f'{n}.cacheI.cau.clData.stageReadResponseAlways']
    # primitives (all read the cycle start, so the order among them is free)
    s += ['mainMem.bram.commit', 'mainMem.bram.outData.commit', 'mainMem.bram.outData.ff.commit', 'mem_turn.commit']
    for n in ('node0', 'node1'):
        L2 = f'{n}.cacheL2'
        s += [f'{L2}.clData.commit', f'{L2}.clData.outData.commit', f'{L2}.clData.outData.ff.commit',
              f'{L2}.outterReqQ.commit', f'{L2}.outterRespQ.commit']
        for c in ('cacheD', 'cacheI'):
            C = f'{n}.{c}'
            if NB and c == 'cacheD':
                s += [f'{C}.inMsgQueue.req_fifo.commit', f'{C}.inMsgQueue.resp_fifo.commit',
                      f'{C}.outMsgQueue.req_fifo.commit', f'{C}.outMsgQueue.resp_fifo.commit']
                continue
            s += [f'{C}.cau.clData.commit', f'{C}.cau.clData.outData.commit', f'{C}.cau.clData.outData.ff.commit',
                  f'{C}.cau.reqFifo.commit', f'{C}.currReqQ.commit',
                  f'{C}.inMsgQueue.req_fifo.commit', f'{C}.inMsgQueue.resp_fifo.commit',
                  f'{C}.outMsgQueue.req_fifo.commit', f'{C}.outMsgQueue.resp_fifo.commit']
        s += [f'{n}.parentInMsgQueue.req_fifo.commit', f'{n}.parentInMsgQueue.resp_fifo.commit',
              f'{n}.parentOutMsgQueue.req_fifo.commit', f'{n}.parentOutMsgQueue.resp_fifo.commit',
              f'{n}.memHostReq.commit', f'{n}.memHostResp.commit']
    for i in (0, 1):
        rv = f'core{i}_rv_core'
        s += [f'{rv}.f2d.commit', f'{rv}.d2e.commit', f'{rv}.e2w.commit', f'{rv}.retired.commit',
              f'{rv}.squashed.commit', f'core{i}_ireq.commit', f'core{i}_dreq.commit', f'core{i}_mmioreq.commit']
    for r in ('router0', 'router1'):
        for k in range(5):
            s += [f'{r}.inputBuffer_{k}.commit', f'{r}.inputBuffer_{k}.ff.commit',
                  f'{r}.outputLatch_{k}.commit', f'{r}.outputLatch_{k}.ff.commit']
    return s

snap = ['snapshot'] + [f'{n}.snapshot' for n in ('node0', 'node1')] + \
       [f'{n}.{c}.snapshot' for n in ('node0', 'node1') for c in (('cacheI',) if NB else ('cacheD', 'cacheI'))] + \
       [f'{n}.cacheL2.snapshot' for n in ('node0', 'node1')]
sched = snap + ['sendMsg', 'issueMsgFromLocalNode', 'sendMsg_1', 'issueMsgFromLocalNode_1', 'routerPut'] + \
    router_internal('router0') + router_internal('router1') + ['routerGet', 'getMemReq', 'putMemResp',
    'mainMem.bram.moveToOutFIFO'] + ['mainMem.dl.try_move'] + [f'mainMem.dl.try_move_{k}' for k in range(1, 19)] + \
    ['mainMem.deq'] + node_internal('node0') + node_internal('node1') + core(0, 'node0') + core(1, 'node1') + \
    commits() + ['interfaces']

def core_decl(i):
    return f'''  Pipelined core{i}_rv_core <- mkPipelined;
  core{i}_rv_core.coreId = {i};
  FIFO2#(Mem) core{i}_ireq    <- mkFIFO2;
  FIFO2#(Mem) core{i}_dreq    <- mkFIFO2;
  FIFO2#(Mem) core{i}_mmioreq <- mkFIFO2;
  Reg#(Bit#(32)) core{i}_cycle_count <- mkReg(0);
  Wire#(Bool) mmio{i}W <- mkDWire(0);
  Wire#(Mem)  mmio{i}R <- mkDWire(0);
  method Bool mmio{i}_valid = mmio{i}W;
  method Bit#(4) mmio{i}_byte_en = mmio{i}R.byte_en;
  method Bit#(32) mmio{i}_addr = mmio{i}R.addr;
  method Bit#(32) mmio{i}_data = mmio{i}R.data;
'''

def core_rules(i, n):
    rv = f'core{i}_rv_core'
    return f'''  -- mkCore {i}: the core's ports to its node (bsc does not lift a condition on
  -- getIReq's or getDReq's result into these guards)
  rule core{i}_tic;
    core{i}_cycle_count <= core{i}_cycle_count + 1;
  endrule
  rule core{i}_requestI ({n}.rdySendReqInstr && {rv}.rdyIReq && core{i}_ireq.notFull);
    {rv}.getIReq();
    core{i}_ireq.enq({rv}.iReq);
    {n}.sendReqInstr({rv}.iReq);
  endrule
  rule core{i}_responseI ({n}.rdyGetRespInstr && {rv}.rdyIResp && core{i}_ireq.notEmpty);
    {n}.getRespInstr();
    core{i}_ireq.deq();
    {rv}.getIResp(core{i}_ireq.first with {{ data = {n}.respInstr }});
  endrule
  rule core{i}_requestD ({n}.rdySendReqData{'(' + rv + '.dReq)' if NB else ''} && {rv}.rdyDReq && core{i}_dreq.notFull);
    {rv}.getDReq();
    if ({rv}.dReq.byte_en == 0) core{i}_dreq.enq({rv}.dReq);
    {n}.sendReqData({rv}.dReq);
  endrule
  rule core{i}_responseD ({n}.rdyGetRespData && {rv}.rdyDResp && core{i}_dreq.notEmpty);
    {n}.getRespData();
    core{i}_dreq.deq();
    {rv}.getDResp(core{i}_dreq.first with {{ data = {n}.respData }});
  endrule
  -- MMIO: the testbench prints and stops on these (mmio{i}_* outputs)
  rule core{i}_requestMMIO ({rv}.rdyMMIOReq && core{i}_mmioreq.notFull);
    {rv}.getMMIOReq();
    core{i}_mmioreq.enq({rv}.mmioReq);
    mmio{i}W <= 1;
    mmio{i}R <= {rv}.mmioReq;
  endrule
  rule core{i}_responseMMIO ({rv}.rdyMMIOResp && core{i}_mmioreq.notEmpty);
    core{i}_mmioreq.deq();
    {rv}.getMMIOResp(core{i}_mmioreq.first);
  endrule
'''

def rnode(i, n, r, sfx):
    return f'''  -- mkRouterNode {i}: between node {i} and its router's local port
  Bit#(545) msg{i} = inflight_msg{sfx}[544:0];
  rule sendMsg{sfx} (inflight{i}0 && {r}.rdyPut4);
    {r}.putFlit4(Flit {{ dest: destination(msg{i}), nextDir: 5'h0a, flitData: zeroExtend(msg{i}) }});
    inflight_msg{sfx} <= {{ 1'b0, dc545() }};
  endrule
  rule issueMsgFromLocalNode{sfx} (!inflight{i}0 && ({n}.hasFromParent || {n}.hasFromChild));
    if ({n}.hasFromParent) begin
      {n}.fromParent();
      inflight_msg{sfx} <= {{ 1'b1, {n}.fromParentV }};
    end else begin
      {n}.fromChild();
      inflight_msg{sfx} <= {{ 1'b1, {n}.fromChildV }};
    end
  endrule
  rule putMsgFromRemoteNode{sfx} ({r}.hasFlit4 && {n}.canAccept);
    {r}.getFlit4();
    if (fromChild({r}.flit4.flitData[544:0])) {n}.toParent({r}.flit4.flitData[544:0]);
    else {n}.toChild({r}.flit4.flitData[544:0]);
  endrule
'''

src = f'''-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.CcNoc.Node
import Examples.CcNoc.Router
import Examples.CcNoc.Core
import Examples.CcNoc.MainMem

/-
  The whole system (top_pipelined.bsv, MainMem.bsv, DelayLine.bsv): two
  nodes, each a core with its L1s and an L2 slice with its directory, two
  routers joined east–west by registered links, and main memory (a BRAM of
  2^26 lines behind a 20-stage delay line) shared round-robin between the
  nodes.

      core0 ─ node0 ─ router0 ══ router1 ─ node1 ─ core1
                 └──────── main memory ────────┘

  Generated by tests/gen_top.py (the schedule is long): the rules run in
  bsc's logical execution order for mktop_pipelined, each submodule's rules
  where bsc places them between its methods, and the primitives' `commit`s
  last. Outputs: each core's MMIO requests (`mmio<i>_*`), which the
  testbench prints and stops on, as the original does with $fwrite/$finish.
  Not ported: the original's second, unused BRAM (`bram`, never accessed).

  `rst` (bsc's reset) loads every register; the arrays start cleared. Main
  memory's RAM is the testbench's (`mem_*`, `mem_rdata`: a request is
  answered the next cycle, as BRAM1Load does), loaded with memlines.vmh as
  bsc's BRAM is.
-/

namespace XBlue.Examples.CcNoc
set_option maxHeartbeats 0
set_option maxRecDepth 100000

xblue module mkTop;
  input Bit#(512) mem_rdata;
  MainMem mainMem <- mkMainMem;
  mainMem.mem_rdata = mem_rdata;
  -- the RAM request registered last cycle, sampled before anything runs
  Wire#(Bool) memEnW <- mkDWire(0);
  Wire#(Bool) memWeW <- mkDWire(0);
  Wire#(Bit#(26)) memAddrW <- mkDWire(0);
  Wire#(Bit#(512)) memWdataW <- mkDWire(0);
  method Bool mem_en = memEnW;
  method Bool mem_we = memWeW;
  method Bit#(26) mem_addr = memAddrW;
  method Bit#(512) mem_wdata = memWdataW;
  FIFO2#(Bit#(2)) mem_turn <- mkFIFO2;
  Reg#(Bit#(2)) last_turn <- mkReg(0);
  Node node0 <- mkNode;
  Node node1 <- mkNode;
  node0.coreId = 0;
  node1.coreId = 1;
''' + core_decl(0) + core_decl(1) + '''  Router router0 <- mkRouter;
  Router router1 <- mkRouter;
  router0.nth_node = 0;
  router1.nth_node = 1;
  -- the registered links between the routers ({valid, flit})
  Reg#(MaybeFlit) r1_link3 <- mkReg(0);
  Reg#(MaybeFlit) r0_link1 <- mkReg(0);
  -- mkRouterNode's message in flight to the router ({valid, message})
  Reg#(Bit#(546)) inflight_msg   <- mkReg(0);
  Reg#(Bit#(546)) inflight_msg_1 <- mkReg(0);
  Wire#(Bool) inflight00 <- mkDWire(0);
  Wire#(Bool) inflight10 <- mkDWire(0);

  -- a message from a child goes to the line's home node (address bit 7);
  -- one from a parent to the core it names
  function Bool fromChild(Bit#(545) x) = x[544] ? x[543] : x[30];
  function Bit#(2) destination(Bit#(545) x) =
    x[544] ? (x[543] ? { 1'b0, x[522] } : x[542:541]) : (x[30] ? { 1'b0, x[9] } : x[29:28]);

  rule snapshot;
    inflight00 <= inflight_msg[545];
    inflight10 <= inflight_msg_1[545];
    memEnW <= mainMem.memEn;
    memWeW <= mainMem.memWe;
    memAddrW <= mainMem.memAddr;
    memWdataW <= mainMem.memWdata;
  endrule

''' + rnode(0, 'node0', 'router0', '') + rnode(1, 'node1', 'router1', '_1') + '''
  -- the links: a flit leaving router 1 west arrives at router 0 east the
  -- next cycle, and back
  rule routerPut ((!r1_link3.valid || router0.rdyPut1) && (!r0_link1.valid || router1.rdyPut3));
    if (r1_link3.valid) begin
      router0.putFlit1(r1_link3.v);
      r1_link3 <= { 1'b0, dc1031() };
    end
    if (r0_link1.valid) begin
      router1.putFlit3(r0_link1.v);
      r0_link1 <= { 1'b0, dc1031() };
    end
  endrule
  rule routerGet;
    if (router1.hasFlit3) begin
      router1.getFlit3();
      r1_link3 <= MaybeFlit { valid: 1, v: router1.flit3 };
    end
    if (router0.hasFlit1) begin
      router0.getFlit1();
      r0_link1 <= MaybeFlit { valid: 1, v: router0.flit1 };
    end
  endrule

  -- main memory, shared round-robin; mem_turn remembers whose answer is next
  Bool take0 = node0.memReqNotEmpty && (last_turn != 0 || !node1.memReqNotEmpty);
  Bool take1 = node1.memReqNotEmpty && (last_turn != 1 || !node0.memReqNotEmpty);
  rule getMemReq ((node0.memReqNotEmpty || node1.memReqNotEmpty) &&
      (take0 ? mainMem.canPut && mem_turn.notFull : (!take1 || (mainMem.canPut && mem_turn.notFull))));
    if (take0) begin
      mainMem.put(node0.memReqFirst);
      node0.memReqDeq();
      mem_turn.enq(0);
      last_turn <= 0;
    end else if (take1) begin
      mainMem.put(node1.memReqFirst);
      node1.memReqDeq();
      mem_turn.enq(1);
      last_turn <= 1;
    end
  endrule
  rule putMemResp (mainMem.canGet && mem_turn.notEmpty &&
      (mem_turn.first == 0 ? node0.memRespNotFull : (mem_turn.first != 1 || node1.memRespNotFull)));
    mainMem.get();
    mem_turn.deq();
    if (mem_turn.first == 0) node0.memRespEnq(mainMem.first);
    else if (mem_turn.first == 1) node1.memRespEnq(mainMem.first);
  endrule

''' + core_rules(0, 'node0') + core_rules(1, 'node1') + '''
  schedule ''' + '\n    ≫ '.join(' ≫ '.join(sched[i:i+4]) for i in range(0, len(sched), 4)) + ''';
endmodule

end XBlue.Examples.CcNoc
'''
open(out, 'w').write(src)

# ---- the non-blocking variant: Top with mkNodeNB (its L1 D-caches are mkCacheNB)
DBG = [('Bool', 'load'), ('Bit#(32)', 'load_addr'), ('Bit#(32)', 'load_val'), ('Bool', 'store'),
       ('Bit#(32)', 'store_addr'), ('Bit#(4)', 'store_be'), ('Bit#(32)', 'store_data'), ('Bool', 'in'),
       ('Bit#(26)', 'in_line'), ('Bit#(2)', 'in_state'), ('Bool', 'evict'), ('Bit#(26)', 'evict_line'),
       ('Bool', 'alloc'), ('Bool', 'replay'), ('Bit#(2)', 'load_idx'), ('Bool', 'acc_load'),
       ('Bool', 'acc_store'), ('Bit#(68)', 'acc_req'), ('Bool', 'release'), ('Bit#(32)', 'rel_val')]
if NB:
    t = open(out).read()
    t = t.replace('import Examples.CcNoc.Node\n', 'import Examples.CcNoc.NodeNB\n')
    t = t.replace('xblue module mkTop;\n', 'xblue module mkTopNB#(Integer nMSHR);\n')
    t = t.replace('  Node node0 <- mkNode;\n  Node node1 <- mkNode;\n',
                  '  NodeNB node0 <- mkNodeNB(nMSHR);\n  NodeNB node1 <- mkNodeNB(nMSHR);\n' +
                  ''.join(f'  method {ty} dbg{i}_{n} = node{i}.dbg_{n};\n' for i in (0, 1) for ty, n in DBG))
    t = t.replace('\nend XBlue.Examples.CcNoc\n', '\n' + ''.join(
        f'xblue module mkTopNB{k} = TopNB mkTopNB({k});\n' for k in (1, 2, 4)) + '\nend XBlue.Examples.CcNoc\n')
    t = t.replace('''  The whole system (top_pipelined.bsv, MainMem.bsv, DelayLine.bsv): two''',
                  '''  Stage 2: the system of Top.lean with non-blocking L1 data caches
  (mkCacheNB, L1NB.lean) of nMSHR MSHRs each; mkTopNB1/2/4 fix nMSHR.
  Everything else is the stage-1 port. The `dbg<i>_*` outputs carry each
  L1's events to the invariant monitor (tests/sys_nb.py).

  The whole system (top_pipelined.bsv, MainMem.bsv, DelayLine.bsv): two''')
    open(out, 'w').write(t)
    # NodeNB.lean from Node.lean
    node = open(out.replace('TopNB.lean', 'Node.lean')).read()
    node = node.replace('import Examples.CcNoc.L1\n', 'import Examples.CcNoc.L1NB\n')
    node = node.replace('xblue module mkNode;\n', 'xblue module mkNodeNB#(Integer nMSHR);\n')
    node = node.replace('  Cache32 cacheD <- mkCache32;\n', '  CacheNB cacheD <- mkCacheNB(nMSHR);\n')
    node = node.replace('  method Bool rdySendReqData = cacheD.rdyPutFromProc;\n',
                        '  method Bool rdySendReqData(CacheReq r) = cacheD.rdyPutFromProc(r);\n' +
                        ''.join(f'  method {ty} dbg_{n} = cacheD.dbg_{n};\n' for ty, n in DBG))
    node = node.replace('''/-
  One node of the system''', '''/-
  Generated from Node.lean by tests/gen_top.py: the node with the
  non-blocking L1 data cache (mkCacheNB) in place of mkCache32.

  One node of the system''')
    open(out.replace('TopNB.lean', 'NodeNB.lean'), 'w').write(node)
