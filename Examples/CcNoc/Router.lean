-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.CcNoc.Prims
/-
  The network-on-chip router (Router.bsv, CrossbarSwitch.bsv, MatrixArbiter.bsv).

  A 5-port router (north, east, south, west, local): a 4-entry bypass input
  buffer per port, a matrix arbiter per output port, a crossbar of one-flit
  buffers, and a 1-entry bypass output latch per port. Everything is a
  bypass, so a flit put into an empty input buffer reaches its output latch,
  and can be taken from it, in the same cycle:

      putFlit_i ≫ rl_Switch_Arbitration ≫ rl_Switch_Traversal
                ≫ rl_enqOutLatch_o ≫ getFlit_o

  Routing is dimension-ordered (X then Y) on a 2-bit node id {y, x}.
-/

namespace XBlue.Examples.CcNoc

xblue typedef struct {
  Bit#(2)    dest;
  Bit#(5)    nextDir;    -- one-hot direction, 0 = none
  Bit#(1024) flitData;
} Flit;

xblue typedef struct { Bool valid; Flit v; } MaybeFlit;

-- mkOutPortArbiter = mkMatrixArbiter(5). Bit 5*i+j of `pb` is
-- priorityBits[i][j]: requester i is above j when it is set.
xblue module mkMatrixArbiter;
  Reg#(Bool)     inited <- mkReg(0);
  Reg#(Bit#(25)) pb     <- mkReg(33554431);

  -- requester `idx` may go if no requester above it asks
  function Bool permit(Bit#(5) req, Integer idx) =
    (req & { (4 > idx ? ~pb[idx * 5 + 4] : pb[4 * 5 + idx]),
             (3 > idx ? ~pb[idx * 5 + 3] : pb[3 * 5 + idx]),
             (2 > idx ? ~pb[idx * 5 + 2] : pb[2 * 5 + idx]),
             (1 > idx ? ~pb[idx * 5 + 1] : pb[1 * 5 + idx]),
             (0 > idx ? ~pb[idx * 5 + 0] : pb[0 * 5 + idx]) }) == 0;
  -- the granted index (bsc folds the `?` default of getGrantIdx to 0)
  function Bit#(3) winner(Bit#(5) req) =
    (req[4] && permit(req, 4)) ? 4 : ((req[3] && permit(req, 3)) ? 3 :
    ((req[2] && permit(req, 2)) ? 2 : ((req[1] && permit(req, 1)) ? 1 : 0)));

  method Bool rdyInitialize = !inited;
  method Bit#(5) grant(Bit#(5) req) = req == 0 ? 0 : (1 << winner(req));

  -- getArbit's update: the winner drops below everyone, the rest stay
  method Action update(Bit#(5) req);
    let w = winner(req);
    if (req != 0)
      for (Integer i = 0; i < 5; i = i + 1)
        for (Integer j = 0; j < 5; j = j + 1)
          pb[i * 5 + j : i * 5 + j] <= w == i ? 1'b0 : (w == j ? 1'b1 : pb[i * 5 + j]);
  endmethod

  method Action init();
    pb[0:0] <= 1'b0;
    pb[6:6] <= 1'b0;
    pb[12:12] <= 1'b0;
    pb[18:18] <= 1'b0;
    pb[24:24] <= 1'b0;
    inited <= 1;
  endmethod
endmodule

xblue module mkRouter;
  input Bit#(2) nth_node;
  -- Directions (one-hot) and their port numbers
    function Bit#(3) dirToPort(Bit#(5) d) =
    d == 1 ? 0 : (d == 2 ? 1 : (d == 4 ? 2 : (d == 8 ? 3 : (d == 16 ? 4 : 7))));

  -- getRoutingInfo: X first (east/west), then Y (south/north)
  function Bit#(5) routeTo(Bit#(2) self, Bit#(2) dest) =
    self[0] < dest[0] ? 2 : (self[0] > dest[0] ? 8 :
    (self[1] < dest[1] ? 4 : (self[1] > dest[1] ? 1 : 16)));
  Reg#(Bool) inited <- mkReg(0);
  -- arbResBuf: mkBypassFIFO (a CReg), {valid, grants}
  Reg#(Bit#(6)) arbResBuf_rv <- mkReg(0);

  SizedBypassFIFOF#(Flit) inputBuffer_0 <- mkSizedBypassFIFOF(4, 2);
  SizedBypassFIFOF#(Flit) inputBuffer_1 <- mkSizedBypassFIFOF(4, 2);
  SizedBypassFIFOF#(Flit) inputBuffer_2 <- mkSizedBypassFIFOF(4, 2);
  SizedBypassFIFOF#(Flit) inputBuffer_3 <- mkSizedBypassFIFOF(4, 2);
  SizedBypassFIFOF#(Flit) inputBuffer_4 <- mkSizedBypassFIFOF(4, 2);
  MatrixArbiter outPortArbiter_0 <- mkMatrixArbiter;
  MatrixArbiter outPortArbiter_1 <- mkMatrixArbiter;
  MatrixArbiter outPortArbiter_2 <- mkMatrixArbiter;
  MatrixArbiter outPortArbiter_3 <- mkMatrixArbiter;
  MatrixArbiter outPortArbiter_4 <- mkMatrixArbiter;
  -- the crossbar: row i holds the flit from input i to each output (EHRs)
  Reg#(Vector#(5, MaybeFlit)) cbSwitch_0 <- mkReg(0);
  Reg#(Vector#(5, MaybeFlit)) cbSwitch_1 <- mkReg(0);
  Reg#(Vector#(5, MaybeFlit)) cbSwitch_2 <- mkReg(0);
  Reg#(Vector#(5, MaybeFlit)) cbSwitch_3 <- mkReg(0);
  Reg#(Vector#(5, MaybeFlit)) cbSwitch_4 <- mkReg(0);
  BypassFIFOF1#(Flit) outputLatch_0 <- mkBypassFIFOF1;
  BypassFIFOF1#(Flit) outputLatch_1 <- mkBypassFIFOF1;
  BypassFIFOF1#(Flit) outputLatch_2 <- mkBypassFIFOF1;
  BypassFIFOF1#(Flit) outputLatch_3 <- mkBypassFIFOF1;
  BypassFIFOF1#(Flit) outputLatch_4 <- mkBypassFIFOF1;

  -- which inputs want output port o
  function Bool wants(Bool ne, Flit f, Integer o) = ne && dirToPort(f.nextDir) == o;
  function Bit#(5) requests(Integer o) =
    { wants(inputBuffer_4.notEmpty, inputBuffer_4.first, o),
      wants(inputBuffer_3.notEmpty, inputBuffer_3.first, o),
      wants(inputBuffer_2.notEmpty, inputBuffer_2.first, o),
      wants(inputBuffer_1.notEmpty, inputBuffer_1.first, o),
      wants(inputBuffer_0.notEmpty, inputBuffer_0.first, o) };
  -- crossbar getFlit(o): the flit some input left for output o (the last)
  function Flit xbarOut(Integer o) =
    cbSwitch_4[o].valid ? cbSwitch_4[o].v : (cbSwitch_3[o].valid ? cbSwitch_3[o].v :
    (cbSwitch_2[o].valid ? cbSwitch_2[o].v : (cbSwitch_1[o].valid ? cbSwitch_1[o].v :
    (cbSwitch_0[o].valid ? cbSwitch_0[o].v : Flit { nextDir: 0 }))));
  function MaybeFlit some(Flit f) = MaybeFlit { valid: 1, v: f };

  method Bool isInited = inited;
  method Bool rdyPut0 = inputBuffer_0.notFull;
  method Bool rdyPut1 = inputBuffer_1.notFull;
  method Bool rdyPut2 = inputBuffer_2.notFull;
  method Bool rdyPut3 = inputBuffer_3.notFull;
  method Bool rdyPut4 = inputBuffer_4.notFull;
  method Bool hasFlit0 = outputLatch_0.notEmpty;
  method Bool hasFlit1 = outputLatch_1.notEmpty;
  method Bool hasFlit2 = outputLatch_2.notEmpty;
  method Bool hasFlit3 = outputLatch_3.notEmpty;
  method Bool hasFlit4 = outputLatch_4.notEmpty;
  method Flit flit0 = outputLatch_0.first;
  method Flit flit1 = outputLatch_1.first;
  method Flit flit2 = outputLatch_2.first;
  method Flit flit3 = outputLatch_3.first;
  method Flit flit4 = outputLatch_4.first;

  -- putFlit: the route is computed on entry
  method Action putFlit0(Flit f);
    inputBuffer_0.enq(f with { nextDir = routeTo(nth_node, f.dest) });
  endmethod
  method Action putFlit1(Flit f);
    inputBuffer_1.enq(f with { nextDir = routeTo(nth_node, f.dest) });
  endmethod
  method Action putFlit2(Flit f);
    inputBuffer_2.enq(f with { nextDir = routeTo(nth_node, f.dest) });
  endmethod
  method Action putFlit3(Flit f);
    inputBuffer_3.enq(f with { nextDir = routeTo(nth_node, f.dest) });
  endmethod
  method Action putFlit4(Flit f);
    inputBuffer_4.enq(f with { nextDir = routeTo(nth_node, f.dest) });
  endmethod
  method Action getFlit0();
    outputLatch_0.deq();
  endmethod
  method Action getFlit1();
    outputLatch_1.deq();
  endmethod
  method Action getFlit2();
    outputLatch_2.deq();
  endmethod
  method Action getFlit3();
    outputLatch_3.deq();
  endmethod
  method Action getFlit4();
    outputLatch_4.deq();
  endmethod

  rule doInitialize (!inited && outPortArbiter_0.rdyInitialize && outPortArbiter_1.rdyInitialize
      && outPortArbiter_2.rdyInitialize && outPortArbiter_3.rdyInitialize
      && outPortArbiter_4.rdyInitialize);
    outPortArbiter_0.init();
    outPortArbiter_1.init();
    outPortArbiter_2.init();
    outPortArbiter_3.init();
    outPortArbiter_4.init();
    inited <= 1;
  endrule

  -- one grant per output port, collected into arbResBuf
  rule rl_Switch_Arbitration (inited && !arbResBuf_rv[5]);
    outPortArbiter_0.update(requests(0));
    outPortArbiter_1.update(requests(1));
    outPortArbiter_2.update(requests(2));
    outPortArbiter_3.update(requests(3));
    outPortArbiter_4.update(requests(4));
    arbResBuf_rv <= { 1'b1, outPortArbiter_0.grant(requests(0)) | outPortArbiter_1.grant(requests(1))
      | outPortArbiter_2.grant(requests(2)) | outPortArbiter_3.grant(requests(3))
      | outPortArbiter_4.grant(requests(4)) };
  endrule

  -- the winners leave their input buffers for the crossbar
  rule rl_Switch_Traversal (inited && arbResBuf_rv[5]
      && (!arbResBuf_rv[0] || inputBuffer_0.notEmpty) && (!arbResBuf_rv[1] || inputBuffer_1.notEmpty)
      && (!arbResBuf_rv[2] || inputBuffer_2.notEmpty) && (!arbResBuf_rv[3] || inputBuffer_3.notEmpty)
      && (!arbResBuf_rv[4] || inputBuffer_4.notEmpty));
    arbResBuf_rv <= 0;
    if (arbResBuf_rv[0]) begin
      inputBuffer_0.deq();
      if (dirToPort(inputBuffer_0.first.nextDir) == 0) cbSwitch_0[0] <= some(inputBuffer_0.first);
      if (dirToPort(inputBuffer_0.first.nextDir) == 1) cbSwitch_0[1] <= some(inputBuffer_0.first);
      if (dirToPort(inputBuffer_0.first.nextDir) == 2) cbSwitch_0[2] <= some(inputBuffer_0.first);
      if (dirToPort(inputBuffer_0.first.nextDir) == 3) cbSwitch_0[3] <= some(inputBuffer_0.first);
      if (dirToPort(inputBuffer_0.first.nextDir) == 4) cbSwitch_0[4] <= some(inputBuffer_0.first);
    end
    if (arbResBuf_rv[1]) begin
      inputBuffer_1.deq();
      if (dirToPort(inputBuffer_1.first.nextDir) == 0) cbSwitch_1[0] <= some(inputBuffer_1.first);
      if (dirToPort(inputBuffer_1.first.nextDir) == 1) cbSwitch_1[1] <= some(inputBuffer_1.first);
      if (dirToPort(inputBuffer_1.first.nextDir) == 2) cbSwitch_1[2] <= some(inputBuffer_1.first);
      if (dirToPort(inputBuffer_1.first.nextDir) == 3) cbSwitch_1[3] <= some(inputBuffer_1.first);
      if (dirToPort(inputBuffer_1.first.nextDir) == 4) cbSwitch_1[4] <= some(inputBuffer_1.first);
    end
    if (arbResBuf_rv[2]) begin
      inputBuffer_2.deq();
      if (dirToPort(inputBuffer_2.first.nextDir) == 0) cbSwitch_2[0] <= some(inputBuffer_2.first);
      if (dirToPort(inputBuffer_2.first.nextDir) == 1) cbSwitch_2[1] <= some(inputBuffer_2.first);
      if (dirToPort(inputBuffer_2.first.nextDir) == 2) cbSwitch_2[2] <= some(inputBuffer_2.first);
      if (dirToPort(inputBuffer_2.first.nextDir) == 3) cbSwitch_2[3] <= some(inputBuffer_2.first);
      if (dirToPort(inputBuffer_2.first.nextDir) == 4) cbSwitch_2[4] <= some(inputBuffer_2.first);
    end
    if (arbResBuf_rv[3]) begin
      inputBuffer_3.deq();
      if (dirToPort(inputBuffer_3.first.nextDir) == 0) cbSwitch_3[0] <= some(inputBuffer_3.first);
      if (dirToPort(inputBuffer_3.first.nextDir) == 1) cbSwitch_3[1] <= some(inputBuffer_3.first);
      if (dirToPort(inputBuffer_3.first.nextDir) == 2) cbSwitch_3[2] <= some(inputBuffer_3.first);
      if (dirToPort(inputBuffer_3.first.nextDir) == 3) cbSwitch_3[3] <= some(inputBuffer_3.first);
      if (dirToPort(inputBuffer_3.first.nextDir) == 4) cbSwitch_3[4] <= some(inputBuffer_3.first);
    end
    if (arbResBuf_rv[4]) begin
      inputBuffer_4.deq();
      if (dirToPort(inputBuffer_4.first.nextDir) == 0) cbSwitch_4[0] <= some(inputBuffer_4.first);
      if (dirToPort(inputBuffer_4.first.nextDir) == 1) cbSwitch_4[1] <= some(inputBuffer_4.first);
      if (dirToPort(inputBuffer_4.first.nextDir) == 2) cbSwitch_4[2] <= some(inputBuffer_4.first);
      if (dirToPort(inputBuffer_4.first.nextDir) == 3) cbSwitch_4[3] <= some(inputBuffer_4.first);
      if (dirToPort(inputBuffer_4.first.nextDir) == 4) cbSwitch_4[4] <= some(inputBuffer_4.first);
    end
  endrule

  -- crossbar output o into its latch, clearing the slots' valid bits (bsc does
  -- not lift the latch's guard into the flit test: the rule waits for a free
  -- latch even with no flit)
  rule rl_enqOutLatch (inited && outputLatch_0.notFull);
    cbSwitch_0[1031:1031] <= 1'b0;
    cbSwitch_1[1031:1031] <= 1'b0;
    cbSwitch_2[1031:1031] <= 1'b0;
    cbSwitch_3[1031:1031] <= 1'b0;
    cbSwitch_4[1031:1031] <= 1'b0;
    if (xbarOut(0).nextDir != 0) outputLatch_0.enq(xbarOut(0));
  endrule
  rule rl_enqOutLatch_1 (inited && outputLatch_1.notFull);
    cbSwitch_0[2063:2063] <= 1'b0;
    cbSwitch_1[2063:2063] <= 1'b0;
    cbSwitch_2[2063:2063] <= 1'b0;
    cbSwitch_3[2063:2063] <= 1'b0;
    cbSwitch_4[2063:2063] <= 1'b0;
    if (xbarOut(1).nextDir != 0) outputLatch_1.enq(xbarOut(1));
  endrule
  rule rl_enqOutLatch_2 (inited && outputLatch_2.notFull);
    cbSwitch_0[3095:3095] <= 1'b0;
    cbSwitch_1[3095:3095] <= 1'b0;
    cbSwitch_2[3095:3095] <= 1'b0;
    cbSwitch_3[3095:3095] <= 1'b0;
    cbSwitch_4[3095:3095] <= 1'b0;
    if (xbarOut(2).nextDir != 0) outputLatch_2.enq(xbarOut(2));
  endrule
  rule rl_enqOutLatch_3 (inited && outputLatch_3.notFull);
    cbSwitch_0[4127:4127] <= 1'b0;
    cbSwitch_1[4127:4127] <= 1'b0;
    cbSwitch_2[4127:4127] <= 1'b0;
    cbSwitch_3[4127:4127] <= 1'b0;
    cbSwitch_4[4127:4127] <= 1'b0;
    if (xbarOut(3).nextDir != 0) outputLatch_3.enq(xbarOut(3));
  endrule
  rule rl_enqOutLatch_4 (inited && outputLatch_4.notFull);
    cbSwitch_0[5159:5159] <= 1'b0;
    cbSwitch_1[5159:5159] <= 1'b0;
    cbSwitch_2[5159:5159] <= 1'b0;
    cbSwitch_3[5159:5159] <= 1'b0;
    cbSwitch_4[5159:5159] <= 1'b0;
    if (xbarOut(4).nextDir != 0) outputLatch_4.enq(xbarOut(4));
  endrule
endmodule

end XBlue.Examples.CcNoc
