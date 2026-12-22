-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.CcNoc.Router
-- Test tops with the ports of bsc's synthesized mkOutPortArbiter and mkRouter.
namespace XBlue.Examples.CcNoc
set_option maxHeartbeats 0
set_option maxRecDepth 100000

xblue module mkOutPortArbiterTest;
  input Bool EN_initialize;
  input Bit#(5) getArbit_reqBit;
  input Bool EN_getArbit;
  MatrixArbiter matrixArbiter <- mkMatrixArbiter;
  method Bool RDY_initialize = matrixArbiter.rdyInitialize;
  method Bit#(5) getArbit = matrixArbiter.grant(getArbit_reqBit);
  method Bool RDY_getArbit = 1;
  rule getArbit_m (EN_getArbit);
    matrixArbiter.update(getArbit_reqBit);
  endrule
  rule initialize_m (EN_initialize);
    matrixArbiter.init();
  endrule
  schedule interfaces ≫ getArbit_m ≫ initialize_m;
endmodule

xblue module mkRouterTest;
  input Bit#(2) nth_node;
  input Bool EN_dataLinks_0_getFlit;
  input Bit#(1031) dataLinks_0_putFlit_flit;
  input Bool EN_dataLinks_0_putFlit;
  input Bool EN_dataLinks_1_getFlit;
  input Bit#(1031) dataLinks_1_putFlit_flit;
  input Bool EN_dataLinks_1_putFlit;
  input Bool EN_dataLinks_2_getFlit;
  input Bit#(1031) dataLinks_2_putFlit_flit;
  input Bool EN_dataLinks_2_putFlit;
  input Bool EN_dataLinks_3_getFlit;
  input Bit#(1031) dataLinks_3_putFlit_flit;
  input Bool EN_dataLinks_3_putFlit;
  input Bool EN_dataLinks_4_getFlit;
  input Bit#(1031) dataLinks_4_putFlit_flit;
  input Bool EN_dataLinks_4_putFlit;
  Router r <- mkRouter;
  r.nth_node = nth_node;
  Wire#(Bool) initedAtStart <- mkDWire(0);
  method Bool isInited = initedAtStart;
  -- isInited comes first in bsc's order: sample it before doInitialize
  rule sampleInited;
    initedAtStart <= r.isInited;
  endrule
  method Bool RDY_isInited = 1;
  method Bool dataLinks_0_hasFlit = r.hasFlit0;
  method Bool RDY_dataLinks_0_hasFlit = 1;
  method Bit#(1031) dataLinks_0_getFlit = r.flit0;
  method Bool RDY_dataLinks_0_getFlit = r.hasFlit0;
  method Bool RDY_dataLinks_0_putFlit = r.rdyPut0;
  method Bool dataLinks_1_hasFlit = r.hasFlit1;
  method Bool RDY_dataLinks_1_hasFlit = 1;
  method Bit#(1031) dataLinks_1_getFlit = r.flit1;
  method Bool RDY_dataLinks_1_getFlit = r.hasFlit1;
  method Bool RDY_dataLinks_1_putFlit = r.rdyPut1;
  method Bool dataLinks_2_hasFlit = r.hasFlit2;
  method Bool RDY_dataLinks_2_hasFlit = 1;
  method Bit#(1031) dataLinks_2_getFlit = r.flit2;
  method Bool RDY_dataLinks_2_getFlit = r.hasFlit2;
  method Bool RDY_dataLinks_2_putFlit = r.rdyPut2;
  method Bool dataLinks_3_hasFlit = r.hasFlit3;
  method Bool RDY_dataLinks_3_hasFlit = 1;
  method Bit#(1031) dataLinks_3_getFlit = r.flit3;
  method Bool RDY_dataLinks_3_getFlit = r.hasFlit3;
  method Bool RDY_dataLinks_3_putFlit = r.rdyPut3;
  method Bool dataLinks_4_hasFlit = r.hasFlit4;
  method Bool RDY_dataLinks_4_hasFlit = 1;
  method Bit#(1031) dataLinks_4_getFlit = r.flit4;
  method Bool RDY_dataLinks_4_getFlit = r.hasFlit4;
  method Bool RDY_dataLinks_4_putFlit = r.rdyPut4;
  rule put0 (EN_dataLinks_0_putFlit);
    r.putFlit0(dataLinks_0_putFlit_flit);
  endrule
  rule get0 (EN_dataLinks_0_getFlit);
    r.getFlit0();
  endrule
  rule put1 (EN_dataLinks_1_putFlit);
    r.putFlit1(dataLinks_1_putFlit_flit);
  endrule
  rule get1 (EN_dataLinks_1_getFlit);
    r.getFlit1();
  endrule
  rule put2 (EN_dataLinks_2_putFlit);
    r.putFlit2(dataLinks_2_putFlit_flit);
  endrule
  rule get2 (EN_dataLinks_2_getFlit);
    r.getFlit2();
  endrule
  rule put3 (EN_dataLinks_3_putFlit);
    r.putFlit3(dataLinks_3_putFlit_flit);
  endrule
  rule get3 (EN_dataLinks_3_getFlit);
    r.getFlit3();
  endrule
  rule put4 (EN_dataLinks_4_putFlit);
    r.putFlit4(dataLinks_4_putFlit_flit);
  endrule
  rule get4 (EN_dataLinks_4_getFlit);
    r.getFlit4();
  endrule
  schedule sampleInited ≫ put0 ≫ put1 ≫ put2 ≫ put3 ≫ put4 ≫ r.rl_Switch_Arbitration ≫ r.rl_Switch_Traversal ≫ r.rl_enqOutLatch ≫ r.rl_enqOutLatch_1 ≫ r.rl_enqOutLatch_2 ≫ r.rl_enqOutLatch_3 ≫ r.rl_enqOutLatch_4 ≫ r.doInitialize ≫ interfaces ≫ get0 ≫ get1 ≫ get2 ≫ get3 ≫ get4 ≫ r.inputBuffer_0.commit ≫ r.inputBuffer_0.ff.commit ≫ r.inputBuffer_1.commit ≫ r.inputBuffer_1.ff.commit ≫ r.inputBuffer_2.commit ≫ r.inputBuffer_2.ff.commit ≫ r.inputBuffer_3.commit ≫ r.inputBuffer_3.ff.commit ≫ r.inputBuffer_4.commit ≫ r.inputBuffer_4.ff.commit ≫ r.outputLatch_0.commit ≫ r.outputLatch_0.ff.commit ≫ r.outputLatch_1.commit ≫ r.outputLatch_1.ff.commit ≫ r.outputLatch_2.commit ≫ r.outputLatch_2.ff.commit ≫ r.outputLatch_3.commit ≫ r.outputLatch_3.ff.commit ≫ r.outputLatch_4.commit ≫ r.outputLatch_4.ff.commit;
endmodule

end XBlue.Examples.CcNoc
