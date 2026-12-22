-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.CcNoc.Core
-- The core with the ports of bsc's synthesized `mkpipelined`. Each output is
-- sampled where bsc's method sits in the cycle.
namespace XBlue.Examples.CcNoc
set_option maxHeartbeats 0
set_option maxRecDepth 100000

xblue module mkpipelinedTest;
  input Bit#(2) coreId;
  input Bool EN_getIReq;
  input Bit#(68) getIResp_a;
  input Bool EN_getIResp;
  input Bool EN_getDReq;
  input Bit#(68) getDResp_a;
  input Bool EN_getDResp;
  input Bool EN_getMMIOReq;
  input Bit#(68) getMMIOResp_a;
  input Bool EN_getMMIOResp;
  Pipelined c <- mkPipelined;
  c.coreId = coreId;
  Wire#(Bool) rdyIResp <- mkDWire(0);
  Wire#(Bool) rdyDResp <- mkDWire(0);
  Wire#(Bool) rdyMMIOResp <- mkDWire(0);
  Wire#(Bool) rdyDReq <- mkDWire(0);
  Wire#(Bit#(68)) dReq <- mkDWire(0);
  Wire#(Bool) rdyMMIOReq <- mkDWire(0);
  Wire#(Bit#(68)) mmioReq <- mkDWire(0);
  Wire#(Bool) rdyIReq <- mkDWire(0);
  Wire#(Bit#(68)) iReq <- mkDWire(0);
  method Bit#(68) getIReq = iReq;
  method Bool RDY_getIReq = rdyIReq;
  method Bool RDY_getIResp = rdyIResp;
  method Bit#(68) getDReq = dReq;
  method Bool RDY_getDReq = rdyDReq;
  method Bool RDY_getDResp = rdyDResp;
  method Bit#(68) getMMIOReq = mmioReq;
  method Bool RDY_getMMIOReq = rdyMMIOReq;
  method Bool RDY_getMMIOResp = rdyMMIOResp;
  rule sampleStart;
    rdyIResp <= c.rdyIResp;
    rdyDResp <= c.rdyDResp;
    rdyMMIOResp <= c.rdyMMIOResp;
  endrule
  rule sampleExec;
    rdyDReq <= c.rdyDReq;
    dReq <= c.dReq;
    rdyMMIOReq <= c.rdyMMIOReq;
    mmioReq <= c.mmioReq;
  endrule
  rule sampleFetch;
    rdyIReq <= c.rdyIReq;
    iReq <= c.iReq;
  endrule
  rule getIResp_m (EN_getIResp);
    c.getIResp(getIResp_a);
  endrule
  rule getDResp_m (EN_getDResp);
    c.getDResp(getDResp_a);
  endrule
  rule getMMIOResp_m (EN_getMMIOResp);
    c.getMMIOResp(getMMIOResp_a);
  endrule
  rule getDReq_m (EN_getDReq);
    c.getDReq();
  endrule
  rule getMMIOReq_m (EN_getMMIOReq);
    c.getMMIOReq();
  endrule
  rule getIReq_m (EN_getIReq);
    c.getIReq();
  endrule
  schedule sampleStart ≫ getIResp_m ≫ getDResp_m ≫ getMMIOResp_m ≫ c.writeback ≫ c.execute
    ≫ sampleExec ≫ getDReq_m ≫ getMMIOReq_m ≫ c.count_up ≫ c.fetch ≫ sampleFetch ≫ getIReq_m
    ≫ c.decode ≫ c.administrative_konata_commit ≫ c.administrative_konata_flush ≫ c.do_tic_logging
    ≫ c.f2d.commit ≫ c.d2e.commit ≫ c.e2w.commit ≫ c.retired.commit ≫ c.squashed.commit ≫ interfaces;
endmodule

end XBlue.Examples.CcNoc
