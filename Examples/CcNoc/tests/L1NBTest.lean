-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.CcNoc.L1NB
-- The non-blocking L1 with the ports of tests/L1Wrap.bsv (the blocking L1 and
-- its two message FIFOs), for Yosys next to the blocking one (tests/ppa.py).
-- Its debug events are not outputs, so synthesis removes them.
namespace XBlue.Examples.CcNoc
set_option maxHeartbeats 0
set_option maxRecDepth 100000

xblue module mkL1NBWrap#(Integer nMSHR);
  input Bit#(2) nth;
  input Bit#(68) putFromProc_e;
  input Bool EN_putFromProc;
  input Bool EN_getToProc;
  input Bit#(31) inEnqReq_m;
  input Bool EN_inEnqReq;
  input Bit#(544) inEnqResp_m;
  input Bool EN_inEnqResp;
  input Bool EN_outDeq;
  CacheNB c <- mkCacheNB(nMSHR);
  c.nth_node = nth;
  method Bool RDY_putFromProc = c.rdyPutFromProc(putFromProc_e);
  method Bit#(32) getToProc = c.toProc;
  method Bool RDY_getToProc = c.rdyGetToProc;
  method Bool RDY_inEnqReq = c.canEnqReq;
  method Bool RDY_inEnqResp = c.canEnqResp;
  method Bit#(545) outFirst = c.outFirst;
  method Bool RDY_outFirst = c.outNotEmpty;
  method Bool RDY_outDeq = c.outNotEmpty;
  method Bool outNotEmpty = c.outNotEmpty;
  method Bool RDY_outNotEmpty = 1;
  rule inEnqReq_mm (EN_inEnqReq);
    c.enqReq({ 1'b0, dc513(), inEnqReq_m });
  endrule
  rule inEnqResp_mm (EN_inEnqResp);
    c.enqResp({ 1'b1, inEnqResp_m });
  endrule
  rule outDeq_m (EN_outDeq);
    c.outDeq();
  endrule
  rule getToProc_m (EN_getToProc);
    c.getToProc();
  endrule
  rule putFromProc_m (EN_putFromProc);
    c.putFromProc(putFromProc_e);
  endrule
  schedule interfaces ≫ c.fill ≫ c.downgrade ≫ c.storeHead ≫ c.loadPerform ≫ getToProc_m ≫ putFromProc_m
    ≫ c.writeLines
    ≫ inEnqReq_mm ≫ inEnqResp_mm ≫ outDeq_m
    ≫ c.inMsgQueue.req_fifo.commit ≫ c.inMsgQueue.resp_fifo.commit
    ≫ c.outMsgQueue.req_fifo.commit ≫ c.outMsgQueue.resp_fifo.commit;
endmodule

xblue module mkL1NBWrap1 = L1NBWrap mkL1NBWrap(1);
xblue module mkL1NBWrap2 = L1NBWrap mkL1NBWrap(2);
xblue module mkL1NBWrap4 = L1NBWrap mkL1NBWrap(4);

end XBlue.Examples.CcNoc
