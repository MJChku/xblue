-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.CcNoc.L1
-- The L1 with the ports of tests/L1Wrap.bsv (the original Cache32 and its
-- two message FIFOs).
namespace XBlue.Examples.CcNoc
set_option maxHeartbeats 0
set_option maxRecDepth 100000

xblue module mkL1WrapTest;
  input Bit#(2) nth;
  input Bit#(68) putFromProc_e;
  input Bool EN_putFromProc;
  input Bool EN_getToProc;
  input Bit#(31) inEnqReq_m;
  input Bool EN_inEnqReq;
  input Bit#(544) inEnqResp_m;
  input Bool EN_inEnqResp;
  input Bool EN_outDeq;
  Cache32 c <- mkCache32;
  c.nth_node = nth;
  Wire#(Bool) rdyGet <- mkDWire(0);
  Wire#(Bit#(32)) getV <- mkDWire(0);
  Wire#(Bool) rdyPut <- mkDWire(0);
  method Bool RDY_putFromProc = rdyPut;
  rule sampleStart;
    rdyPut <= c.rdyPutFromProc;
  endrule
  method Bit#(32) getToProc = getV;
  method Bool RDY_getToProc = rdyGet;
  method Bool RDY_inEnqReq = c.canEnqReq;
  method Bool RDY_inEnqResp = c.canEnqResp;
  method Bit#(545) outFirst = c.outFirst;
  method Bool RDY_outFirst = c.outNotEmpty;
  method Bool RDY_outDeq = c.outNotEmpty;
  method Bool outNotEmpty = c.outNotEmpty;
  method Bool RDY_outNotEmpty = 1;
  rule putFromProc_m (EN_putFromProc);
    c.putFromProc(putFromProc_e);
  endrule
  rule inEnqReq_mm (EN_inEnqReq);
    c.enqReq({ 1'b0, dc513(), inEnqReq_m });
  endrule
  rule outDeq_m (EN_outDeq);
    c.outDeq();
  endrule
  rule sampleGet;
    rdyGet <= c.rdyGetToProc;
    getV <= c.toProc;
  endrule
  rule getToProc_m (EN_getToProc);
    c.getToProc();
  endrule
  rule inEnqResp_mm (EN_inEnqResp);
    c.enqResp({ 1'b1, inEnqResp_m });
  endrule
  schedule sampleStart ≫ c.snapshot ≫ putFromProc_m ≫ inEnqReq_mm ≫ outDeq_m ≫ c.processInMsgReq
    ≫ c.cau.clData.moveToOutFIFO ≫ c.cau.afterBramResp ≫ c.waitCAUResp ≫ c.afterCAUInMsgReq
    ≫ c.handleWaitFill ≫ sampleGet ≫ interfaces ≫ getToProc_m ≫ inEnqResp_mm ≫ c.counter ≫ c.cau.updateCount
    ≫ c.cau.clData.stageReadResponseAlways ≫ c.cau.clData.commit ≫ c.cau.clData.outData.commit
    ≫ c.cau.clData.outData.ff.commit ≫ c.cau.reqFifo.commit ≫ c.currReqQ.commit
    ≫ c.inMsgQueue.req_fifo.commit ≫ c.inMsgQueue.resp_fifo.commit
    ≫ c.outMsgQueue.req_fifo.commit ≫ c.outMsgQueue.resp_fifo.commit;
endmodule

end XBlue.Examples.CcNoc
