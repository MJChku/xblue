-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.CcNoc.L2
-- The L2 slice with the ports of bsc's synthesized `mkCache` (Cache512.bsv).
namespace XBlue.Examples.CcNoc
set_option maxHeartbeats 0
set_option maxRecDepth 100000

xblue module mkCacheTest;
  input Bit#(539) putFromProc_e;
  input Bool EN_putFromProc;
  input Bool EN_getToProc;
  input Bool EN_getToMem;
  input Bit#(512) putFromMem_e;
  input Bool EN_putFromMem;
  L2Cache c <- mkL2Cache;
  method Bool RDY_putFromProc = c.rdyPutFromProc;
  method Bit#(512) getToProc = c.toProc;
  method Bool RDY_getToProc = c.rdyGetToProc;
  method Bit#(539) getToMem = c.toMem;
  method Bool RDY_getToMem = c.rdyGetToMem;
  method Bool RDY_putFromMem = c.rdyPutFromMem;
  rule getToMem_m (EN_getToMem);
    c.getToMem();
  endrule
  rule putFromMem_m (EN_putFromMem);
    c.putFromMem(putFromMem_e);
  endrule
  rule putFromProc_m (EN_putFromProc);
    c.putFromProc(putFromProc_e);
  endrule
  rule getToProc_m (EN_getToProc);
    c.getToProc();
  endrule
  schedule c.snapshot ≫ getToMem_m ≫ putFromMem_m ≫ c.handleMiss ≫ c.handleSendMiss
    ≫ c.handleWaitFill ≫ c.clData.moveToOutFIFO ≫ c.handleWriteBack ≫ c.enqHitQ ≫ interfaces
    ≫ putFromProc_m ≫ getToProc_m ≫ c.clData.stageReadResponseAlways
    ≫ c.clData.commit ≫ c.clData.outData.commit ≫ c.clData.outData.ff.commit
    ≫ c.outterReqQ.commit ≫ c.outterRespQ.commit;
endmodule

end XBlue.Examples.CcNoc
