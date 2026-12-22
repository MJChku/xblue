-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.CcNoc.Prims
-- Test tops for the library primitives, with the ports bsc gives a
-- synthesized `FIFOF#(Bit#(8))` (tests/LibWrap.bsv).
namespace XBlue.Examples.CcNoc

xblue module mkTFifo2Test;
  input Bit#(8) enq_1;
  input Bool EN_enq;
  input Bool EN_deq;
  input Bool EN_clear;
  FIFO2#(Bit#(8)) f <- mkFIFO2;
  method Bool RDY_enq = f.notFull;
  method Bool RDY_deq = f.notEmpty;
  method Bit#(8) first = f.first;
  method Bool RDY_first = f.notEmpty;
  method Bool notFull = f.notFull;
  method Bool RDY_notFull = 1;
  method Bool notEmpty = f.notEmpty;
  method Bool RDY_notEmpty = 1;
  method Bool RDY_clear = 1;
  rule enq (EN_enq);
    f.enq(enq_1);
  endrule
  rule deq (EN_deq);
    f.deq();
  endrule
  schedule interfaces ≫ enq ≫ deq ≫ f.commit;
endmodule

xblue module mkTSized6Test;
  input Bit#(8) enq_1;
  input Bool EN_enq;
  input Bool EN_deq;
  input Bool EN_clear;
  SizedFIFO#(Bit#(8)) f <- mkSizedFIFO(6, 3);
  method Bool RDY_enq = f.notFull;
  method Bool RDY_deq = f.notEmpty;
  method Bit#(8) first = f.first;
  method Bool RDY_first = f.notEmpty;
  method Bool notFull = f.notFull;
  method Bool RDY_notFull = 1;
  method Bool notEmpty = f.notEmpty;
  method Bool RDY_notEmpty = 1;
  method Bool RDY_clear = 1;
  rule enq (EN_enq);
    f.enq(enq_1);
  endrule
  rule deq (EN_deq);
    f.deq();
  endrule
  schedule interfaces ≫ enq ≫ deq ≫ f.commit;
endmodule

xblue module mkTSBypass4Test;
  input Bit#(8) enq_1;
  input Bool EN_enq;
  input Bool EN_deq;
  input Bool EN_clear;
  SizedBypassFIFOF#(Bit#(8)) f <- mkSizedBypassFIFOF(4, 2);
  method Bool RDY_enq = f.notFull;
  method Bool RDY_deq = f.notEmpty;
  method Bit#(8) first = f.first;
  method Bool RDY_first = f.notEmpty;
  method Bool notFull = f.notFull;
  method Bool RDY_notFull = 1;
  method Bool notEmpty = f.notEmpty;
  method Bool RDY_notEmpty = 1;
  method Bool RDY_clear = 1;
  rule enq (EN_enq);
    f.enq(enq_1);
  endrule
  rule deq (EN_deq);
    f.deq();
  endrule
  schedule enq ≫ interfaces ≫ deq ≫ f.commit ≫ f.ff.commit;
endmodule

xblue module mkTSBypass1Test;
  input Bit#(8) enq_1;
  input Bool EN_enq;
  input Bool EN_deq;
  input Bool EN_clear;
  BypassFIFOF1#(Bit#(8)) f <- mkBypassFIFOF1;
  method Bool RDY_enq = f.notFull;
  method Bool RDY_deq = f.notEmpty;
  method Bit#(8) first = f.first;
  method Bool RDY_first = f.notEmpty;
  method Bool notFull = f.notFull;
  method Bool RDY_notFull = 1;
  method Bool notEmpty = f.notEmpty;
  method Bool RDY_notEmpty = 1;
  method Bool RDY_clear = 1;
  rule enq (EN_enq);
    f.enq(enq_1);
  endrule
  rule deq (EN_deq);
    f.deq();
  endrule
  schedule enq ≫ interfaces ≫ deq ≫ f.commit ≫ f.ff.commit;
endmodule

end XBlue.Examples.CcNoc
