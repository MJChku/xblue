import FIFO::*;
import FIFOF::*;
import SpecialFIFOs::*;

(* synthesize *)
module mkTFifo2(FIFOF#(Bit#(8)));
  FIFOF#(Bit#(8)) f <- mkFIFOF;
  return f;
endmodule

(* synthesize *)
module mkTSized6(FIFOF#(Bit#(8)));
  FIFOF#(Bit#(8)) f <- mkSizedFIFOF(6);
  return f;
endmodule

(* synthesize *)
module mkTSBypass4(FIFOF#(Bit#(8)));
  FIFOF#(Bit#(8)) f <- mkSizedBypassFIFOF(4);
  return f;
endmodule

(* synthesize *)
module mkTSBypass1(FIFOF#(Bit#(8)));
  FIFOF#(Bit#(8)) f <- mkSizedBypassFIFOF(1);
  return f;
endmodule
