// A synthesizable shell around the original L1 (Cache32.bsv) and its two
// message FIFOs, so that its ports can be compared with the XBlue port.
import Cache32::*;
import CacheTypes::*;
import MemTypes::*;
import MessageFifo::*;

interface L1Wrap;
  method Action putFromProc(CacheReq e);
  method ActionValue#(Word) getToProc();
  method Action inEnqReq(CacheMemReq m);
  method Action inEnqResp(CacheMemResp m);
  method CacheMemMessage outFirst;
  method Action outDeq;
  method Bool outNotEmpty;
endinterface

(* synthesize *)
module mkL1Wrap#(Bit#(2) nth)(L1Wrap);
  MessageFifo#(6) inQ <- mkMessageFifo;
  MessageFifo#(6) outQ <- mkMessageFifo;
  Cache32 c <- mkCache32(nth, inQ, outQ);
  method putFromProc = c.putFromProc;
  method getToProc = c.getToProc;
  method Action inEnqReq(CacheMemReq m);
    inQ.enq_req(m);
  endmethod
  method Action inEnqResp(CacheMemResp m);
    inQ.enq_resp(m);
  endmethod
  method outFirst = outQ.first;
  method outDeq = outQ.deq;
  method outNotEmpty = outQ.notEmpty;
endmodule
