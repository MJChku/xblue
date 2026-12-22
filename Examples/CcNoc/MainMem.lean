-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.CcNoc.Prims
import Examples.CcNoc.L2
/-
  Main memory (MainMem.bsv, DelayLine.bsv): a BRAM server of 2^26 lines of
  512 bits whose answers pass a 20-stage delay line. The RAM is outside the
  design (`mkBRAM1ServerExt`, Prims.lean): the testbench holds it.
-/

namespace XBlue.Examples.CcNoc
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def dc545 {S : XBlue.Sig} : XBlue.RExpr S 545 := dc 545
def dc1031 {S : XBlue.Sig} : XBlue.RExpr S 1031 := dc 1031

-- DelayLine#(20): 20 pipeline FIFOs (CRegs {valid, line}); every cycle each
-- element moves on if the next stage is free (try_move is stage 19, try_move_k
-- is stage 19 - k), so a line takes 20 cycles.
xblue module mkDelayLine;
  Reg#(Bit#(513)) d_0_rv <- mkReg(0);
  Reg#(Bit#(513)) d_1_rv <- mkReg(0);
  Reg#(Bit#(513)) d_2_rv <- mkReg(0);
  Reg#(Bit#(513)) d_3_rv <- mkReg(0);
  Reg#(Bit#(513)) d_4_rv <- mkReg(0);
  Reg#(Bit#(513)) d_5_rv <- mkReg(0);
  Reg#(Bit#(513)) d_6_rv <- mkReg(0);
  Reg#(Bit#(513)) d_7_rv <- mkReg(0);
  Reg#(Bit#(513)) d_8_rv <- mkReg(0);
  Reg#(Bit#(513)) d_9_rv <- mkReg(0);
  Reg#(Bit#(513)) d_10_rv <- mkReg(0);
  Reg#(Bit#(513)) d_11_rv <- mkReg(0);
  Reg#(Bit#(513)) d_12_rv <- mkReg(0);
  Reg#(Bit#(513)) d_13_rv <- mkReg(0);
  Reg#(Bit#(513)) d_14_rv <- mkReg(0);
  Reg#(Bit#(513)) d_15_rv <- mkReg(0);
  Reg#(Bit#(513)) d_16_rv <- mkReg(0);
  Reg#(Bit#(513)) d_17_rv <- mkReg(0);
  Reg#(Bit#(513)) d_18_rv <- mkReg(0);
  Reg#(Bit#(513)) d_19_rv <- mkReg(0);
  method Bool canPut = !d_0_rv[512];
  method Bool canGet = d_19_rv[512];
  method Bit#(512) first = d_19_rv[511:0];
  method Action put(Bit#(512) x);
    d_0_rv <= { 1'b1, x };
  endmethod
  method Action get();
    d_19_rv <= { 1'b0, dc512() };
  endmethod
  rule try_move;
    if (d_18_rv[512] && !d_19_rv[512]) begin
      d_19_rv <= d_18_rv;
      d_18_rv <= { 1'b0, dc512() };
    end
  endrule
  rule try_move_1;
    if (d_17_rv[512] && !d_18_rv[512]) begin
      d_18_rv <= d_17_rv;
      d_17_rv <= { 1'b0, dc512() };
    end
  endrule
  rule try_move_2;
    if (d_16_rv[512] && !d_17_rv[512]) begin
      d_17_rv <= d_16_rv;
      d_16_rv <= { 1'b0, dc512() };
    end
  endrule
  rule try_move_3;
    if (d_15_rv[512] && !d_16_rv[512]) begin
      d_16_rv <= d_15_rv;
      d_15_rv <= { 1'b0, dc512() };
    end
  endrule
  rule try_move_4;
    if (d_14_rv[512] && !d_15_rv[512]) begin
      d_15_rv <= d_14_rv;
      d_14_rv <= { 1'b0, dc512() };
    end
  endrule
  rule try_move_5;
    if (d_13_rv[512] && !d_14_rv[512]) begin
      d_14_rv <= d_13_rv;
      d_13_rv <= { 1'b0, dc512() };
    end
  endrule
  rule try_move_6;
    if (d_12_rv[512] && !d_13_rv[512]) begin
      d_13_rv <= d_12_rv;
      d_12_rv <= { 1'b0, dc512() };
    end
  endrule
  rule try_move_7;
    if (d_11_rv[512] && !d_12_rv[512]) begin
      d_12_rv <= d_11_rv;
      d_11_rv <= { 1'b0, dc512() };
    end
  endrule
  rule try_move_8;
    if (d_10_rv[512] && !d_11_rv[512]) begin
      d_11_rv <= d_10_rv;
      d_10_rv <= { 1'b0, dc512() };
    end
  endrule
  rule try_move_9;
    if (d_9_rv[512] && !d_10_rv[512]) begin
      d_10_rv <= d_9_rv;
      d_9_rv <= { 1'b0, dc512() };
    end
  endrule
  rule try_move_10;
    if (d_8_rv[512] && !d_9_rv[512]) begin
      d_9_rv <= d_8_rv;
      d_8_rv <= { 1'b0, dc512() };
    end
  endrule
  rule try_move_11;
    if (d_7_rv[512] && !d_8_rv[512]) begin
      d_8_rv <= d_7_rv;
      d_7_rv <= { 1'b0, dc512() };
    end
  endrule
  rule try_move_12;
    if (d_6_rv[512] && !d_7_rv[512]) begin
      d_7_rv <= d_6_rv;
      d_6_rv <= { 1'b0, dc512() };
    end
  endrule
  rule try_move_13;
    if (d_5_rv[512] && !d_6_rv[512]) begin
      d_6_rv <= d_5_rv;
      d_5_rv <= { 1'b0, dc512() };
    end
  endrule
  rule try_move_14;
    if (d_4_rv[512] && !d_5_rv[512]) begin
      d_5_rv <= d_4_rv;
      d_4_rv <= { 1'b0, dc512() };
    end
  endrule
  rule try_move_15;
    if (d_3_rv[512] && !d_4_rv[512]) begin
      d_4_rv <= d_3_rv;
      d_3_rv <= { 1'b0, dc512() };
    end
  endrule
  rule try_move_16;
    if (d_2_rv[512] && !d_3_rv[512]) begin
      d_3_rv <= d_2_rv;
      d_2_rv <= { 1'b0, dc512() };
    end
  endrule
  rule try_move_17;
    if (d_1_rv[512] && !d_2_rv[512]) begin
      d_2_rv <= d_1_rv;
      d_1_rv <= { 1'b0, dc512() };
    end
  endrule
  rule try_move_18;
    if (d_0_rv[512] && !d_1_rv[512]) begin
      d_1_rv <= d_0_rv;
      d_0_rv <= { 1'b0, dc512() };
    end
  endrule
endmodule

-- mkMainMem: a BRAM server of 2^26 lines, its responses delayed by the line;
-- the RAM itself is the testbench's (mem_* outputs, mem_rdata input)
xblue module mkMainMem;
  input Bit#(512) mem_rdata;
  BRAM1ServerExt#(Bit#(512)) bram <- mkBRAM1ServerExt(26);
  bram.rdata = mem_rdata;
  DelayLine dl <- mkDelayLine;
  method Bool memEn = bram.memEn;
  method Bool memWe = bram.memWe;
  method Bit#(26) memAddr = bram.memAddr;
  method Bit#(512) memWdata = bram.memWdata;
  method Bool canPut = bram.rdyPut;
  method Bool canGet = dl.canGet;
  method Bit#(512) first = dl.first;
  method Action put(MainMemReq r);
    bram.put(r.write, r.addr, r.data);
  endmethod
  method Action get();
    dl.get();
  endmethod
  rule deq (bram.rdyGet && dl.canPut);
    bram.get();
    dl.put(bram.resp);
  endrule
endmodule

end XBlue.Examples.CcNoc
