-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.BSV
open XBlue

/-
  BOOM's physical register files (`regfile.scala`, `RegisterFileSynthesizable`).

  `mkRegStore#(nRegs, ab, w, nR, nW)`: the storage, `nRegs` words of `w` bits
  addressed by `ab` bits, with `nR` combinational read ports and `nW` write
  ports landing at the clock edge. When two ports write one word, the lower
  port wins. A read of an address past the last word gives 0. Each word is a
  register.

  `mkRegfile_48x65`, `mkRegfile_52x64`: firtool's memory macros (`R<i>_*`,
  `W<i>_*`; W1 is written after W0, so it wins; a disabled read gives 0).

  `mkRegisterFile#(nRegs, ab, w, nR, nW, bypass)`: Chisel's
  `RegisterFileSynthesizable`. Read addresses are registered, so data comes a
  cycle after its address. With `bypass`, a write in the cycle the data is
  read is forwarded (the OR of the writes that hit). Specialized as the FP
  file (48 × 65 bits, 3 reads) and the integer file (52 × 64, 4 reads, bypassed).
-/

xblue typedef struct { Bit#(w) bits_data; Bit#(a) bits_addr; Bool valid; } RFWrite#(numeric type a, numeric type w);
xblue typedef struct { Bit#(a) addr; } RFReadAddr#(numeric type a);
xblue typedef struct { Bit#(w) data; } RFReadData#(numeric type w);
xblue typedef struct { Vector#(n, RFReadData#(w)) read_ports; } RFReadPorts#(numeric type n, numeric type w);
xblue typedef RFWrite#(6, 65) RFWrite6x65;
xblue typedef RFWrite#(6, 64) RFWrite6x64;

namespace Examples.Boom.Issue
set_option maxHeartbeats 0
set_option maxRecDepth 100000

xblue module mkRegStore#(Integer nRegs, numeric type ab, numeric type w, Integer nR, Integer nW);
  input Vector#(nR, Bit#(ab)) raddr;
  input Vector#(nW, RFWrite#(ab, w)) wr;

  Reg#(Vector#(nRegs, Bit#(w))) words <- mkRegU;

  -- A read picks a word of each group of eight by the address's low bits
  -- (a mux tree), then the group named by the high bits (one-hot, OR-ed in a
  -- balanced tree). Words past the last read 0.
  function Bit#(w) word(Integer k) = k < nRegs ? words[k] : 0;
  function Bit#(w) inGroup(Bit#(ab) a, Integer b, Integer k) = b == 0
    ? word(k)
    : (a[b - 1] ? inGroup(a, b - 1, k + 2 ** (b - 1)) : inGroup(a, b - 1, k));
  function Bit#(w) group(Bit#(ab) a, Bool en, Integer g) =
    g * 8 < nRegs ? (en && a[ab - 1 : 3] == g ? inGroup(a, 3, g * 8) : 0) : 0;
  function Bit#(w) groups(Bit#(ab) a, Bool en, Integer b, Integer g) = b == 0
    ? group(a, en, g)
    : groups(a, en, b - 1, g) | groups(a, en, b - 1, g + 2 ** (b - 1));
  -- read port i; 0 when not enabled
  method Bit#(w) rdata(Integer i, Bool en) = groups(raddr[i], en, ab - 3, 0);

  function Bool wValid(RFWrite#(ab, w) x) = x.valid;
  function Bit#(ab) wAddr(RFWrite#(ab, w) x) = x.bits_addr;
  function Bit#(w) wData(RFWrite#(ab, w) x) = x.bits_data;
  function Bool hit(Integer p, Integer k) = wValid(wr[p]) && wAddr(wr[p]) == k;
  function Bool anyHit(Integer p, Integer k) = p < nW ? hit(p, k) || anyHit(p + 1, k) : False;
  -- the data of the lowest port from p that writes word k
  function Bit#(w) wdata(Integer p, Integer k) =
    p < nW - 1 ? (hit(p, k) ? wData(wr[p]) : wdata(p + 1, k)) : wData(wr[p]);

  rule write;
    for (Integer k = 0; k < nRegs; k = k + 1)
      if (anyHit(0, k)) words[k] <= wdata(0, k);
  endrule
  schedule write;
endmodule

xblue module mkRegfile_48x65;
  input Bit#(6) R0_addr;  input Bool R0_en;  input Bool R0_clk;
  input Bit#(6) R1_addr;  input Bool R1_en;  input Bool R1_clk;
  input Bit#(6) R2_addr;  input Bool R2_en;  input Bool R2_clk;
  input Bit#(6) W0_addr;  input Bool W0_en;  input Clock W0_clk;  input Bit#(65) W0_data;
  input Bit#(6) W1_addr;  input Bool W1_en;  input Bool W1_clk;  input Bit#(65) W1_data;
  RegStore st <- mkRegStore(48, 6, 65, 3, 2);
  st.raddr = vec(R0_addr, R1_addr, R2_addr);
  st.wr = vec(RFWrite6x65 { valid: W1_en, bits_addr: W1_addr, bits_data: W1_data },
              RFWrite6x65 { valid: W0_en, bits_addr: W0_addr, bits_data: W0_data });
  method Bit#(65) R0_data = st.rdata(0, R0_en);
  method Bit#(65) R1_data = st.rdata(1, R1_en);
  method Bit#(65) R2_data = st.rdata(2, R2_en);
  schedule st.schedule;
endmodule

xblue module mkRegfile_52x64;
  input Bit#(6) R0_addr;  input Bool R0_en;  input Bool R0_clk;
  input Bit#(6) R1_addr;  input Bool R1_en;  input Bool R1_clk;
  input Bit#(6) R2_addr;  input Bool R2_en;  input Bool R2_clk;
  input Bit#(6) R3_addr;  input Bool R3_en;  input Bool R3_clk;
  input Bit#(6) W0_addr;  input Bool W0_en;  input Clock W0_clk;  input Bit#(64) W0_data;
  input Bit#(6) W1_addr;  input Bool W1_en;  input Bool W1_clk;  input Bit#(64) W1_data;
  RegStore st <- mkRegStore(52, 6, 64, 4, 2);
  st.raddr = vec(R0_addr, R1_addr, R2_addr, R3_addr);
  st.wr = vec(RFWrite6x64 { valid: W1_en, bits_addr: W1_addr, bits_data: W1_data },
              RFWrite6x64 { valid: W0_en, bits_addr: W0_addr, bits_data: W0_data });
  method Bit#(64) R0_data = st.rdata(0, R0_en);
  method Bit#(64) R1_data = st.rdata(1, R1_en);
  method Bit#(64) R2_data = st.rdata(2, R2_en);
  method Bit#(64) R3_data = st.rdata(3, R3_en);
  schedule st.schedule;
endmodule

xblue module mkRegisterFile#(Integer nRegs, numeric type ab, numeric type w, Integer nR, Integer nW,
                             Integer bypass);
  input Bool reset;
  input Vector#(nR, RFReadAddr#(ab)) io_read_ports;
  input Vector#(nW, RFWrite#(ab, w)) io_write_ports;

  Reg#(Vector#(nR, Bit#(ab))) read_addrs <- mkRegU;

  RegStore st <- mkRegStore(nRegs, ab, w, nR, nW);
  st.raddr = read_addrs;
  st.wr = io_write_ports;

  -- this cycle's write on port p reaches read port i
  function Bool wValid(RFWrite#(ab, w) x) = x.valid;
  function Bit#(ab) wAddr(RFWrite#(ab, w) x) = x.bits_addr;
  function Bit#(w) wData(RFWrite#(ab, w) x) = x.bits_data;
  function Bool bypassAt(Integer p, Integer i) =
    wValid(io_write_ports[p]) && wAddr(io_write_ports[p]) == read_addrs[i];
  function Bool anyBypass(Integer p, Integer i) =
    p < nW ? bypassAt(p, i) || anyBypass(p + 1, i) : False;
  function Bit#(w) bypassData(Integer p, Integer i) =
    p < nW ? (bypassAt(p, i) ? wData(io_write_ports[p]) : 0) | bypassData(p + 1, i) : 0;
  function Bit#(w) readData(Integer i) =
    bypass != 0 ? (anyBypass(0, i) ? bypassData(0, i) : st.rdata(i, True)) : st.rdata(i, True);
  function Bit#(TMul#(nR, w)) datas(Integer i) =
    i < nR ? (zeroExtend(readData(i)) << (i * w)) | datas(i + 1) : 0;

  method RFReadPorts#(nR, w) io = datas(0);

  rule latch;
    read_addrs <= io_read_ports;
  endrule
  schedule latch ≫ st.schedule;
endmodule

xblue module mkRegisterFileSynthesizable = RegisterFile mkRegisterFile(48, 6, 65, 3, 2, 0);
xblue module mkRegisterFileSynthesizable_1 = RegisterFile mkRegisterFile(52, 6, 64, 4, 2, 1);

end Examples.Boom.Issue
