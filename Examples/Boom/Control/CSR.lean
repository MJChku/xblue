-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.Control.Common
open XBlue

/-
  rocket-chip's `CSRFile` as BOOM configures it: RV64 with M, S and U modes,
  Sv39, F and D, debug mode, 8 PMP entries, two hardware performance
  counters, one custom CSR; no hypervisor, no breakpoints.

  The core reaches it through `io_rw` (a CSR instruction at commit: `cmd`
  5 write, 6 set, 7 clear, 4 a system instruction whose address is
  ECALL/EBREAK/xRET/WFI/CEASE), the trap inputs (`io_exception`,
  `io_cause`, `io_pc`, `io_tval`, `io_retire`), and `io_decode_0`, which
  decode asks whether an instruction's CSR access or privileged
  instruction is legal.

  The CSR address decode (`decoded_addr`) is rocket-chip's `DecodeLogic`
  with every unlisted address a don't-care, so firtool's minimizer drops
  some address bits: `csrAt(address, free)` matches an address with the
  `free` bits ignored, as the hardware does, and a write to an unlisted
  address lands where the minimized decode sends it.

  Clocks: `reg_wfi` and the cycle counter run on `io_ungated_clock` in the
  SV, which BOOM drives with the core clock. The rule layer has one clock,
  so they run on it here; `cosim_ungated.py` co-simulates with the two tied.
-/
namespace Examples.Boom.Control
set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- rocket-chip's MStatus; the low 64 bits are what mstatus reads
xblue typedef struct {
  Bool debug; Bool cease; Bool wfi; Bit#(32) isa; Bit#(2) dprv; Bool dv; Bit#(2) prv; Bool v;
  Bool sd; Bit#(23) zero2; Bool mpv; Bool gva; Bool mbe; Bool sbe; Bit#(2) sxl; Bit#(2) uxl;
  Bool sd_rv32; Bit#(8) zero1; Bool tsr; Bool tw; Bool tvm; Bool mxr; Bool sum; Bool mprv;
  Bit#(2) xs; Bit#(2) fs; Bit#(2) mpp; Bit#(2) vs; Bool spp; Bool mpie; Bool ube; Bool spie;
  Bool upie; Bool mie; Bool hie; Bool sie; Bool uie;
} MStatus;

-- rocket-chip's WideCounter: a 6-bit counter that carries into a wider one
-- that only counts on the carry
xblue module mkWideCounter#(Integer width, Integer resets);
  input Bool reset;
  input Bool inc;
  input Bool inhibit;
  input Bool write;
  input Bit#(width) wdata;
  Reg#(Bit#(6)) small <- mkReg(0);
  Reg#(Bit#(TSub#(width, 6))) large <- mkReg(0);
  Bit#(7) nextSmall = zeroExtend(small) + zeroExtend(inc);
  method Bit#(width) value = {large, small};
  rule count;
    small <= write ? wdata[5:0] : inhibit ? small : nextSmall[5:0];
    large <= write ? wdata[width - 1 : 6] : nextSmall[6] && !inhibit ? large + 1 : large;
  endrule
  rule clear (resets == 1 ? reset : False);
    small <= 0;
    large <= 0;
  endrule
  schedule count ≫ clear;
endmodule

-- privileged instructions, by their encodings (decode's question)
def retInsnA : Nat × Nat := bitPat "00?1000000?????????????????????1"   -- SRET MRET
def retInsnB : Nat × Nat := bitPat "01??????????????????????????????"   -- DRET
def wfiInsn  : Nat × Nat := bitPat "0001000001??????????????????????"   -- WFI
def sfenceVMA : Nat × Nat := bitPat "0001001???????????????0001110011"  -- SFENCE.VMA
-- the same, by io_rw_addr at commit
def retAddrSM : Nat × Nat := bitPat "00?1000000??"   -- SRET MRET
def retAddrD  : Nat × Nat := bitPat "01??????????"   -- DRET

xblue module mkCSRFile;
  input Clock clock;
  input Bool reset;
  input Bool io_ungated_clock;   -- the same clock in BOOM (see above)
  input Bool io_interrupts_debug;
  input Bool io_interrupts_mtip;
  input Bool io_interrupts_msip;
  input Bool io_interrupts_meip;
  input Bool io_interrupts_seip;
  input Bool io_hartid;
  input Bit#(12) io_rw_addr;
  input Bit#(3)  io_rw_cmd;
  input Bit#(64) io_rw_wdata;
  input Bit#(32) io_decode_0_inst;
  input Bool     io_exception;
  input Bool     io_retire;
  input Bit#(64) io_cause;
  input Bit#(40) io_pc;
  input Bit#(40) io_tval;
  input Bool     io_fcsr_flags_valid;
  input Bit#(5)  io_fcsr_flags_bits;
  input Bool     io_set_fs_dirty;
  input Bool     io_counters_0_inc;
  input Bool     io_counters_1_inc;

  -- mstatus
  Reg#(Bit#(2)) reg_mstatus_prv  <- mkReg(3);
  Reg#(Bool)    reg_mstatus_v    <- mkReg(0);
  Reg#(Bool)    reg_mstatus_mpv  <- mkReg(0);
  Reg#(Bool)    reg_mstatus_gva  <- mkReg(0);
  Reg#(Bool)    reg_mstatus_tsr  <- mkReg(0);
  Reg#(Bool)    reg_mstatus_tw   <- mkReg(0);
  Reg#(Bool)    reg_mstatus_tvm  <- mkReg(0);
  Reg#(Bool)    reg_mstatus_mxr  <- mkReg(0);
  Reg#(Bool)    reg_mstatus_sum  <- mkReg(0);
  Reg#(Bool)    reg_mstatus_mprv <- mkReg(0);
  Reg#(Bit#(2)) reg_mstatus_fs   <- mkReg(0);
  Reg#(Bit#(2)) reg_mstatus_mpp  <- mkReg(3);
  Reg#(Bool)    reg_mstatus_spp  <- mkReg(0);
  Reg#(Bool)    reg_mstatus_mpie <- mkReg(0);
  Reg#(Bool)    reg_mstatus_spie <- mkReg(0);
  Reg#(Bool)    reg_mstatus_mie  <- mkReg(0);
  Reg#(Bool)    reg_mstatus_sie  <- mkReg(0);
  Reg#(Bool)    reg_vsstatus_spp <- mkRegU;
  -- debug
  Reg#(Bool)     reg_dcsr_ebreakm <- mkReg(0);
  Reg#(Bool)     reg_dcsr_ebreaks <- mkReg(0);
  Reg#(Bool)     reg_dcsr_ebreaku <- mkReg(0);
  Reg#(Bit#(3))  reg_dcsr_cause   <- mkReg(0);
  Reg#(Bool)     reg_dcsr_v       <- mkReg(0);
  Reg#(Bool)     reg_dcsr_step    <- mkReg(0);
  Reg#(Bit#(2))  reg_dcsr_prv     <- mkReg(3);
  Reg#(Bool)     reg_debug        <- mkReg(0);
  Reg#(Bit#(40)) reg_dpc          <- mkRegU;
  Reg#(Bit#(64)) reg_dscratch0    <- mkRegU;
  Reg#(Bool)     reg_singleStepped <- mkRegU;
  -- PMP: one vector per field of the 8 entries
  Reg#(Vector#(8, Bool))     pmp_l <- mkReg(0);
  Reg#(Vector#(8, Bit#(2)))  pmp_a <- mkReg(0);
  Reg#(Vector#(8, Bool))     pmp_x <- mkRegU;
  Reg#(Vector#(8, Bool))     pmp_w <- mkRegU;
  Reg#(Vector#(8, Bool))     pmp_r <- mkRegU;
  Reg#(Vector#(8, Bit#(30))) pmp_addr <- mkRegU;
  -- traps and interrupts
  Reg#(Bit#(64)) reg_mie      <- mkRegU;
  Reg#(Bit#(64)) reg_mideleg  <- mkRegU;
  Reg#(Bit#(64)) reg_medeleg  <- mkRegU;
  Reg#(Bool)     reg_mip_seip <- mkRegU;
  Reg#(Bool)     reg_mip_stip <- mkRegU;
  Reg#(Bool)     reg_mip_ssip <- mkRegU;
  Reg#(Bit#(40)) reg_mepc     <- mkRegU;
  Reg#(Bit#(64)) reg_mcause   <- mkReg(0);
  Reg#(Bit#(40)) reg_mtval    <- mkRegU;
  Reg#(Bit#(64)) reg_mscratch <- mkRegU;
  Reg#(Bit#(32)) reg_mtvec    <- mkReg(0);
  Reg#(Bool)     reg_menvcfg_fiom <- mkReg(0);
  Reg#(Bool)     reg_senvcfg_fiom <- mkReg(0);
  Reg#(Bit#(32)) reg_mcounteren <- mkRegU;
  Reg#(Bit#(32)) reg_scounteren <- mkRegU;
  Reg#(Bit#(40)) reg_vsepc    <- mkRegU;
  Reg#(Bit#(40)) reg_sepc     <- mkRegU;
  Reg#(Bit#(64)) reg_scause   <- mkRegU;
  Reg#(Bit#(40)) reg_stval    <- mkRegU;
  Reg#(Bit#(64)) reg_sscratch <- mkRegU;
  Reg#(Bit#(39)) reg_stvec    <- mkRegU;
  Reg#(Bit#(4))  reg_satp_mode <- mkReg(0);
  Reg#(Bit#(44)) reg_satp_ppn <- mkRegU;
  Reg#(Bool)     reg_wfi      <- mkReg(0);
  Reg#(Bool)     io_status_cease_r <- mkReg(0);
  -- floating point
  Reg#(Bit#(5)) reg_fflags <- mkRegU;
  Reg#(Bit#(3)) reg_frm    <- mkRegU;
  -- counters
  Reg#(Bit#(5))  reg_mcountinhibit <- mkReg(0);
  Reg#(Bit#(64)) reg_hpmevent_0 <- mkReg(0);
  Reg#(Bit#(64)) reg_hpmevent_1 <- mkReg(0);
  Reg#(Bit#(64)) reg_custom_0   <- mkReg(0);
  WideCounter instret <- mkWideCounter(64, 1);
  WideCounter cycle   <- mkWideCounter(64, 1);
  WideCounter hpm3    <- mkWideCounter(40, 0);
  WideCounter hpm4    <- mkWideCounter(40, 0);

  -- the CSR addressed by io_rw, with the address bits the decode ignores
  function Bool csrAt(Bit#(12) a, Bit#(12) free) = (io_rw_addr | free) == (a | free);
  Bool a_fflags    = csrAt(12'h001, 12'h001);
  Bool a_frm       = csrAt(12'h002, 0);
  Bool a_fcsr      = csrAt(12'h003, 0);
  Bool a_sstatus   = csrAt(12'h100, 12'h003);
  Bool a_sie       = csrAt(12'h104, 0);
  Bool a_stvec     = csrAt(12'h105, 0);
  Bool a_scounteren = csrAt(12'h106, 12'h001);
  Bool a_senvcfg   = csrAt(12'h10a, 12'h007);
  Bool a_sscratch  = csrAt(12'h140, 0);
  Bool a_sepc      = csrAt(12'h141, 0);
  Bool a_scause    = csrAt(12'h142, 0);
  Bool a_stval     = csrAt(12'h143, 0);
  Bool a_sip       = csrAt(12'h144, 12'h003);
  Bool a_satp      = csrAt(12'h180, 12'h07f);
  Bool a_mstatus   = csrAt(12'h300, 0);
  Bool a_misa      = csrAt(12'h301, 0);
  Bool a_medeleg   = csrAt(12'h302, 0);
  Bool a_mideleg   = csrAt(12'h303, 0);
  Bool a_mie       = csrAt(12'h304, 0);
  Bool a_mtvec     = csrAt(12'h305, 0);
  Bool a_mcounteren = csrAt(12'h306, 12'h001);
  Bool a_menvcfg   = csrAt(12'h30a, 12'h007);
  Bool a_mcountinhibit = csrAt(12'h320, 12'h001);
  Bool a_mhpmevent3 = csrAt(12'h323, 12'h001);
  Bool a_mhpmevent4 = csrAt(12'h324, 0);
  Bool a_mscratch  = csrAt(12'h340, 0);
  Bool a_mepc      = csrAt(12'h341, 0);
  Bool a_mcause    = csrAt(12'h342, 0);
  Bool a_mtval     = csrAt(12'h343, 0);
  Bool a_mip       = csrAt(12'h344, 12'h003);
  Bool a_pmpcfg0   = csrAt(12'h3a0, 12'h001);
  function Bool a_pmpaddr(Integer i) = csrAt(12'h3b0 + i, 0);
  Bool a_dcsr      = csrAt(12'h7b0, 0);
  Bool a_dpc       = csrAt(12'h7b1, 0);
  Bool a_dscratch0 = csrAt(12'h7b2, 12'h001);
  Bool a_custom    = csrAt(12'h7c1, 12'h03f);
  Bool a_mcycle    = csrAt(12'hb00, 12'h001);
  Bool a_minstret  = csrAt(12'hb02, 0);
  Bool a_mhpmcounter3 = csrAt(12'hb03, 0);
  Bool a_mhpmcounter4 = csrAt(12'hb04, 0);
  Bool a_cycle     = csrAt(12'hc00, 12'h001);
  Bool a_instret   = csrAt(12'hc02, 0);
  Bool a_hpmcounter3 = csrAt(12'hc03, 0);
  Bool a_hpmcounter4 = csrAt(12'hc04, 0);
  Bool a_marchid   = csrAt(12'hf12, 0);
  Bool a_mhartid   = csrAt(12'hf14, 0);

  -- interrupts: S-level ones (SSIP, STIP, SEIP) can be delegated
  Bit#(16) read_mideleg = zeroExtend(reg_mideleg[15:0] & 16'h0222);
  Bit#(64) read_medeleg = zeroExtend(reg_medeleg[15:0] & 16'hb15d);
  Bit#(16) read_mip = {4'h0, io_interrupts_meip, 1'h0, reg_mip_seip || io_interrupts_seip, 1'h0,
                       io_interrupts_mtip, 1'h0, reg_mip_stip, 1'h0, io_interrupts_msip, 1'h0,
                       reg_mip_ssip, 1'h0};
  Bit#(16) pending = reg_mie[15:0] & read_mip;
  Bit#(16) m_interrupts = !reg_mstatus_prv[1] || reg_mstatus_mie ? pending & ~read_mideleg : 0;
  Bit#(16) s_interrupts = reg_mstatus_v || reg_mstatus_prv == 0 || (reg_mstatus_prv == 1 && reg_mstatus_sie)
    ? pending & read_mideleg : 0;

  -- a trap vector: vectored mode (bit 0) keeps 256-byte alignment
  Bit#(32) read_mtvec = reg_mtvec & {24'hffffff, ~(reg_mtvec[0] ? 8'hfe : 8'h2)};
  Bit#(39) read_stvec = reg_stvec & {31'h7fffffff, ~(reg_stvec[0] ? 8'hfe : 8'h2)};
  -- with C, an exception PC is 2-byte aligned
  function Bit#(40) readEPC(Bit#(40) x) = x & ~40'h1;

  MStatus status = MStatus {
    debug: reg_debug, prv: reg_mstatus_prv, v: reg_mstatus_v, sd: reg_mstatus_fs == 3,
    mpv: reg_mstatus_mpv, gva: reg_mstatus_gva, sxl: 2, uxl: 2,
    tsr: reg_mstatus_tsr, tw: reg_mstatus_tw, tvm: reg_mstatus_tvm, mxr: reg_mstatus_mxr,
    sum: reg_mstatus_sum, mprv: reg_mstatus_mprv, fs: reg_mstatus_fs, mpp: reg_mstatus_mpp,
    spp: reg_mstatus_spp, mpie: reg_mstatus_mpie, spie: reg_mstatus_spie, mie: reg_mstatus_mie,
    sie: reg_mstatus_sie };
  Bit#(64) read_mstatus = status[63:0];
  Bit#(64) read_sstatus = read_mstatus & 64'h80000003000de762;
  Bit#(32) read_dcsr = {4'h4, 12'h0, reg_dcsr_ebreakm, 1'h0, reg_dcsr_ebreaks, reg_dcsr_ebreaku, 3'h0,
                        reg_dcsr_cause, reg_dcsr_v, 2'h0, reg_dcsr_step, reg_dcsr_prv};
  function Bit#(8) cfgByte(Integer i) = {pmp_l[i], 2'h0, pmp_a[i], pmp_x[i], pmp_w[i], pmp_r[i]};
  Bit#(64) read_pmpcfg0 = {cfgByte(7), cfgByte(6), cfgByte(5), cfgByte(4),
                           cfgByte(3), cfgByte(2), cfgByte(1), cfgByte(0)};
  function Bit#(64) pmpAddrRead(Integer i) = i < 8 ? (a_pmpaddr(i) ? zeroExtend(pmp_addr[i]) : 0) | pmpAddrRead(i + 1) : 0;

  -- the read: every CSR whose address matches drives its value
  Bit#(64) rdata = unique case
    a_misa       : 64'h800000000014112d;       -- RV64 ACDFIMSU
    a_mstatus    : read_mstatus;
    a_mtvec      : zeroExtend(read_mtvec);
    a_mip        : zeroExtend(read_mip);
    a_mie        : reg_mie;
    a_mscratch   : reg_mscratch;
    a_mepc       : signExtend(readEPC(reg_mepc));
    a_mtval      : signExtend(reg_mtval);
    a_mcause     : reg_mcause;
    a_mhartid    : zeroExtend(io_hartid);
    a_dcsr       : zeroExtend(read_dcsr);
    a_dpc        : signExtend(readEPC(reg_dpc));
    a_dscratch0  : reg_dscratch0;
    a_fflags     : zeroExtend(reg_fflags);
    a_frm        : zeroExtend(reg_frm);
    a_fcsr       : zeroExtend({reg_frm, reg_fflags});
    a_mcountinhibit : zeroExtend(reg_mcountinhibit);
    a_mcycle     : cycle.value;
    a_minstret   : instret.value;
    a_mhpmevent3 : reg_hpmevent_0;
    a_mhpmcounter3 : zeroExtend(hpm3.value);
    a_hpmcounter3 : zeroExtend(hpm3.value);
    a_mhpmevent4 : reg_hpmevent_1;
    a_mhpmcounter4 : zeroExtend(hpm4.value);
    a_hpmcounter4 : zeroExtend(hpm4.value);
    a_mcounteren : zeroExtend(reg_mcounteren[4:0]);
    a_cycle      : cycle.value;
    a_instret    : instret.value;
    a_menvcfg    : zeroExtend(reg_menvcfg_fiom);
    a_sstatus    : read_sstatus;
    a_sip        : zeroExtend(read_mip & read_mideleg);
    a_sie        : zeroExtend(reg_mie[15:0] & read_mideleg);
    a_sscratch   : reg_sscratch;
    a_scause     : reg_scause;
    a_stval      : signExtend(reg_stval);
    a_satp       : {reg_satp_mode, 16'h0, reg_satp_ppn};
    a_sepc       : signExtend(readEPC(reg_sepc));
    a_stvec      : signExtend(read_stvec);
    a_scounteren : zeroExtend(reg_scounteren[4:0]);
    a_mideleg    : zeroExtend(read_mideleg);
    a_medeleg    : read_medeleg;
    a_senvcfg    : zeroExtend(reg_senvcfg_fiom);
    a_pmpcfg0    : read_pmpcfg0;
    a_custom     : reg_custom_0;
    a_marchid    : 2;                            -- BOOM
    default      : pmpAddrRead(0);
  endcase;

  -- the written value: write, set or clear
  Bit#(3) cmd = io_rw_cmd;
  function Bit#(64) modify(Bit#(64) old) =
    ((cmd[1] ? old : 0) | io_rw_wdata) & ~(cmd[1:0] == 3 ? io_rw_wdata : 0);
  -- the written value is computed once per cycle (a wire), not at each use
  Wire#(Bit#(64)) wdata <- mkDWire(0);
  Bool wen = cmd == 5 || cmd == 6 || cmd == 7;
  function Bool writes(Bool a) = wen && a;

  -- system instructions (cmd 4) by their CSR-address field
  Bool system_insn = cmd == 4;
  Bool insn_call  = system_insn && io_rw_addr == 0;
  Bool insn_break = system_insn && io_rw_addr == 1;
  -- xRET: 0x102 / 0x302 (bit 9 picks M), or 0x7b2 (DRET); the decode ignores the rest
  Bool insn_ret   = system_insn && (fits(io_rw_addr, retAddrSM) || fits(io_rw_addr, retAddrD));
  Bool insn_wfi   = system_insn && io_rw_addr[11:2] == 10'h041;   -- 0x105
  Bool insn_cease = system_insn && io_rw_addr[11:2] == 10'h0c1;   -- 0x305
  Bool to_dret    = io_rw_addr[10] && io_rw_addr[7];
  Bool mret = insn_ret && io_rw_addr[9] && !to_dret;
  Bool dret = insn_ret && io_rw_addr[9] && to_dret;
  Bool sret = insn_ret && !io_rw_addr[9] && !reg_mstatus_v;
  Bit#(2) ret_prv = io_rw_addr[9] ? (to_dret ? reg_dcsr_prv : reg_mstatus_mpp)
    : {1'h0, reg_mstatus_v ? reg_vsstatus_spp : reg_mstatus_spp};

  -- traps
  Bool exception = insn_call || insn_break || io_exception;
  Bit#(64) cause = insn_call ? 8 + zeroExtend(reg_mstatus_prv[0] && reg_mstatus_v ? 2'h2 : reg_mstatus_prv)
    : insn_break ? 3 : io_cause;
  Bool causeIsDebugInt     = cause[63] && cause[7:0] == 14;
  Bool causeIsDebugTrigger = !cause[63] && cause[7:0] == 14;
  Bit#(4) ebreaks = {reg_dcsr_ebreakm, 1'h0, reg_dcsr_ebreaks, reg_dcsr_ebreaku};
  Bool causeIsDebugBreak   = !cause[63] && insn_break && ebreaks[reg_mstatus_prv];
  Bool singleStep = reg_dcsr_step && !reg_debug;
  Bool trapToDebug = reg_singleStepped || causeIsDebugInt || causeIsDebugTrigger || causeIsDebugBreak || reg_debug;
  Bit#(64) read_mideleg64 = zeroExtend(read_mideleg);
  Bool delegate = !reg_mstatus_prv[1]
    && (cause[63] ? read_mideleg64[cause[5:0]] : read_medeleg[cause[5:0]]);
  Bool delegateVS = False;                      -- no hypervisor
  Bool enterDebug = exception && trapToDebug && !reg_debug;
  Bool vsTrap = exception && !trapToDebug && delegateVS;
  Bool sTrap = exception && !trapToDebug && !delegateVS && delegate;
  Bool mTrap = exception && !trapToDebug && !delegateVS && !delegate;
  Bit#(40) epc = {io_pc[39:1], 1'h0};
  Bit#(40) tval = insn_break ? epc : io_tval;
  Bit#(2) trapPrv = trapToDebug ? (reg_debug ? reg_mstatus_prv : 3) : delegate ? 1 : 3;
  Bit#(2) nextPrv = insn_ret ? ret_prv : exception ? trapPrv : reg_mstatus_prv;
  Bool set_fs_dirty = writes(a_fcsr || a_frm || a_fflags) || io_fcsr_flags_valid || io_set_fs_dirty;
  Bool csr_stall = reg_wfi || io_status_cease_r;

  -- the core's view
  Bit#(40) notDebugTVec_base = delegate ? (delegateVS ? 0 : signExtend(read_stvec)) : zeroExtend(read_mtvec);
  method Bit#(64) io_rw_rdata = rdata;
  method Bool io_csr_stall = csr_stall;
  method Bool io_singleStep = singleStep;
  method Bool io_status_debug = reg_debug;
  method Bit#(2) io_status_dprv = reg_mstatus_mprv && !reg_debug ? reg_mstatus_mpp : reg_mstatus_prv;
  method Bit#(2) io_status_prv = reg_mstatus_prv;
  method Bool io_status_mxr = reg_mstatus_mxr;
  method Bool io_status_sum = reg_mstatus_sum;
  method Bit#(4) io_ptbr_mode = reg_satp_mode;
  method Bit#(44) io_ptbr_ppn = reg_satp_ppn;
  method Bit#(40) io_evec = insn_ret
    ? (io_rw_addr[9] ? (to_dret ? readEPC(reg_dpc) : readEPC(reg_mepc))
       : reg_mstatus_v ? readEPC(reg_vsepc) : readEPC(reg_sepc))
    : trapToDebug ? zeroExtend(reg_debug ? {8'h80, !insn_break, 3'h0} : 12'h800)
    -- vectored interrupts jump to base + 4 * cause
    : {notDebugTVec_base[0] && cause[63] && cause[7:6] == 0
         ? {notDebugTVec_base[39:8], cause[5:0]} : notDebugTVec_base[39:2], 2'h0};
  method Bit#(3) io_fcsr_rm = reg_frm;
  method Bool io_interrupt =
    ((io_interrupts_debug || m_interrupts != 0 || s_interrupts != 0) && !singleStep || reg_singleStepped)
    && !(reg_debug || io_status_cease_r);
  -- debug, then machine, then supervisor interrupts, each in rocket-chip's priority order
  method Bit#(64) io_interrupt_cause = {1'h1, 59'h0, priority case
    io_interrupts_debug : 4'he;
    m_interrupts[15] : 4'hf; m_interrupts[14] : 4'he; m_interrupts[13] : 4'hd; m_interrupts[12] : 4'hc;
    m_interrupts[11] : 4'hb; m_interrupts[3] : 4'h3; m_interrupts[7] : 4'h7; m_interrupts[9] : 4'h9;
    m_interrupts[1] : 4'h1; m_interrupts[5] : 4'h5; m_interrupts[10] : 4'ha; m_interrupts[2] : 4'h2;
    m_interrupts[6] : 4'h6; m_interrupts[8] : 4'h8; m_interrupts[0] : 4'h0; m_interrupts[4] : 4'h4;
    s_interrupts[15] : 4'hf; s_interrupts[14] : 4'he; s_interrupts[13] : 4'hd; s_interrupts[12] : 4'hc;
    s_interrupts[11] : 4'hb; s_interrupts[3] : 4'h3; s_interrupts[7] : 4'h7; s_interrupts[9] : 4'h9;
    s_interrupts[1] : 4'h1; s_interrupts[5] : 4'h5; s_interrupts[10] : 4'ha; s_interrupts[2] : 4'h2;
    s_interrupts[6] : 4'h6; s_interrupts[8] : 4'h8; s_interrupts[0] : 4'h0;
    default : 4'h4;
  endcase};
  -- NAPOT: the mask is the trailing ones of {addr, a[0]}, plus the 4-byte grain
  function Bit#(32) pmpMask(Integer i) = {{pmp_addr[i][28:0], pmp_a[i][0]} & ~({pmp_addr[i][28:0], pmp_a[i][0]} + 1), 2'h3};
  function PMP pmpAt(Integer i) = PMP {
    cfg: PMPConfig { l: pmp_l[i], a: pmp_a[i], x: pmp_x[i], w: pmp_w[i], r: pmp_r[i] },
    addr: pmp_addr[i], mask: pmpMask(i) };
  method Vector#(8, PMP) io_pmp = vec(pmpAt(0), pmpAt(1), pmpAt(2), pmpAt(3), pmpAt(4), pmpAt(5), pmpAt(6), pmpAt(7))
    except {«0_cfg_res», «1_cfg_res», «2_cfg_res», «3_cfg_res», «4_cfg_res», «5_cfg_res», «6_cfg_res», «7_cfg_res»};
  method Bit#(64) io_counters_0_eventSel = reg_hpmevent_0;
  method Bit#(64) io_counters_1_eventSel = reg_hpmevent_1;
  method Bit#(64) io_customCSRs_0_value = reg_custom_0;

  -- decode's questions about an instruction's CSR (bits 31:20) or privilege
  Bit#(32) dinst = io_decode_0_inst;
  Bit#(12) daddr = dinst[31:20];
  Bool allow_sfence_vma = reg_mstatus_prv[1] || !(!reg_mstatus_v && reg_mstatus_tvm);
  Bool csr_exists = daddr inside {12'h001, 12'h002, 12'h003, 12'h100, 12'h104, 12'h105, 12'h106,
      12'h10a, 12'h140, 12'h141, 12'h142, 12'h143, 12'h144, 12'h180, 12'h300, 12'h301, 12'h302,
      12'h303, 12'h304, 12'h305, 12'h306, 12'h30a, 12'h320, 12'h340, 12'h341, 12'h342, 12'h343,
      12'h344, 12'h3a0, 12'h3a2, 12'h7a0, 12'h7a1, 12'h7a2, 12'h7a3, 12'h7b0, 12'h7b1, 12'h7b2,
      12'h7c1, 12'hb00, 12'hb02, 12'hc00, 12'hc02, 12'hf11, 12'hf12, 12'hf13, 12'hf14, 12'hf15}
    || (daddr >= 12'h323 && daddr <= 12'h33f)   -- mhpmevent3..31
    || (daddr >= 12'h3b0 && daddr <= 12'h3bf)   -- pmpaddr0..15
    || (daddr >= 12'hb03 && daddr <= 12'hb1f)   -- mhpmcounter3..31
    || (daddr >= 12'hc03 && daddr <= 12'hc1f);  -- hpmcounter3..31
  Bool counterCSR = (daddr > 12'hbff && daddr < 12'hc20) || (daddr > 12'hc7f && daddr < 12'hca0);
  -- counteren: only cycle, time, instret, hpm3 and hpm4 (bits 0-4) exist
  Bit#(32) read_mcounteren = zeroExtend(reg_mcounteren[4:0]);
  Bit#(32) read_scounteren = zeroExtend(reg_scounteren[4:0]);
  Bool counterAllowed = (reg_mstatus_prv[1] || read_mcounteren[dinst[24:20]])
    && (reg_mstatus_prv != 0 || read_scounteren[dinst[24:20]]);
  Bool privTooLow = reg_mstatus_prv < dinst[29:28];
  Bool fp_illegal = reg_mstatus_fs == 0;
  Bool isRet = fits(dinst, retInsnA) || fits(dinst, retInsnB);
  Bit#(12) flushAddr = {daddr[11:10], daddr[9:0] | 10'h300};
  method Bool io_decode_0_fp_illegal = fp_illegal;
  method Bool io_decode_0_read_illegal = privTooLow || !csr_exists
    || ((daddr == 12'h180 || daddr == 12'h680) && !allow_sfence_vma)
    || (counterCSR && !counterAllowed)
    || (daddr[11:4] == 8'h7b && !reg_debug)      -- debug CSRs
    || (daddr[11:8] == 0 && fp_illegal);         -- FP CSRs
  method Bool io_decode_0_write_illegal = daddr[11:10] == 3;
  -- writes to mscratch .. mtval (0x340 .. 0x343, or their S aliases) need no flush
  method Bool io_decode_0_write_flush = !(flushAddr > 12'h33f && flushAddr < 12'h344);
  method Bool io_decode_0_system_illegal = privTooLow
    || (fits(dinst, wfiInsn) && !(reg_mstatus_prv[1] || !reg_mstatus_tw))
    || (isRet && !(reg_mstatus_prv[1] || !(!reg_mstatus_v && reg_mstatus_tsr)))
    || (isRet && dinst[30] && dinst[27] && !reg_debug)
    || (fits(dinst, sfenceVMA) && !allow_sfence_vma);

  rule access;
    wdata <= modify(rdata);
  endrule

  rule trap_status;
    -- privilege; H (2) is not supported and falls to U
    reg_mstatus_prv <= nextPrv == 2 ? 0 : nextPrv;
    reg_mstatus_v <= !insn_ret && (exception ? (trapToDebug ? reg_debug && reg_mstatus_v : delegateVS) : reg_mstatus_v);
    reg_mstatus_mpv <= !mret && (mTrap ? reg_mstatus_v : reg_mstatus_mpv);
    reg_mstatus_gva <= !mTrap && reg_mstatus_gva;
    reg_mstatus_mprv <= writes(a_mstatus) ? wdata[17] : !(insn_ret && !ret_prv[1]) && reg_mstatus_mprv;
    reg_mstatus_mpp <= writes(a_mstatus) ? (wdata[12:11] == 2 ? 0 : wdata[12:11])
      : mret ? 0 : mTrap ? reg_mstatus_prv : reg_mstatus_mpp;
    reg_mstatus_mpie <= writes(a_mstatus) ? wdata[7] : mret || (mTrap ? reg_mstatus_mie : reg_mstatus_mpie);
    reg_mstatus_mie <= writes(a_mstatus) ? wdata[3] : mret ? reg_mstatus_mpie : !mTrap && reg_mstatus_mie;
    reg_mstatus_spp <= writes(a_sstatus || a_mstatus) ? wdata[8] : !sret && (sTrap ? reg_mstatus_prv[0] : reg_mstatus_spp);
    reg_mstatus_spie <= writes(a_sstatus || a_mstatus) ? wdata[5] : sret || (sTrap ? reg_mstatus_sie : reg_mstatus_spie);
    reg_mstatus_sie <= writes(a_sstatus || a_mstatus) ? wdata[1] : sret ? reg_mstatus_spie : !sTrap && reg_mstatus_sie;
    reg_vsstatus_spp <= !(insn_ret && !io_rw_addr[9] && reg_mstatus_v)
      && (vsTrap ? reg_mstatus_prv[0] : reg_vsstatus_spp);
    if (writes(a_mstatus)) begin
      reg_mstatus_tsr <= wdata[22];
      reg_mstatus_tw <= wdata[21];
      reg_mstatus_tvm <= wdata[20];
    end
    if (writes(a_sstatus || a_mstatus)) begin
      reg_mstatus_mxr <= wdata[19];
      reg_mstatus_sum <= wdata[18];
    end
    reg_mstatus_fs <= writes(a_sstatus || a_mstatus) ? wdata[14:13] : set_fs_dirty ? 3 : reg_mstatus_fs;
  endrule

  rule trap_registers;
    reg_mepc <= writes(a_mepc) ? {wdata[39:1], 1'h0} : mTrap ? epc : reg_mepc;
    reg_mcause <= writes(a_mcause) ? wdata & 64'h800000000000000f : mTrap ? cause : reg_mcause;
    reg_mtval <= writes(a_mtval) ? wdata[39:0] : mTrap ? tval : reg_mtval;
    reg_sepc <= writes(a_sepc) ? {wdata[39:1], 1'h0} : sTrap ? epc : reg_sepc;
    reg_scause <= writes(a_scause) ? wdata & 64'h800000000000001f : sTrap ? cause : reg_scause;
    reg_stval <= writes(a_stval) ? wdata[39:0] : sTrap ? tval : reg_stval;
    if (vsTrap) reg_vsepc <= epc;
    if (writes(a_mscratch)) reg_mscratch <= wdata;
    if (writes(a_sscratch)) reg_sscratch <= wdata;
    if (writes(a_mtvec)) reg_mtvec <= wdata[31:0];
    if (writes(a_stvec)) reg_stvec <= wdata[38:0];
    if (writes(a_mideleg)) reg_mideleg <= wdata;
    if (writes(a_medeleg)) reg_medeleg <= wdata;
    if (writes(a_mcounteren)) reg_mcounteren <= wdata[31:0];
    if (writes(a_scounteren)) reg_scounteren <= wdata[31:0];
    if (writes(a_menvcfg)) reg_menvcfg_fiom <= wdata[0];
    if (writes(a_senvcfg)) reg_senvcfg_fiom <= wdata[0];
    -- satp: only Bare (0) and Sv39 (8) are written
    if (writes(a_satp) && (wdata[63:60] == 0 || wdata[63:60] == 8)) begin
      reg_satp_mode <= {wdata[63], 3'h0};
      reg_satp_ppn <= zeroExtend(wdata[19:0]);
    end
  endrule

  -- interrupt enables and software-writable pending bits; sie/sip reach only
  -- the delegated ones
  Bit#(64) new_mip = modify({54'h0, reg_mip_seip, 3'h0, reg_mip_stip, 3'h0, reg_mip_ssip, 1'h0});
  rule interrupts;
    reg_mie <= writes(a_sie) ? {reg_mie[63:16], (reg_mie[15:0] & ~read_mideleg) | (wdata[15:0] & read_mideleg)}
      : writes(a_mie) ? zeroExtend(wdata[15:0] & 16'haaa) : reg_mie;
    if (writes(a_mip)) begin
      reg_mip_seip <= new_mip[9];
      reg_mip_stip <= new_mip[5];
    end
    reg_mip_ssip <= writes(a_sip) ? (!reg_mideleg[1] && reg_mip_ssip) || (wdata[1] && reg_mideleg[1])
      : writes(a_mip) ? new_mip[1] : reg_mip_ssip;
    reg_wfi <= !((pending & 16'haaa) != 0 || io_interrupts_debug || exception)
      && ((insn_wfi && !singleStep && !reg_debug) || reg_wfi);
    io_status_cease_r <= insn_cease || io_status_cease_r;
  endrule

  rule debug;
    reg_debug <= !dret && (enterDebug || reg_debug);
    reg_dpc <= writes(a_dpc) ? {wdata[39:1], 1'h0} : enterDebug ? epc : reg_dpc;
    if (writes(a_dscratch0)) reg_dscratch0 <= wdata;
    reg_singleStepped <= singleStep && (io_retire || exception || reg_singleStepped);
    if (writes(a_dcsr)) begin
      reg_dcsr_ebreakm <= wdata[15];
      reg_dcsr_ebreaks <= wdata[13];
      reg_dcsr_ebreaku <= wdata[12];
      reg_dcsr_step <= wdata[2];
    end
    if (enterDebug) begin
      reg_dcsr_cause <= reg_singleStepped ? 4 : causeIsDebugInt ? 3 : causeIsDebugTrigger ? 2 : 1;
      reg_dcsr_v <= reg_mstatus_v;
    end
    reg_dcsr_prv <= writes(a_dcsr) ? (wdata[1:0] == 2 ? 0 : wdata[1:0]) : enterDebug ? reg_mstatus_prv : reg_dcsr_prv;
  endrule

  -- PMP entries: a locked entry is not written, nor the address below a locked TOR entry
  function Bool lockedTOR(Integer i) = pmp_l[i] && pmp_a[i] == 1;
  function Bool addrLocked(Integer i) = pmp_l[i] || (i < 7 ? lockedTOR(i + 1) : lockedTOR(7));
  rule pmp;
    for (Integer i = 0; i < 8; i = i + 1) begin
      if (writes(a_pmpcfg0) && !pmp_l[i]) begin
        pmp_l[i] <= wdata[8 * i + 7];
        pmp_a[i] <= wdata[8 * i + 4 : 8 * i + 3];
        pmp_x[i] <= wdata[8 * i + 2];
        pmp_w[i] <= wdata[8 * i + 1] && wdata[8 * i];   -- W without R is reserved
        pmp_r[i] <= wdata[8 * i];
      end
      if (writes(a_pmpaddr(i)) && !addrLocked(i)) pmp_addr[i] <= wdata[29:0];
    end
  endrule

  -- floating point and counters
  instret.reset = reset;
  instret.inc = io_retire;
  instret.inhibit = reg_mcountinhibit[2];
  instret.write = writes(a_minstret);
  instret.wdata = wdata;
  cycle.reset = reset;
  cycle.inc = !csr_stall;
  cycle.inhibit = reg_mcountinhibit[0];
  cycle.write = writes(a_mcycle);
  cycle.wdata = wdata;
  hpm3.reset = reset;
  hpm3.inc = io_counters_0_inc;
  hpm3.inhibit = reg_mcountinhibit[3];
  hpm3.write = writes(a_mhpmcounter3);
  hpm3.wdata = wdata[39:0];
  hpm4.reset = reset;
  hpm4.inc = io_counters_1_inc;
  hpm4.inhibit = reg_mcountinhibit[4];
  hpm4.write = writes(a_mhpmcounter4);
  hpm4.wdata = wdata[39:0];
  rule fp_and_counters;
    reg_fflags <= writes(a_fcsr || a_fflags) ? wdata[4:0]
      : reg_fflags | (io_fcsr_flags_valid ? io_fcsr_flags_bits : 0);
    reg_frm <= writes(a_fcsr) ? wdata[7:5] : writes(a_frm) ? wdata[2:0] : reg_frm;
    if (writes(a_mcountinhibit)) reg_mcountinhibit <= wdata[4:0] & 5'h1d;   -- not instret's... time (bit 1)
    if (writes(a_mhpmevent3)) reg_hpmevent_0 <= zeroExtend(wdata[13:0] & 14'h3f03);
    if (writes(a_mhpmevent4)) reg_hpmevent_1 <= zeroExtend(wdata[13:0] & 14'h3f03);
    -- the custom CSR: only bit 3 is writable
    if (writes(a_custom)) reg_custom_0 <= (wdata & 64'h8) | (reg_custom_0 & ~64'h8);
  endrule

  rule clear (reset);
    reg_mstatus_prv <= 3;
    reg_mstatus_v <= False;
    reg_mstatus_mpv <= False;
    reg_mstatus_gva <= False;
    reg_mstatus_tsr <= False;
    reg_mstatus_tw <= False;
    reg_mstatus_tvm <= False;
    reg_mstatus_mxr <= False;
    reg_mstatus_sum <= False;
    reg_mstatus_mprv <= False;
    reg_mstatus_fs <= 0;
    reg_mstatus_mpp <= 3;
    reg_mstatus_spp <= False;
    reg_mstatus_mpie <= False;
    reg_mstatus_spie <= False;
    reg_mstatus_mie <= False;
    reg_mstatus_sie <= False;
    reg_dcsr_ebreakm <= False;
    reg_dcsr_ebreaks <= False;
    reg_dcsr_ebreaku <= False;
    reg_dcsr_cause <= 0;
    reg_dcsr_v <= False;
    reg_dcsr_step <= False;
    reg_dcsr_prv <= 3;
    reg_debug <= False;
    pmp_l <= 0;
    pmp_a <= 0;
    reg_mcause <= 0;
    reg_mtvec <= 0;
    reg_menvcfg_fiom <= False;
    reg_senvcfg_fiom <= False;
    reg_satp_mode <= 0;
    reg_wfi <= False;
    io_status_cease_r <= False;
    reg_mcountinhibit <= 0;
    reg_hpmevent_0 <= 0;
    reg_hpmevent_1 <= 0;
    reg_custom_0 <= 0;
  endrule

  schedule access ≫ (trap_status ∥ trap_registers ∥ interrupts ∥ debug ∥ pmp ∥ fp_and_counters
            ∥ instret.schedule ∥ cycle.schedule ∥ hpm3.schedule ∥ hpm4.schedule) ≫ clear;
endmodule

end Examples.Boom.Control
