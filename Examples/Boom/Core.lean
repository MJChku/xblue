-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.FPU.Pipeline
import Examples.Boom.Exec.ExeUnits
import Examples.Boom.Control.Decode
import Examples.Boom.Control.CSR
import Examples.Boom.Rename.BranchMask
import Examples.Boom.Rename.RenameStage
import Examples.Boom.Rename.Dispatcher
import Examples.Boom.Rename.Rob
import Examples.Boom.Arbiter
open XBlue

/-
  BOOM's `BoomCore` (core.scala), one wide: decode, rename (integer and FP
  rename stages side by side), dispatch to three issue queues (memory,
  integer, FP), the integer register file and register read, the memory
  address unit and the integer execution unit (ALU, multiplier, divider,
  int-to-FP), the FP pipeline, the ROB and the CSR file. The fetch unit,
  the LSU and the page-table walker are outside (the tile connects them).

  The children are the groups' modules (Examples/Boom/*). What is the
  core's own:
  * branch resolution: the ALU's branch result is registered (`brinfo`,
    stage b1: the resolve and mispredict masks every unit sees) and once more
    (`b2`, the redirect the front end takes and the mispredicted branch's
    tag);
  * the front-end redirect: a pipeline flush from the ROB (one cycle later,
    to the trap vector, the instruction itself or the next one) or a
    mispredict (to the branch's target), with the global history repaired;
  * decode handshakes, the dispatch micro-op (the integer stage's micro-op
    with the FP stage's physical registers where the operand is FP), the
    dispatch stall, the writeback arbiter and the register-file write ports;
  * the CSR interface: exceptions and retirement a cycle after commit, the
    performance-counter events.
  BOOM also keeps debug counters (branches, jumps, cycles, instret) and an
  idle-cycle counter that only feed assertions; they are not visible at the
  ports and are left out. Registers that all hold last cycle's flush (BOOM
  has nine `RegNext(rob.io.flush.valid)`) are one register here, `flushed`.

  Schedule: the children whose outputs are wires computed by rules (the
  ALU, the issue units' select/collapse, the ROB's head reads, the FPU's
  datapaths and the FP issue unit) run those rules first, then the core's
  outputs, then every child's register updates in parallel with the core's.

  A child's input that its own (co-simulated) design leaves out, `except`,
  reads as zero there; such inputs are bound to zero here, and a micro-op
  that carries fields a child has no port for is masked to the child's
  fields, so each child sees what it saw in its co-simulation.
-/

-- the micro-op fields a branch resolution carries (BOOM's BrUpdateInfo uop)
xblue typedef struct {
  Bit#(3) stq_idx; Bit#(3) ldq_idx; Bit#(5) rob_idx; Bit#(6) pc_lob; Bool edge_inst;
  Bit#(4) ftq_idx; Bit#(3) br_tag; Bit#(8) br_mask; Bool is_rvc;
} BrUop;
-- the ALU's branch result, registered
xblue typedef struct {
  Bit#(21) target_offset; Bit#(2) pc_sel; Bit#(3) cfi_type; Bool taken; Bool mispredict;
  Bool valid; BrUop uop;
} BrInfo;
-- an integer writeback request (BOOM's ExeUnitResp, the fields the arbiter carries)
xblue typedef struct {
  Bool predicated; Bit#(64) data; Bit#(2) dst_rtype; Bool uses_stq; Bool is_amo; Bit#(6) pdst;
  Bit#(5) rob_idx; Bool valid;
} CoreWbResp;
-- a request for an FTQ entry's PC
xblue typedef struct { Bit#(4) bits; Bool valid; } FtqPcReq;

namespace Examples.Boom
-- children call Lean helpers of their own namespaces
open Examples.Boom.FPU Examples.Boom.Issue Examples.Boom.Exec Examples.Boom.Control
  Examples.Boom.Rename
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.dupNamespace false

xblue module mkBoomCore;
  input Clock clock;
  input Bool reset;
  input Bool io_hartid;
  input Bool io_interrupts_debug;
  input Bool io_interrupts_mtip;
  input Bool io_interrupts_msip;
  input Bool io_interrupts_meip;
  input Bool io_interrupts_seip;
  -- the fetch unit
  input Bool io_ifu_fetchpacket_valid;
  input Bool io_ifu_fetchpacket_bits_uops_0_valid;
  input MicroOp io_ifu_fetchpacket_bits_uops_0_bits only {debug_fsrc, bp_xcpt_if, bp_debug_if,
    xcpt_ae_if, xcpt_pf_if, taken, pc_lob, edge_inst, ftq_idx, is_sfb, debug_pc, is_rvc,
    debug_inst, inst};
  input Bool io_ifu_get_pc_0_entry_cfi_idx_valid;
  input Bit#(2) io_ifu_get_pc_0_entry_cfi_idx_bits;
  input Bit#(5) io_ifu_get_pc_0_entry_ras_idx;
  input Bool io_ifu_get_pc_0_entry_start_bank;
  input Bit#(40) io_ifu_get_pc_0_pc;
  input Bit#(40) io_ifu_get_pc_0_com_pc;
  input Bool io_ifu_get_pc_0_next_val;
  input Bit#(40) io_ifu_get_pc_0_next_pc;
  input Bit#(2) io_ifu_get_pc_1_entry_cfi_idx_bits;
  input Bit#(4) io_ifu_get_pc_1_entry_br_mask;
  input Bool io_ifu_get_pc_1_entry_cfi_is_call;
  input Bool io_ifu_get_pc_1_entry_cfi_is_ret;
  input Bool io_ifu_get_pc_1_entry_start_bank;
  input Bit#(64) io_ifu_get_pc_1_ghist_old_history;
  input Bool io_ifu_get_pc_1_ghist_current_saw_branch_not_taken;
  input Bool io_ifu_get_pc_1_ghist_new_saw_branch_not_taken;
  input Bool io_ifu_get_pc_1_ghist_new_saw_branch_taken;
  input Bit#(5) io_ifu_get_pc_1_ghist_ras_idx;
  input Bit#(40) io_ifu_get_pc_1_pc;
  input Bool io_ifu_perf_acquire;
  input Bool io_ifu_perf_tlbMiss;
  input Bool io_ptw_perf_l2miss;
  -- the LSU
  input Bool io_lsu_exe_0_iresp_valid;
  input MicroOp io_lsu_exe_0_iresp_bits_uop only {dst_rtype, uses_stq, is_amo, pdst, rob_idx};
  input Bit#(64) io_lsu_exe_0_iresp_bits_data;
  input Bool io_lsu_exe_0_fresp_valid;
  input MicroOp io_lsu_exe_0_fresp_bits_uop only {fp_val, dst_rtype, uses_stq, is_amo, mem_size,
    pdst, stq_idx, rob_idx, br_mask, uopc};
  input Bit#(65) io_lsu_exe_0_fresp_bits_data;
  input Bit#(3) io_lsu_dis_ldq_idx_0;
  input Bit#(3) io_lsu_dis_stq_idx_0;
  input Bool io_lsu_ldq_full_0;
  input Bool io_lsu_stq_full_0;
  input Bool io_lsu_fp_stdata_ready;
  input Bool io_lsu_clr_bsy_0_valid;
  input Bit#(5) io_lsu_clr_bsy_0_bits;
  input Bool io_lsu_clr_bsy_1_valid;
  input Bit#(5) io_lsu_clr_bsy_1_bits;
  input Bool io_lsu_spec_ld_wakeup_0_valid;
  input Bit#(6) io_lsu_spec_ld_wakeup_0_bits;
  input Bool io_lsu_ld_miss;
  input Bool io_lsu_fencei_rdy;
  input Bool io_lsu_lxcpt_valid;
  input Bit#(8) io_lsu_lxcpt_bits_uop_br_mask;
  input Bit#(5) io_lsu_lxcpt_bits_uop_rob_idx;
  input Bit#(5) io_lsu_lxcpt_bits_cause;
  input Bit#(40) io_lsu_lxcpt_bits_badvaddr;
  input Bool io_lsu_perf_acquire;
  input Bool io_lsu_perf_release;
  input Bool io_lsu_perf_tlbMiss;

  -- ===== the children =====
  DecodeUnit decode_units_0 <- mkDecodeUnit;
  BranchMaskGenerationLogic dec_brmask_logic <- mkBranchMaskGenerationLogic(8);
  RenameStage rename_stage <- mkRenameStage(0, 52, 3, 1);
  RenameStage fp_rename_stage <- mkRenameStage(1, 48, 2, 0);
  BasicDispatcher dispatcher <- mkBasicDispatcher;
  IssueUnitCollapsing mem_issue_unit <- mkIssueUnitCollapsing(8, 3, 0);
  IssueUnitCollapsing int_issue_unit <- mkIssueUnitCollapsing(8, 3, 0);
  RegisterFile iregfile <- mkRegisterFile(52, 6, 64, 4, 2, 1);
  RegisterRead iregister_read <- mkRegisterRead(2, 0x21, 64, 2, 3);
  ALUExeUnit memExeUnit <- mkALUExeUnit;
  ALUExeUnit_1 alu_exe_unit <- mkALUExeUnit_1;
  FpPipeline fp_pipeline <- mkFpPipeline;
  Arbiter#(CoreWbResp) ll_wbarb <- mkArbiter(2);
  Rob rob <- mkRob(32, 4);
  CSRFile csr <- mkCSRFile;
  Arbiter#(FtqPcReq) ftq_arb <- mkArbiter(3);

  -- ===== the core's registers =====
  Reg#(BrInfo)   brinfo <- mkRegU;          -- b1: the ALU's branch result
  Reg#(BrUop)    b2_uop <- mkRegU;          -- b2: the resolved branch
  Reg#(Bool)     b2_mispredict <- mkRegU;
  Reg#(Bool)     b2_taken <- mkRegU;
  Reg#(Bit#(3))  b2_cfi_type <- mkRegU;
  Reg#(Bit#(2))  b2_pc_sel <- mkRegU;
  Reg#(Bit#(21)) b2_target_offset <- mkRegU;
  Reg#(Bit#(40)) b2_jalr_target_REG <- mkRegU;
  Reg#(Bit#(40)) b2_jalr_target <- mkRegU;
  Reg#(Bool)     flushed <- mkRegU;          -- the ROB flushed last cycle
  Reg#(Bit#(3))  flush_typ <- mkRegU;
  Reg#(Bit#(40)) evec_REG <- mkRegU;          -- the trap vector, two cycles late
  Reg#(Bit#(40)) evec_REG_1 <- mkRegU;
  Reg#(Bit#(6))  flush_pc_lob <- mkRegU;
  Reg#(Bool)     flush_edge_inst <- mkRegU;
  Reg#(Bool)     flush_is_rvc <- mkRegU;
  Reg#(Bit#(4))  flush_ftq_idx <- mkRegU;
  Reg#(Bool)     io_ifu_sfence_REG_valid <- mkRegU;
  Reg#(Bool)     io_ifu_sfence_REG_bits_rs1 <- mkRegU;
  Reg#(Bool)     io_ifu_sfence_REG_bits_rs2 <- mkRegU;
  Reg#(Bit#(39)) io_ifu_sfence_REG_bits_addr <- mkRegU;
  Reg#(Bool)     io_ifu_flush_icache_REG <- mkRegU;
  Reg#(Bool)     dec_finished_mask <- mkReg(0);
  Reg#(Bool)     jmp_pc_req_valid_REG <- mkRegU;
  Reg#(Bit#(4))  jmp_pc_req_bits_REG <- mkRegU;
  Reg#(Bool)     sys_pc2epc_REG <- mkRegU;     -- a dispatched instruction that needs its PC
  Reg#(Bit#(4))  io_ifu_commit_bits_REG <- mkRegU;
  Reg#(Bit#(5))  saturating_loads_counter <- mkReg(0);
  Reg#(Bool)     pause_mem_REG <- mkRegU;
  Reg#(Bit#(10)) int_fu_types_mask <- mkRegU;
  Reg#(Bool)     csr_io_retire_REG <- mkRegU;
  Reg#(Bool)     csr_io_exception_REG <- mkRegU;
  Reg#(Bit#(6))  csr_io_pc_REG <- mkRegU;
  Reg#(Bool)     csr_io_pc_REG_1 <- mkRegU;
  Reg#(Bit#(64)) csr_io_cause_REG <- mkRegU;
  Reg#(Bit#(40)) csr_io_tval_REG <- mkRegU;
  Reg#(Bool)     csr_io_counters_0_inc_REG <- mkRegU;
  Reg#(Bool)     csr_io_counters_1_inc_REG <- mkRegU;

  -- ===== signals decided once per cycle =====
  -- Plain connections, each computed by a rule below in dependency order: read
  -- by several children, a wire stops the front end from expanding the
  -- producer's logic again at every use.
  Wire#(Bool)       redirect_flush <- mkDWire(0);
  Wire#(Bool)       dis_stall <- mkDWire(0);
  Wire#(Bool)       dis_fire <- mkDWire(0);
  Wire#(MicroOp)    dis_uop <- mkDWire(0);
  Wire#(Bool)       dec_ready <- mkDWire(0);
  Wire#(MicroOp)    dec_uop_br <- mkDWire(0);
  Wire#(MicroOp)    mem_iss_uop <- mkDWire(0);
  Wire#(MicroOp)    int_iss_uop <- mkDWire(0);
  Wire#(Bool)       mem_iss_valid <- mkDWire(0);
  Wire#(Bool)       int_iss_valid <- mkDWire(0);
  Wire#(MicroOp)    iresp_uop <- mkDWire(0);
  Wire#(Bool)       iresp_valid <- mkDWire(0);
  Wire#(CoreWbResp) ll <- mkDWire(0);
  Wire#(Bool)       fp_to_int_valid <- mkDWire(0);     -- the FP pipeline's results
  Wire#(MicroOp)    fp_to_int_uop <- mkDWire(0);
  Wire#(Bit#(64))   fp_to_int_data <- mkDWire(0);
  Wire#(Bool)       fp_to_int_predicated <- mkDWire(0);
  Wire#(Bool)       fp_to_sdq_valid <- mkDWire(0);
  Wire#(MicroOp)    fp_to_sdq_uop <- mkDWire(0);
  Wire#(Bit#(64))   fp_to_sdq_data <- mkDWire(0);

  -- ===== branch resolution =====
  Bit#(8) b1_resolve_mask = brinfo.valid ? 8'h1 << zeroExtend(brinfo.uop.br_tag) : 0;
  Bit#(8) b1_mispredict_mask = brinfo.valid && brinfo.mispredict ? 8'h1 << zeroExtend(brinfo.uop.br_tag) : 0;
  Bool b1_mispredict = b1_mispredict_mask != 0;
  function BrUop brUopOf(MicroOp u) = BrUop {
    stq_idx: u.stq_idx, ldq_idx: u.ldq_idx, rob_idx: u.rob_idx, pc_lob: u.pc_lob,
    edge_inst: u.edge_inst, ftq_idx: u.ftq_idx, br_tag: u.br_tag, br_mask: u.br_mask,
    is_rvc: u.is_rvc };

  -- ===== the front-end redirect =====
  Bool b2_redirect = b2_mispredict && !flushed;   -- a flush takes precedence
  Bool redirect_flush_v = flushed || b2_redirect || rob.io_flush_frontend || b1_mispredict;
  -- the PC of the instruction the ROB flushed, from its FTQ entry
  Bit#(40) flush_pc = {io_ifu_get_pc_0_pc[39:6], 6'h0} + zeroExtend(flush_pc_lob)
                      - zeroExtend({flush_edge_inst, 1'b0});
  -- the mispredicted branch's PC and fall-through
  Bit#(40) b2_pc = {io_ifu_get_pc_1_pc[39:6], b2_uop.pc_lob};
  Bit#(40) b2_npc = b2_pc + (b2_uop.is_rvc || b2_uop.edge_inst ? 40'd2 : 40'd4);
  Bool b2_is_br = b2_cfi_type == 1;     -- CFI_BR
  Bool b2_br_taken = b2_is_br && b2_taken;
  -- a not-taken branch that falls through within the fetch packet keeps the history
  Bool use_same_ghist = b2_is_br && !b2_taken
    && io_ifu_get_pc_1_pc[39:6] == b2_npc[39:6] && b2_npc[5:3] == 0;
  Bit#(2) cfi_idx = b2_uop.pc_lob[2:1];
  Bool at_cfi = io_ifu_get_pc_1_entry_cfi_idx_bits == cfi_idx;
  Bit#(4) cfi_idx_oh = 4'h1 << zeroExtend(cfi_idx);
  -- the fetch packet's slots up to the branch
  Bit#(4) up_to_cfi = {cfi_idx == 3, cfi_idx[1], cfi_idx != 0, 1'b1};
  Bool saw_not_taken = (io_ifu_get_pc_1_entry_br_mask & up_to_cfi & ~(b2_br_taken ? cfi_idx_oh : 0)) != 0
    || io_ifu_get_pc_1_ghist_current_saw_branch_not_taken;
  Bit#(64) old_history = io_ifu_get_pc_1_ghist_old_history;

  -- ===== decode =====
  MicroOp dec_uop = decode_units_0.io_deq_uop;
  Bool dec_valid = io_ifu_fetchpacket_valid && io_ifu_fetchpacket_bits_uops_0_valid && !dec_finished_mask;
  Bool dec_is_branch = (dec_uop.is_br && !dec_uop.is_sfb) || dec_uop.is_jalr;

  -- ===== rename and dispatch =====
  MicroOp ren_uop = rename_stage.io_ren2_uops_0;
  MicroOp fp_ren_uop = fp_rename_stage.io_ren2_uops_0;
  Bool ren_valid = rename_stage.io_ren2_mask_0;
  Bool lrs1_int = ren_uop.lrs1_rtype == 0;
  Bool lrs1_fp = ren_uop.lrs1_rtype == 1;
  Bool lrs2_int = ren_uop.lrs2_rtype == 0;
  Bool lrs2_fp = ren_uop.lrs2_rtype == 1;
  Bool dst_fp = ren_uop.dst_rtype == 1;
  -- an instruction that must wait for an empty pipeline (BOOM's custom CSR bit 3: all)
  Bool wait_for_empty_pipeline = (ren_uop.is_unique || csr.io_customCSRs_0_value[3])
    && (!rob.io_empty || !io_lsu_fencei_rdy);
  Bool dis_stall_v = ren_valid && (!rob.io_ready || rename_stage.io_ren_stalls_0
    || fp_rename_stage.io_ren_stalls_0
    || (io_lsu_ldq_full_0 && ren_uop.uses_ldq) || (io_lsu_stq_full_0 && ren_uop.uses_stq)
    || !dispatcher.io_ren_uops_0_ready || wait_for_empty_pipeline
    || b1_mispredict || b2_mispredict || redirect_flush);

  -- the dispatched micro-op: physical registers from the stage of each operand's file,
  -- the ROB, load-queue and store-queue slots it takes
  MicroOp dis_uop_v =
    (ren_uop & ~MicroOp { pdst: 6'h3f, prs1: 6'h3f, prs2: 6'h3f, prs3: 6'h3f, stale_pdst: 6'h3f,
                          prs1_busy: 1, prs2_busy: 1, prs3_busy: 1, rob_idx: 5'h1f,
                          ldq_idx: 3'h7, stq_idx: 3'h7 })
    | MicroOp {
      pdst: dst_fp ? fp_ren_uop.pdst : ren_uop.dst_rtype == 0 ? ren_uop.pdst : 0,
      prs1: lrs1_fp ? fp_ren_uop.prs1 : lrs1_int ? ren_uop.prs1 : ren_uop.lrs1,
      prs2: lrs2_fp ? fp_ren_uop.prs2 : ren_uop.prs2,
      prs3: fp_ren_uop.prs3,
      stale_pdst: dst_fp ? fp_ren_uop.stale_pdst : ren_uop.stale_pdst,
      prs1_busy: (ren_uop.prs1_busy && lrs1_int) || (fp_ren_uop.prs1_busy && lrs1_fp),
      prs2_busy: (ren_uop.prs2_busy && lrs2_int) || (fp_ren_uop.prs2_busy && lrs2_fp),
      prs3_busy: fp_ren_uop.prs3_busy && ren_uop.frs3_en,
      rob_idx: rob.io_rob_tail_idx, ldq_idx: io_lsu_dis_ldq_idx_0, stq_idx: io_lsu_dis_stq_idx_0 };

  -- decode fires unless dispatch, the ROB, the branch masks or a redirect hold it
  Bool dec_ready_v = dec_valid && !(dis_stall || rob.io_commit_rollback
    || (dec_uop.exception && !ftq_arb.io[2]) || dec_brmask_logic.io_is_full_0
    || b1_mispredict || b2_mispredict || redirect_flush);

  -- ===== issue, register read, execute, writeback =====
  -- a micro-op woken by a load that missed is dropped at register read
  Bool int_iss_poisoned = int_iss_uop.iw_p1_poisoned || int_iss_uop.iw_p2_poisoned;
  RegisterReadOut#(2, 4, 64) rr = iregister_read.io;
  Bool iresp_int = iresp_valid && iresp_uop.dst_rtype == 0;
  Bool ll_int = ll.valid && ll.dst_rtype == 0;
  -- wakeups: the long-latency writeback, a fast (bypassable) issue, a slow ALU result
  Bool fast_wakeup_valid = int_iss_valid && int_iss_uop.bypassable && int_iss_uop.dst_rtype == 0
    && int_iss_uop.ldst_val && !(io_lsu_ld_miss && int_iss_poisoned);
  Bool slow_wakeup_valid = iresp_int && !iresp_uop.bypassable;
  Vector#(3, IssueWakeup) iss_wakeups = vec(
    IssueWakeup { valid: ll_int, bits_pdst: ll.pdst },
    IssueWakeup { valid: fast_wakeup_valid, bits_pdst: int_iss_uop.pdst },
    IssueWakeup { valid: slow_wakeup_valid, bits_pdst: iresp_uop.pdst });
  Bool loads_saturating = mem_iss_valid && mem_iss_uop.uses_ldq;
  -- the issue queues have no port for prs3_busy (integer micro-ops have no rs3)
  function MicroOp noPrs3Busy(MicroOp u) = u & ~MicroOp { prs3_busy: 1 };
  -- an FP micro-op reaches the FP rename stage with only its register fields
  function MicroOp fpRenameFields(MicroOp u) = MicroOp {
    is_br: u.is_br, is_jalr: u.is_jalr, is_sfb: u.is_sfb, br_tag: u.br_tag, ldst: u.ldst,
    lrs1: u.lrs1, lrs2: u.lrs2, lrs3: u.lrs3, ldst_val: u.ldst_val, dst_rtype: u.dst_rtype,
    lrs1_rtype: u.lrs1_rtype, lrs2_rtype: u.lrs2_rtype, frs3_en: u.frs3_en };
  MicroOp dec_uop_br_v = (dec_uop & ~MicroOp { br_mask: 8'hff, br_tag: 3'h7 })
    | MicroOp { br_mask: dec_brmask_logic.io_br_mask_0, br_tag: dec_brmask_logic.io_br_tag_0 };
  MicroOp com_uop = rob.io_commit_uops_0;

  -- ===== CSR interface =====
  -- a performance-counter event (rocket's EventSets: 0 exceptions, 1 branch events, 2/3 misses)
  function Bool counterInc(Bit#(64) sel) =
    sel[1] ? (sel[13:8] & {io_ptw_perf_l2miss, io_lsu_perf_tlbMiss, io_ifu_perf_tlbMiss,
                           io_lsu_perf_release, io_lsu_perf_acquire, io_ifu_perf_acquire}) != 0
    : sel[0] ? (sel[11:9] & {rob.io_flush_valid, b2_mispredict && b2_cfi_type == 3, b2_mispredict}) != 0
    : sel[8] && rob.io_com_xcpt_valid;
  Bit#(64) badvaddr = rob.io_com_xcpt_bits_badvaddr;
  -- the 39-bit virtual address with its top bit made canonical
  Bit#(40) tval = {badvaddr[63:39] == 0 || badvaddr[63:39] == 25'h1ffffff ? badvaddr[39] : !badvaddr[38],
                   badvaddr[38:0]};

  -- ===== bindings =====
  decode_units_0.io_enq_uop = io_ifu_fetchpacket_bits_uops_0_bits;
  decode_units_0.io_csr_decode_fp_illegal = csr.io_decode_0_fp_illegal;
  decode_units_0.io_csr_decode_read_illegal = csr.io_decode_0_read_illegal;
  decode_units_0.io_csr_decode_write_illegal = csr.io_decode_0_write_illegal;
  decode_units_0.io_csr_decode_write_flush = csr.io_decode_0_write_flush;
  decode_units_0.io_csr_decode_system_illegal = csr.io_decode_0_system_illegal;
  decode_units_0.io_interrupt = csr.io_interrupt;
  decode_units_0.io_interrupt_cause = csr.io_interrupt_cause;

  dec_brmask_logic.reset = reset;
  dec_brmask_logic.io_is_branch_0 = !dec_finished_mask && dec_is_branch;
  dec_brmask_logic.io_will_fire_0 = dec_ready && dec_is_branch;
  dec_brmask_logic.io_brupdate_b1_resolve_mask = b1_resolve_mask;
  dec_brmask_logic.io_brupdate_b2_uop_br_mask = b2_uop.br_mask;
  dec_brmask_logic.io_brupdate_b2_mispredict = b2_mispredict;
  dec_brmask_logic.io_flush_pipeline = flushed;

  rename_stage.reset = reset;
  rename_stage.io_kill = redirect_flush;
  rename_stage.io_dec_fire_0 = dec_ready;
  rename_stage.io_dec_uops_0 = dec_uop_br;
  rename_stage.io_brupdate_b1_resolve_mask = b1_resolve_mask;
  rename_stage.io_brupdate_b2_uop_br_tag = b2_uop.br_tag;
  rename_stage.io_brupdate_b2_mispredict = b2_mispredict;
  rename_stage.io_dis_fire_0 = dis_fire;
  rename_stage.io_dis_ready = !dis_stall;
  rename_stage.io_wakeups = vec(
    RenameWakeup { valid: ll_int, bits_uop_pdst: ll.pdst, bits_uop_dst_rtype: ll.dst_rtype },
    RenameWakeup { valid: fast_wakeup_valid, bits_uop_pdst: int_iss_uop.pdst,
                   bits_uop_dst_rtype: int_iss_uop.dst_rtype },
    RenameWakeup { valid: slow_wakeup_valid, bits_uop_pdst: iresp_uop.pdst,
                   bits_uop_dst_rtype: iresp_uop.dst_rtype });
  rename_stage.io_com_valids_0 = rob.io_commit_valids_0;
  rename_stage.io_com_uops_0 = com_uop;
  rename_stage.io_rbk_valids_0 = rob.io_commit_rbk_valids_0;
  rename_stage.io_rollback = rob.io_commit_rollback;
  rename_stage.io_debug_rob_empty = rob.io_empty;

  -- the FP stage (RenameStage_1) has no decode-fire or resolve-mask port
  fp_rename_stage.reset = reset;
  fp_rename_stage.io_kill = redirect_flush;
  fp_rename_stage.io_dec_fire_0 = False;
  fp_rename_stage.io_dec_uops_0 = fpRenameFields(dec_uop_br);
  fp_rename_stage.io_brupdate_b1_resolve_mask = 0;
  fp_rename_stage.io_brupdate_b2_uop_br_tag = b2_uop.br_tag;
  fp_rename_stage.io_brupdate_b2_mispredict = b2_mispredict;
  fp_rename_stage.io_dis_fire_0 = dis_fire;
  fp_rename_stage.io_dis_ready = !dis_stall;
  fp_rename_stage.io_wakeups = vec(
    RenameWakeup { valid: fp_pipeline.io_wakeups_0_valid,
                   bits_uop_pdst: fp_pipeline.io_wakeups_0_bits_uop.pdst,
                   bits_uop_dst_rtype: fp_pipeline.io_wakeups_0_bits_uop.dst_rtype },
    RenameWakeup { valid: fp_pipeline.io_wakeups_1_valid,
                   bits_uop_pdst: fp_pipeline.io_wakeups_1_bits_uop.pdst,
                   bits_uop_dst_rtype: fp_pipeline.io_wakeups_1_bits_uop.dst_rtype });
  fp_rename_stage.io_com_valids_0 = rob.io_commit_valids_0;
  fp_rename_stage.io_com_uops_0 = com_uop;
  fp_rename_stage.io_rbk_valids_0 = rob.io_commit_rbk_valids_0;
  fp_rename_stage.io_rollback = rob.io_commit_rollback;
  fp_rename_stage.io_debug_rob_empty = rob.io_empty;

  dispatcher.io_ren_uops_0_valid = dis_fire;
  dispatcher.io_ren_uops_0_bits = dis_uop;
  dispatcher.io_dis_uops_0_0_ready = mem_issue_unit.io_dis_uops_0_ready;
  dispatcher.io_dis_uops_1_0_ready = int_issue_unit.io_dis_uops_0_ready;
  dispatcher.io_dis_uops_2_0_ready = fp_pipeline.io_dis_uops_0_ready;

  mem_issue_unit.reset = reset;
  mem_issue_unit.io_dis_uops_0_valid = dispatcher.io_dis_uops_0_0_valid;
  mem_issue_unit.io_dis_uops_0_bits = noPrs3Busy(dispatcher.io_dis_uops_0_0_bits);
  mem_issue_unit.io_wakeup_ports = iss_wakeups;
  mem_issue_unit.io_spec_ld_wakeup_0_valid = io_lsu_spec_ld_wakeup_0_valid;
  mem_issue_unit.io_spec_ld_wakeup_0_bits = io_lsu_spec_ld_wakeup_0_bits;
  -- loads pause for a cycle after 31 back to back
  mem_issue_unit.io_fu_types_0 = {7'h0, !(pause_mem_REG && saturating_loads_counter == 5'h1f), 2'h0};
  mem_issue_unit.io_brupdate_b1_resolve_mask = b1_resolve_mask;
  mem_issue_unit.io_brupdate_b1_mispredict_mask = b1_mispredict_mask;
  mem_issue_unit.io_flush_pipeline = flushed;
  mem_issue_unit.io_ld_miss = io_lsu_ld_miss;

  int_issue_unit.reset = reset;
  int_issue_unit.io_dis_uops_0_valid = dispatcher.io_dis_uops_1_0_valid;
  int_issue_unit.io_dis_uops_0_bits = noPrs3Busy(dispatcher.io_dis_uops_1_0_bits);
  int_issue_unit.io_wakeup_ports = iss_wakeups;
  int_issue_unit.io_spec_ld_wakeup_0_valid = io_lsu_spec_ld_wakeup_0_valid;
  int_issue_unit.io_spec_ld_wakeup_0_bits = io_lsu_spec_ld_wakeup_0_bits;
  int_issue_unit.io_fu_types_0 = alu_exe_unit.io_fu_types & int_fu_types_mask;
  int_issue_unit.io_brupdate_b1_resolve_mask = b1_resolve_mask;
  int_issue_unit.io_brupdate_b1_mispredict_mask = b1_mispredict_mask;
  int_issue_unit.io_flush_pipeline = flushed;
  int_issue_unit.io_ld_miss = io_lsu_ld_miss;

  iregister_read.reset = reset;
  -- (straight from the issue units, not through the `issue` wires: register read's
  -- outputs are one value, and the integer unit's select reads its requests)
  MicroOp mem_issued = mem_issue_unit.io_iss_uops_0;
  MicroOp int_issued = int_issue_unit.io_iss_uops_0;
  iregister_read.io_iss_valids = vec(
    mem_issue_unit.io_iss_valids_0 && !(io_lsu_ld_miss && (mem_issued.iw_p1_poisoned || mem_issued.iw_p2_poisoned)),
    int_issue_unit.io_iss_valids_0 && !(io_lsu_ld_miss && (int_issued.iw_p1_poisoned || int_issued.iw_p2_poisoned)));
  -- register read (RegisterRead_1) has no port for the poison bits
  iregister_read.io_iss_uops = vec(mem_issued & ~MicroOp { iw_p1_poisoned: 1, iw_p2_poisoned: 1 },
                                   int_issued & ~MicroOp { iw_p1_poisoned: 1, iw_p2_poisoned: 1 });
  iregister_read.io_rf_read_ports = iregfile.io;
  iregister_read.io_bypass = vec(
    RRBypass { valid: alu_exe_unit.io_bypass_0_valid, bits_uop_pdst: alu_exe_unit.io_bypass_0_bits_uop_pdst,
               bits_uop_dst_rtype: alu_exe_unit.io_bypass_0_bits_uop_dst_rtype,
               bits_data: alu_exe_unit.io_bypass_0_bits_data[63:0] },
    RRBypass { valid: alu_exe_unit.io_bypass_1_valid, bits_uop_pdst: alu_exe_unit.io_bypass_1_bits_uop_pdst,
               bits_uop_dst_rtype: alu_exe_unit.io_bypass_1_bits_uop_dst_rtype,
               bits_data: alu_exe_unit.io_bypass_1_bits_data[63:0] },
    RRBypass { valid: alu_exe_unit.io_bypass_2_valid, bits_uop_pdst: alu_exe_unit.io_bypass_2_bits_uop_pdst,
               bits_uop_dst_rtype: alu_exe_unit.io_bypass_2_bits_uop_dst_rtype,
               bits_data: alu_exe_unit.io_bypass_2_bits_data[63:0] });
  iregister_read.io_kill = flushed;
  iregister_read.io_brupdate_b1_resolve_mask = b1_resolve_mask;
  iregister_read.io_brupdate_b1_mispredict_mask = b1_mispredict_mask;

  iregfile.reset = reset;
  iregfile.io_read_ports = rr.rf_read_ports;
  iregfile.io_write_ports = vec(
    RFWrite6x64 { valid: ll_int, bits_addr: ll.pdst, bits_data: ll.data },
    -- a CSR instruction writes the old CSR value
    RFWrite6x64 { valid: iresp_int, bits_addr: iresp_uop.pdst,
                  bits_data: iresp_uop.ctrl_csr_cmd != 0 ? csr.io_rw_rdata
                                                         : alu_exe_unit.io_iresp_bits_data[63:0] });

  memExeUnit.clock = clock;
  memExeUnit.reset = reset;
  memExeUnit.io_req_valid = rr.exe_reqs[0].valid;
  memExeUnit.io_req_bits_uop = rr.exe_reqs[0].bits_uop;
  memExeUnit.io_req_bits_rs1_data = {1'b0, rr.exe_reqs[0].bits_rs1_data};
  memExeUnit.io_req_bits_rs2_data = {1'b0, rr.exe_reqs[0].bits_rs2_data};
  memExeUnit.io_brupdate_b1_resolve_mask = b1_resolve_mask;
  memExeUnit.io_brupdate_b1_mispredict_mask = b1_mispredict_mask;
  memExeUnit.io_lsu_io_iresp_valid = io_lsu_exe_0_iresp_valid;
  memExeUnit.io_lsu_io_iresp_bits_uop = io_lsu_exe_0_iresp_bits_uop;
  memExeUnit.io_lsu_io_iresp_bits_data = io_lsu_exe_0_iresp_bits_data;
  memExeUnit.io_lsu_io_fresp_valid = io_lsu_exe_0_fresp_valid;
  memExeUnit.io_lsu_io_fresp_bits_uop = io_lsu_exe_0_fresp_bits_uop;
  memExeUnit.io_lsu_io_fresp_bits_data = io_lsu_exe_0_fresp_bits_data;

  alu_exe_unit.reset = reset;
  alu_exe_unit.io_req_valid = rr.exe_reqs[1].valid;
  alu_exe_unit.io_req_bits_uop = rr.exe_reqs[1].bits_uop;
  alu_exe_unit.io_req_bits_rs1_data = {1'b0, rr.exe_reqs[1].bits_rs1_data};
  alu_exe_unit.io_req_bits_rs2_data = {1'b0, rr.exe_reqs[1].bits_rs2_data};
  alu_exe_unit.io_req_bits_kill = flushed;
  alu_exe_unit.io_ll_fresp_ready = fp_pipeline.io_from_int_ready;
  alu_exe_unit.io_brupdate_b1_resolve_mask = b1_resolve_mask;
  alu_exe_unit.io_brupdate_b1_mispredict_mask = b1_mispredict_mask;
  alu_exe_unit.io_get_ftq_pc_entry_cfi_idx_valid = io_ifu_get_pc_0_entry_cfi_idx_valid;
  alu_exe_unit.io_get_ftq_pc_entry_cfi_idx_bits = io_ifu_get_pc_0_entry_cfi_idx_bits;
  alu_exe_unit.io_get_ftq_pc_entry_start_bank = io_ifu_get_pc_0_entry_start_bank;
  alu_exe_unit.io_get_ftq_pc_pc = io_ifu_get_pc_0_pc;
  alu_exe_unit.io_get_ftq_pc_next_val = io_ifu_get_pc_0_next_val;
  alu_exe_unit.io_get_ftq_pc_next_pc = io_ifu_get_pc_0_next_pc;
  alu_exe_unit.io_fcsr_rm = csr.io_fcsr_rm;

  fp_pipeline.reset = reset;
  fp_pipeline.io_brupdate_b1_resolve_mask = b1_resolve_mask;
  fp_pipeline.io_brupdate_b1_mispredict_mask = b1_mispredict_mask;
  fp_pipeline.io_flush_pipeline = flushed;
  fp_pipeline.io_fcsr_rm = csr.io_fcsr_rm;
  fp_pipeline.io_dis_uops_0_valid = dispatcher.io_dis_uops_2_0_valid;
  fp_pipeline.io_dis_uops_0_bits = dispatcher.io_dis_uops_2_0_bits;
  fp_pipeline.io_ll_wports_0_valid = memExeUnit.io_ll_fresp_valid;
  fp_pipeline.io_ll_wports_0_bits_uop = memExeUnit.io_ll_fresp_bits_uop;
  fp_pipeline.io_ll_wports_0_bits_data = memExeUnit.io_ll_fresp_bits_data;
  fp_pipeline.io_from_int_valid = alu_exe_unit.io_ll_fresp_valid;
  fp_pipeline.io_from_int_bits_uop = alu_exe_unit.io_ll_fresp_bits_uop;
  fp_pipeline.io_from_int_bits = alu_exe_unit.io_ll_fresp_bits;
  fp_pipeline.io_to_sdq_ready = io_lsu_fp_stdata_ready;
  -- the writeback arbiter takes the FP pipeline's request when the LSU's is idle (its
  -- ready for input 1, written out: through the arbiter's `io` the FP pipeline's
  -- output would name its own input, a cycle the front end cannot elaborate)
  fp_pipeline.io_to_int_ready = !memExeUnit.io_ll_iresp_valid;

  -- the integer writebacks of loads (LSU) and of FP-to-integer moves share a port
  MicroOp ll_iresp_uop = memExeUnit.io_ll_iresp_bits_uop;
  ll_wbarb.io_in = vec(
    CoreWbResp { valid: memExeUnit.io_ll_iresp_valid, rob_idx: ll_iresp_uop.rob_idx,
                 pdst: ll_iresp_uop.pdst, is_amo: ll_iresp_uop.is_amo, uses_stq: ll_iresp_uop.uses_stq,
                 dst_rtype: ll_iresp_uop.dst_rtype, data: memExeUnit.io_ll_iresp_bits_data[63:0] },
    CoreWbResp { valid: fp_to_int_valid, rob_idx: fp_to_int_uop.rob_idx,
                 pdst: fp_to_int_uop.pdst, is_amo: fp_to_int_uop.is_amo, uses_stq: fp_to_int_uop.uses_stq,
                 dst_rtype: fp_to_int_uop.dst_rtype, data: fp_to_int_data,
                 predicated: fp_to_int_predicated });
  ll_wbarb.io_out_ready = True;

  rob.reset = reset;
  rob.io_enq_valids_0 = dis_fire;
  rob.io_enq_uops_0 = dis_uop;
  rob.io_enq_partial_stall = dis_stall;
  rob.io_xcpt_fetch_pc = io_ifu_get_pc_0_pc;
  rob.io_brupdate_b1_resolve_mask = b1_resolve_mask;
  rob.io_brupdate_b1_mispredict_mask = b1_mispredict_mask;
  rob.io_brupdate_b2_uop_rob_idx = b2_uop.rob_idx;
  rob.io_brupdate_b2_mispredict = b2_mispredict;
  -- a store's address writeback does not complete it (its data does, through the LSU)
  rob.io_wb_resps = vec(
    RobWbResp { valid: ll.valid && !(ll.uses_stq && !ll.is_amo), bits_uop_pdst: ll.pdst,
                bits_uop_rob_idx: ll.rob_idx, bits_predicated: ll.predicated },
    RobWbResp { valid: iresp_valid && !(iresp_uop.uses_stq && !iresp_uop.is_amo),
                bits_uop_pdst: iresp_uop.pdst, bits_uop_rob_idx: iresp_uop.rob_idx },
    RobWbResp { valid: fp_pipeline.io_wakeups_0_valid,
                bits_uop_pdst: fp_pipeline.io_wakeups_0_bits_uop.pdst,
                bits_uop_rob_idx: fp_pipeline.io_wakeups_0_bits_uop.rob_idx,
                bits_predicated: fp_pipeline.io_wakeups_0_bits.predicated },
    RobWbResp { valid: fp_pipeline.io_wakeups_1_valid,
                bits_uop_pdst: fp_pipeline.io_wakeups_1_bits_uop.pdst,
                bits_uop_rob_idx: fp_pipeline.io_wakeups_1_bits_uop.rob_idx });
  rob.io_lsu_clr_bsy = vec(RobClrBsy { valid: io_lsu_clr_bsy_0_valid, bits: io_lsu_clr_bsy_0_bits },
                           RobClrBsy { valid: io_lsu_clr_bsy_1_valid, bits: io_lsu_clr_bsy_1_bits });
  rob.io_fflags = vec(
    RobFFlags { valid: fp_pipeline.io_wakeups_0_bits.fflags.valid,
                bits_uop_rob_idx: fp_pipeline.io_wakeups_0_bits.fflags.bits.uop.rob_idx,
                bits_flags: fp_pipeline.io_wakeups_0_bits.fflags.bits.flags },
    RobFFlags { valid: fp_pipeline.io_wakeups_1_bits_fflags_valid,
                bits_uop_rob_idx: fp_pipeline.io_wakeups_1_bits_fflags_bits_uop_rob_idx,
                bits_flags: fp_pipeline.io_wakeups_1_bits_fflags_bits_flags });
  rob.io_lxcpt_valid = io_lsu_lxcpt_valid;
  rob.io_lxcpt_bits_uop_br_mask = io_lsu_lxcpt_bits_uop_br_mask;
  rob.io_lxcpt_bits_uop_rob_idx = io_lsu_lxcpt_bits_uop_rob_idx;
  rob.io_lxcpt_bits_cause = io_lsu_lxcpt_bits_cause;
  rob.io_lxcpt_bits_badvaddr = io_lsu_lxcpt_bits_badvaddr;
  rob.io_csr_stall = csr.io_csr_stall;

  csr.clock = clock;
  csr.reset = reset;
  csr.io_ungated_clock = clock;   -- BOOM does not gate the core clock
  csr.io_interrupts_debug = io_interrupts_debug;
  csr.io_interrupts_mtip = io_interrupts_mtip;
  csr.io_interrupts_msip = io_interrupts_msip;
  csr.io_interrupts_meip = io_interrupts_meip;
  csr.io_interrupts_seip = io_interrupts_seip;
  csr.io_hartid = io_hartid;
  -- CSR instructions execute in the ALU and read and write the CSR file at writeback
  csr.io_rw_addr = iresp_uop.csr_addr;
  csr.io_rw_cmd = iresp_uop.ctrl_csr_cmd & {iresp_valid, 2'h3};
  csr.io_rw_wdata = alu_exe_unit.io_iresp_bits_data[63:0];
  csr.io_decode_0_inst = decode_units_0.io_csr_decode_inst;
  csr.io_exception = csr_io_exception_REG;
  csr.io_retire = csr_io_retire_REG;
  csr.io_cause = csr_io_cause_REG;
  csr.io_pc = {io_ifu_get_pc_0_com_pc[39:6], 6'h0} + zeroExtend(csr_io_pc_REG)
              - zeroExtend({csr_io_pc_REG_1, 1'b0});
  -- exceptions that set tval: misaligned / access / page faults and breakpoints
  csr.io_tval = csr_io_exception_REG && (csr_io_cause_REG inside {3, 4, 6, 5, 7, 1, 13, 15, 12})
                ? csr_io_tval_REG : 0;
  csr.io_fcsr_flags_valid = rob.io_commit_fflags_valid;
  csr.io_fcsr_flags_bits = rob.io_commit_fflags_bits;
  csr.io_set_fs_dirty = rob.io_commit_fflags_valid;
  csr.io_counters_0_inc = csr_io_counters_0_inc_REG;
  csr.io_counters_1_inc = csr_io_counters_1_inc_REG;

  -- which FTQ entry's PC the execution unit reads: a flush, a jump, an exception at decode
  ftq_arb.io_in = vec(FtqPcReq { valid: rob.io_flush_valid, bits: rob.io_flush_bits_ftq_idx },
                      FtqPcReq { valid: jmp_pc_req_valid_REG, bits: jmp_pc_req_bits_REG },
                      FtqPcReq { bits: dec_uop.ftq_idx });
  ftq_arb.io_out_ready = True;

  -- ===== outputs =====
  -- to the fetch unit
  method Bool io_ifu_fetchpacket_ready = dec_ready;
  method Bit#(4) io_ifu_get_pc_0_ftq_idx = ftq_arb.io_out.bits;
  method Bit#(4) io_ifu_get_pc_1_ftq_idx = brinfo.uop.ftq_idx;
  method Bool io_ifu_sfence_valid = io_ifu_sfence_REG_valid;
  method Bool io_ifu_sfence_bits_rs1 = io_ifu_sfence_REG_bits_rs1;
  method Bool io_ifu_sfence_bits_rs2 = io_ifu_sfence_REG_bits_rs2;
  method Bit#(39) io_ifu_sfence_bits_addr = io_ifu_sfence_REG_bits_addr;
  method Bit#(4) io_ifu_brupdate_b2_uop_ftq_idx = b2_uop.ftq_idx;
  method Bit#(6) io_ifu_brupdate_b2_uop_pc_lob = b2_uop.pc_lob;
  method Bool io_ifu_brupdate_b2_mispredict = b2_mispredict;
  method Bool io_ifu_brupdate_b2_taken = b2_taken;
  method Bool io_ifu_redirect_flush = redirect_flush;
  method Bool io_ifu_redirect_val = flushed || b2_redirect;
  -- FLUSH_EXCEPT (1) / FLUSH_ERET (3) go to the trap vector, FLUSH_REFETCH (2) to the
  -- instruction, FLUSH_NEXT (4) past it; a mispredict to the branch's target
  method Bit#(40) io_ifu_redirect_pc =
    flushed ? (flush_typ[0] ? (flush_typ == 3 ? evec_REG_1 : csr.io_evec)
                            : flush_typ == 2 ? flush_pc : flush_pc + (flush_is_rvc ? 40'd2 : 40'd4))
    : b2_pc_sel == 0 ? b2_npc
    : b2_cfi_type == 3 ? b2_jalr_target
    : b2_pc + {{19{b2_target_offset[20]}}, b2_target_offset} + {{39{b2_uop.edge_inst}}, 1'b0};
  method Bit#(4) io_ifu_redirect_ftq_idx = flushed ? flush_ftq_idx : b2_uop.ftq_idx;
  method Bit#(64) io_ifu_redirect_ghist_old_history =
    flushed ? 0
    : use_same_ghist ? old_history
    : b2_br_taken ? {old_history[62:0], 1'b1}
    : saw_not_taken ? {old_history[62:0], 1'b0}
    : old_history;
  method Bool io_ifu_redirect_ghist_current_saw_branch_not_taken = flushed || use_same_ghist;
  method Bool io_ifu_redirect_ghist_new_saw_branch_not_taken =
    !flushed && use_same_ghist && io_ifu_get_pc_1_ghist_new_saw_branch_not_taken;
  method Bool io_ifu_redirect_ghist_new_saw_branch_taken =
    !flushed && use_same_ghist && io_ifu_get_pc_1_ghist_new_saw_branch_taken;
  method Bit#(5) io_ifu_redirect_ghist_ras_idx =
    flushed ? io_ifu_get_pc_0_entry_ras_idx
    : use_same_ghist ? io_ifu_get_pc_1_ghist_ras_idx
    : io_ifu_get_pc_1_entry_cfi_is_call && at_cfi ? io_ifu_get_pc_1_ghist_ras_idx + 1
    : io_ifu_get_pc_1_entry_cfi_is_ret && at_cfi ? io_ifu_get_pc_1_ghist_ras_idx - 1
    : io_ifu_get_pc_1_ghist_ras_idx;
  method Bool io_ifu_commit_valid = sys_pc2epc_REG || rob.io_commit_valids_0 || rob.io_com_xcpt_valid;
  method Bit#(16) io_ifu_commit_bits = zeroExtend(sys_pc2epc_REG ? io_ifu_commit_bits_REG
    : rob.io_com_xcpt_valid ? rob.io_com_xcpt_bits_ftq_idx : com_uop.ftq_idx);
  method Bool io_ifu_flush_icache = (rob.io_commit_arch_valids_0 && com_uop.is_fencei)
    || io_ifu_flush_icache_REG;
  -- to the page-table walker
  method Bit#(4) io_ptw_ptbr_mode = csr.io_ptbr_mode;
  method Bit#(44) io_ptw_ptbr_ppn = csr.io_ptbr_ppn;
  method Bool io_ptw_sfence_valid = io_ifu_sfence_REG_valid;
  method Bool io_ptw_sfence_bits_rs1 = io_ifu_sfence_REG_bits_rs1;
  method Bool io_ptw_sfence_bits_rs2 = io_ifu_sfence_REG_bits_rs2;
  method Bit#(39) io_ptw_sfence_bits_addr = io_ifu_sfence_REG_bits_addr;
  method Bool io_ptw_status_debug = csr.io_status_debug;
  method Bit#(2) io_ptw_status_dprv = csr.io_status_dprv;
  method Bit#(2) io_ptw_status_prv = csr.io_status_prv;
  method Bool io_ptw_status_mxr = csr.io_status_mxr;
  method Bool io_ptw_status_sum = csr.io_status_sum;
  method Vector#(8, PMP) io_ptw_pmp = csr.io_pmp
    except {«0_cfg_res», «1_cfg_res», «2_cfg_res», «3_cfg_res», «4_cfg_res», «5_cfg_res», «6_cfg_res», «7_cfg_res»};
  -- to the LSU
  method Bool io_lsu_exe_0_req_valid = memExeUnit.io_lsu_io_req_valid;
  method MicroOp io_lsu_exe_0_req_bits_uop = memExeUnit.io_lsu_io_req_bits_uop
    except {iw_p2_poisoned, iw_p1_poisoned};
  method Bit#(64) io_lsu_exe_0_req_bits_data = memExeUnit.io_lsu_io_req_bits_data;
  method Bit#(40) io_lsu_exe_0_req_bits_addr = memExeUnit.io_lsu_io_req_bits_addr;
  method Bool io_lsu_exe_0_req_bits_mxcpt_valid = memExeUnit.io_lsu_io_req_bits_mxcpt_valid;
  method Bool io_lsu_exe_0_req_bits_sfence_valid = memExeUnit.io_lsu_io_req_bits_sfence_valid;
  method Bool io_lsu_exe_0_req_bits_sfence_bits_rs1 = memExeUnit.io_lsu_io_req_bits_sfence_bits_rs1;
  method Bool io_lsu_exe_0_req_bits_sfence_bits_rs2 = memExeUnit.io_lsu_io_req_bits_sfence_bits_rs2;
  method Bit#(39) io_lsu_exe_0_req_bits_sfence_bits_addr = memExeUnit.io_lsu_io_req_bits_sfence_bits_addr;
  method Bool io_lsu_dis_uops_0_valid = dis_fire;
  method MicroOp io_lsu_dis_uops_0_bits = dis_uop except {ppred_busy, ppred};
  method Bool io_lsu_fp_stdata_valid = fp_to_sdq_valid;
  method Bit#(8) io_lsu_fp_stdata_bits_uop_br_mask = fp_to_sdq_uop.br_mask;
  method Bit#(5) io_lsu_fp_stdata_bits_uop_rob_idx = fp_to_sdq_uop.rob_idx;
  method Bit#(3) io_lsu_fp_stdata_bits_uop_stq_idx = fp_to_sdq_uop.stq_idx;
  method Bit#(64) io_lsu_fp_stdata_bits_data = fp_to_sdq_data;
  method Bool io_lsu_commit_valids_0 = rob.io_commit_valids_0;
  method Bool io_lsu_commit_uops_0_uses_ldq = com_uop.uses_ldq;
  method Bool io_lsu_commit_uops_0_uses_stq = com_uop.uses_stq;
  method Bool io_lsu_commit_load_at_rob_head = rob.io_com_load_is_at_rob_head;
  method Bool io_lsu_fence_dmem = ren_valid && wait_for_empty_pipeline;
  method Bit#(8) io_lsu_brupdate_b1_resolve_mask = b1_resolve_mask;
  method Bit#(8) io_lsu_brupdate_b1_mispredict_mask = b1_mispredict_mask;
  method Bit#(3) io_lsu_brupdate_b2_uop_ldq_idx = b2_uop.ldq_idx;
  method Bit#(3) io_lsu_brupdate_b2_uop_stq_idx = b2_uop.stq_idx;
  method Bool io_lsu_brupdate_b2_mispredict = b2_mispredict;
  method Bit#(5) io_lsu_rob_head_idx = rob.io_rob_head_idx;
  method Bool io_lsu_exception = flushed;

  rule redirect;
    redirect_flush <= redirect_flush_v;
  endrule
  rule dispatch_stall;
    dis_stall <= dis_stall_v;
  endrule
  rule dispatch;
    dis_fire <= ren_valid && !dis_stall;
    dis_uop <= dis_uop_v;
  endrule
  rule decode;
    dec_ready <= dec_ready_v;
    dec_uop_br <= dec_uop_br_v;
  endrule
  rule issue;
    mem_iss_uop <= mem_issue_unit.io_iss_uops_0;
    int_iss_uop <= int_issue_unit.io_iss_uops_0;
    mem_iss_valid <= mem_issue_unit.io_iss_valids_0;
    int_iss_valid <= int_issue_unit.io_iss_valids_0;
  endrule
  rule fp_results;
    fp_to_int_valid <= fp_pipeline.io_to_int_valid;
    fp_to_int_uop <= fp_pipeline.io_to_int_bits_uop;
    fp_to_int_data <= fp_pipeline.io_to_int_bits_data;
    fp_to_int_predicated <= fp_pipeline.io_to_int_bits_predicated;
    fp_to_sdq_valid <= fp_pipeline.io_to_sdq_valid;
    fp_to_sdq_uop <= fp_pipeline.io_to_sdq_bits_uop;
    fp_to_sdq_data <= fp_pipeline.io_to_sdq_bits_data;
  endrule
  rule writeback;
    iresp_uop <= alu_exe_unit.io_iresp_bits_uop;
    iresp_valid <= alu_exe_unit.io_iresp_valid;
    ll <= ll_wbarb.io_out;
  endrule

  rule registers;
    -- branch resolution: b1 (a flush cancels it), then b2
    brinfo <= BrInfo { uop: brUopOf(alu_exe_unit.io_brinfo_uop),
                       valid: alu_exe_unit.io_brinfo_valid && !rob.io_flush_valid,
                       mispredict: alu_exe_unit.io_brinfo_mispredict,
                       taken: alu_exe_unit.io_brinfo_taken,
                       cfi_type: alu_exe_unit.io_brinfo_cfi_type,
                       pc_sel: alu_exe_unit.io_brinfo_pc_sel,
                       target_offset: alu_exe_unit.io_brinfo_target_offset };
    b2_uop <= (brinfo.uop & ~BrUop { br_mask: 8'hff })
              | BrUop { br_mask: brinfo.uop.br_mask & ~b1_resolve_mask };
    b2_mispredict <= brinfo.valid && brinfo.mispredict;
    b2_taken <= brinfo.taken;
    b2_cfi_type <= brinfo.cfi_type;
    b2_pc_sel <= brinfo.pc_sel;
    b2_target_offset <= brinfo.target_offset;
    b2_jalr_target_REG <= alu_exe_unit.io_brinfo_jalr_target;
    b2_jalr_target <= b2_jalr_target_REG;
    -- a flush redirects the front end in the next cycle
    flushed <= rob.io_flush_valid;
    flush_typ <= rob.io_flush_bits_flush_typ;
    evec_REG <= csr.io_evec;
    evec_REG_1 <= evec_REG;
    flush_pc_lob <= rob.io_flush_bits_pc_lob;
    flush_edge_inst <= rob.io_flush_bits_edge_inst;
    flush_is_rvc <= rob.io_flush_bits_is_rvc;
    flush_ftq_idx <= rob.io_flush_bits_ftq_idx;
    io_ifu_sfence_REG_valid <= memExeUnit.io_lsu_io_req_bits_sfence_valid;
    io_ifu_sfence_REG_bits_rs1 <= memExeUnit.io_lsu_io_req_bits_sfence_bits_rs1;
    io_ifu_sfence_REG_bits_rs2 <= memExeUnit.io_lsu_io_req_bits_sfence_bits_rs2;
    io_ifu_sfence_REG_bits_addr <= memExeUnit.io_lsu_io_req_bits_sfence_bits_addr;
    -- a JALR decoded in debug mode flushes the instruction cache
    io_ifu_flush_icache_REG <= dec_valid && dec_uop.is_jalr && csr.io_status_debug;
    -- decode: the packet's instruction is done once it fired, until the packet leaves
    dec_finished_mask <= reset ? False
      : !(dec_ready || redirect_flush) && (dec_ready || dec_finished_mask);
    jmp_pc_req_valid_REG <= int_iss_valid && int_iss_uop.fu_code == 10'h2;   -- FU_JMP
    jmp_pc_req_bits_REG <= int_iss_uop.ftq_idx;
    sys_pc2epc_REG <= dis_fire && ren_uop.is_sys_pc2epc;
    io_ifu_commit_bits_REG <= ren_uop.ftq_idx;
    saturating_loads_counter <= reset || !loads_saturating ? 0 : saturating_loads_counter + 1;
    pause_mem_REG <= loads_saturating;
    -- the divider is busy for the cycle after a divide issues (FU_DIV, bit 4)
    int_fu_types_mask <= {5'h1f, !(int_iss_valid && int_iss_uop.fu_code[4]), 4'hf};
    -- the CSR file sees commits and exceptions a cycle late
    csr_io_retire_REG <= rob.io_commit_arch_valids_0;
    csr_io_exception_REG <= rob.io_com_xcpt_valid;
    csr_io_pc_REG <= rob.io_com_xcpt_bits_pc_lob;
    csr_io_pc_REG_1 <= rob.io_com_xcpt_bits_edge_inst;
    csr_io_cause_REG <= rob.io_com_xcpt_bits_cause;
    csr_io_tval_REG <= tval;
    csr_io_counters_0_inc_REG <= counterInc(csr.io_counters_0_eventSel);
    csr_io_counters_1_inc_REG <= counterInc(csr.io_counters_1_eventSel);
  endrule

  schedule
    -- children whose outputs are wires computed by rules
    rob.reads ≫
    redirect ≫ dispatch_stall ≫ dispatch ≫ decode ≫
    mem_issue_unit.select ≫ mem_issue_unit.collapse ≫
    int_issue_unit.select ≫ int_issue_unit.collapse ≫
    issue ≫
    alu_exe_unit.alu.operands ≫ alu_exe_unit.alu.alu.operands ≫ alu_exe_unit.alu.alu.add ≫
    alu_exe_unit.alu.alu.shiftIn ≫ alu_exe_unit.alu.alu.shift ≫ alu_exe_unit.alu.alu.result ≫
    fp_pipeline.fp_issue_unit.select ≫
    fp_pipeline.fp_issue_unit.collapse ≫
    fp_pipeline.fpu_exe_unit.fpu.fpu.dfma.fma.preMul.schedule ≫
    fp_pipeline.fpu_exe_unit.fpu.fpu.dfma.fma.postMul.schedule ≫
    fp_pipeline.fpu_exe_unit.fpu.fpu.dfma.fma.round.schedule ≫
    fp_pipeline.fpu_exe_unit.fpu.fpu.sfma.fma.preMul.schedule ≫
    fp_pipeline.fpu_exe_unit.fpu.fpu.sfma.fma.postMul.schedule ≫
    fp_pipeline.fpu_exe_unit.fpu.fpu.sfma.fma.round.schedule ≫
    fp_pipeline.fpu_exe_unit.fpu.fpu.fpiu.conv.schedule ≫
    fp_pipeline.fpu_exe_unit.fpu.fpu.fpiu.narrow.schedule ≫
    fp_pipeline.fpu_exe_unit.fpu.fpu.fpiu.results ≫
    fp_pipeline.fpu_exe_unit.fpu.fpu.fpmu.narrower.schedule ≫
    fp_pipeline.fpu_exe_unit.fdiv.divsqrt.ds.divSqrtRecF64ToRaw.handshake ≫
    fp_pipeline.fpu_exe_unit.fdiv.divsqrt.ds.divSqrtRecF64ToRaw.handshakePB ≫
    fp_pipeline.fpu_exe_unit.fdiv.divsqrt.ds.divSqrtRecF64ToRaw.handshakePA ≫
    fp_pipeline.fpu_exe_unit.fdiv.divsqrt.ds.divSqrtRecF64ToRaw.accept ≫
    fp_pipeline.fpu_exe_unit.fdiv.divsqrt.ds.divSqrtRecF64ToRaw.mulAdd9C ≫
    fp_pipeline.fpu_exe_unit.fdiv.divsqrt.ds.divSqrtRecF64ToRaw.mulAdd9 ≫
    fp_pipeline.fpu_exe_unit.fdiv.divsqrt.ds.divSqrtRecF64ToRaw.complSigT ≫
    fp_pipeline.fpu_exe_unit.fdiv.divsqrt.ds.roundRawFNToRecFN.schedule ≫
    fp_pipeline.fpu_exe_unit.fdiv.in1_upconvert_s2d.schedule ≫
    fp_pipeline.fpu_exe_unit.fdiv.in2_upconvert_s2d.schedule ≫
    fp_pipeline.fpu_exe_unit.fdiv.downvert_d2s.schedule ≫
    fp_pipeline.ll_recode.recD.normalize ≫
    fp_pipeline.ll_recode.recS.normalize ≫
    fp_results ≫
    writeback ≫
    interfaces ≫
    -- every child's register updates, and the core's
    (
     (alu_exe_unit.alu.advance ∥ alu_exe_unit.imul.schedule ∥ alu_exe_unit.div.schedule ∥
      alu_exe_unit.ifpu.schedule ∥ alu_exe_unit.queue.schedule) ∥
     dec_brmask_logic.schedule ∥
     rename_stage.schedule ∥
     fp_rename_stage.schedule ∥
     (mem_issue_unit.dispatch_ready ≫ mem_issue_unit.slots.schedule) ∥
     (int_issue_unit.dispatch_ready ≫ int_issue_unit.slots.schedule) ∥
     iregfile.schedule ∥
     iregister_read.schedule ∥
     (rob.flags ∥ rob.entries ∥ rob.pointers ∥ rob.exceptions) ∥
     csr.schedule ∥
     (fp_pipeline.fp_issue_unit.dispatch_ready ≫
      fp_pipeline.fp_issue_unit.slots.shift ≫
      (fp_pipeline.fpu_exe_unit.fpu.fpu.dfma.fma.multiplyAdd ∥
       fp_pipeline.fpu_exe_unit.fpu.fpu.dfma.fma.normalize ∥
       fp_pipeline.fpu_exe_unit.fpu.fpu.dfma.fma.advance ∥
       fp_pipeline.fpu_exe_unit.fpu.fpu.dfma.capture ∥
       fp_pipeline.fpu_exe_unit.fpu.fpu.dfma.result ∥
       fp_pipeline.fpu_exe_unit.fpu.fpu.dfma.advance ∥
       fp_pipeline.fpu_exe_unit.fpu.fpu.sfma.fma.multiplyAdd ∥
       fp_pipeline.fpu_exe_unit.fpu.fpu.sfma.fma.normalize ∥
       fp_pipeline.fpu_exe_unit.fpu.fpu.sfma.fma.advance ∥
       fp_pipeline.fpu_exe_unit.fpu.fpu.sfma.capture ∥
       fp_pipeline.fpu_exe_unit.fpu.fpu.sfma.result ∥
       fp_pipeline.fpu_exe_unit.fpu.fpu.sfma.advance ∥
       fp_pipeline.fpu_exe_unit.fpu.fpu.fpiu.capture ∥
       fp_pipeline.fpu_exe_unit.fpu.fpu.fpmu.capture ∥
       fp_pipeline.fpu_exe_unit.fpu.fpu.fpmu.results ∥
       fp_pipeline.fpu_exe_unit.fpu.fpu.fpmu.advance ∥
       fp_pipeline.fpu_exe_unit.fpu.fpu.pad ∥
       fp_pipeline.fpu_exe_unit.fpu.pipeline ∥
       fp_pipeline.fpu_exe_unit.fdiv.divsqrt.ds.divSqrtRecF64ToRaw.counters ∥
       fp_pipeline.fpu_exe_unit.fdiv.divsqrt.ds.divSqrtRecF64ToRaw.stagePA ∥
       fp_pipeline.fpu_exe_unit.fdiv.divsqrt.ds.divSqrtRecF64ToRaw.stagePB ∥
       fp_pipeline.fpu_exe_unit.fdiv.divsqrt.ds.divSqrtRecF64ToRaw.stagePC ∥
       fp_pipeline.fpu_exe_unit.fdiv.divsqrt.ds.divSqrtRecF64ToRaw.approximate ∥
       fp_pipeline.fpu_exe_unit.fdiv.divsqrt.ds.divSqrtRecF64ToRaw.refine ∥
       fp_pipeline.fpu_exe_unit.fdiv.divsqrt.mul.s0 ∥
       fp_pipeline.fpu_exe_unit.fdiv.divsqrt.mul.s1 ∥
       fp_pipeline.fpu_exe_unit.fdiv.divsqrt.mul.s2 ∥
       fp_pipeline.fpu_exe_unit.fdiv.divsqrt.mul.advance ∥
       fp_pipeline.fpu_exe_unit.fdiv.buffer ∥
       fp_pipeline.fpu_exe_unit.fdiv.compute ∥
       fp_pipeline.fpu_exe_unit.fdiv.respond ∥
       fp_pipeline.fpu_exe_unit.queue.update ∥
       fp_pipeline.fpu_exe_unit.queue.pointers ∥
       fp_pipeline.fpu_exe_unit.fp_sdq.update ∥
       fp_pipeline.fpu_exe_unit.fp_sdq.pointers ∥
       fp_pipeline.fp_issue_unit.slots.update ∥
       fp_pipeline.fregister_read.advance ∥
       fp_pipeline.fregfile.latch ∥
       fp_pipeline.fregfile.st.write ∥
       fp_pipeline.registers) ≫
      fp_pipeline.fpu_exe_unit.fpu.fpu.dfma.fma.clear ≫
      fp_pipeline.fpu_exe_unit.fpu.fpu.dfma.clear ≫
      fp_pipeline.fpu_exe_unit.fpu.fpu.sfma.fma.clear ≫
      fp_pipeline.fpu_exe_unit.fpu.fpu.sfma.clear ≫
      fp_pipeline.fpu_exe_unit.fpu.fpu.fpmu.clear ≫
      fp_pipeline.fpu_exe_unit.fpu.fpu.clear ≫
      fp_pipeline.fpu_exe_unit.fpu.clear ≫
      fp_pipeline.fpu_exe_unit.fdiv.divsqrt.ds.divSqrtRecF64ToRaw.clear ≫
      fp_pipeline.fpu_exe_unit.fdiv.clear ≫
      fp_pipeline.fp_issue_unit.slots.reset_slots ≫
      fp_pipeline.fregister_read.reset_valids) ∥
     registers);
endmodule

end Examples.Boom
