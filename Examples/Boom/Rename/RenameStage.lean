-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.MicroOp
import Examples.Boom.Rename.MapTable
import Examples.Boom.Rename.FreeList
import Examples.Boom.Rename.BusyTable
open XBlue

/-
  BOOM's `RenameStage` (rename-stage.scala), one wide: the decoded uop is
  latched in `r_uop` (rename 1, which reads the map table) and leaves in
  rename 2, where it takes a physical destination from the free list and
  reads the busy table. A destination allocated in rename 2 bypasses to the
  sources of the uop behind it. Commits free stale registers; a rollback
  walks the ROB back, restoring each logical register's old mapping.

  One generic module, `mkRenameStage#(rtype, numPregs, numWbPorts,
  zeroFixed)`; the floating-point stage (`RenameStage_1`) is the same
  hardware, of which firtool kept only the physical-register fields.
-/
namespace Examples.Boom.Rename

-- a writeback that wakes up the busy table
xblue typedef struct { Bit#(2) bits_uop_dst_rtype; Bit#(6) bits_uop_pdst; Bool valid; } RenameWakeup;

xblue module mkRenameStage#(Integer rtype, Integer numPregs, Integer numWbPorts, Integer zeroFixed);
  input Bool reset;
  input Bool io_kill;
  input Bool io_dec_fire_0;
  -- decode does not fill in the fields that rename and later stages produce
  input MicroOp io_dec_uops_0 except {
    debug_tsrc, xcpt_ma_if, ldst_is_rs1, stale_pdst, ppred_busy, prs3_busy, prs2_busy,
    prs1_busy, ppred, prs3, prs2, prs1, pdst, rxq_idx, stq_idx, ldq_idx, rob_idx, csr_addr,
    iw_p2_poisoned, iw_p1_poisoned, iw_state, ctrl_is_std, ctrl_is_sta, ctrl_is_load,
    ctrl_csr_cmd, ctrl_fcn_dw, ctrl_op_fcn, ctrl_imm_sel, ctrl_op2_sel, ctrl_op1_sel,
    ctrl_br_type};
  input Bit#(8) io_brupdate_b1_resolve_mask;
  input Bit#(3) io_brupdate_b2_uop_br_tag;
  input Bool    io_brupdate_b2_mispredict;
  input Bool    io_dis_fire_0;
  input Bool    io_dis_ready;
  input Vector#(numWbPorts, RenameWakeup) io_wakeups;
  input Bool    io_com_valids_0;
  input MicroOp io_com_uops_0 except {
    debug_tsrc, debug_fsrc, bp_xcpt_if, bp_debug_if, xcpt_ma_if, xcpt_ae_if, xcpt_pf_if,
    fp_single, fp_val, frs3_en, lrs2_rtype, lrs1_rtype, lrs3, lrs2, lrs1, ldst_is_rs1,
    flush_on_commit, is_unique, is_sys_pc2epc, uses_stq, uses_ldq, is_amo, is_fencei,
    is_fence, mem_signed, mem_size, mem_cmd, bypassable, exc_cause, exception, ppred_busy,
    prs3_busy, prs2_busy, prs1_busy, ppred, prs3, prs2, prs1, rxq_idx, stq_idx, ldq_idx,
    rob_idx, csr_addr, imm_packed, taken, pc_lob, edge_inst, ftq_idx, br_tag, br_mask, is_sfb,
    is_jal, is_jalr, is_br, iw_p2_poisoned, iw_p1_poisoned, iw_state, ctrl_is_std,
    ctrl_is_sta, ctrl_is_load, ctrl_csr_cmd, ctrl_fcn_dw, ctrl_op_fcn, ctrl_imm_sel,
    ctrl_op2_sel, ctrl_op1_sel, ctrl_br_type, fu_code, iq_type, debug_pc, is_rvc,
    debug_inst, inst, uopc};
  input Bool    io_rbk_valids_0;
  input Bool    io_rollback;
  input Bool    io_debug_rob_empty;

  Reg#(Bool)    r_valid <- mkReg(0);
  Reg#(MicroOp) r_uop   <- mkRegU;
  -- the fields rename fills in
  Reg#(Bit#(8)) r_br_mask    <- mkRegU;
  Reg#(Bit#(6)) r_prs1       <- mkRegU;
  Reg#(Bit#(6)) r_prs2       <- mkRegU;
  Reg#(Bit#(6)) r_prs3       <- mkRegU;
  Reg#(Bit#(6)) r_stale_pdst <- mkRegU;

  RenameMapTable maptable <- mkRenameMapTable(32, zeroFixed, 8);
  RenameFreeList freelist <- mkRenameFreeList(numPregs, 8);
  RenameBusyTable busytable <- mkRenameBusyTable(numPregs, numWbPorts);

  -- rename 1 holds its uop while dispatch is not ready
  -- the register file this stage renames (RT_FIX 0, RT_FLT 1)
  Bit#(2) regType = rtype;
  Bool stall = io_kill || !io_dis_ready;
  Bool allocReq = r_uop.ldst_val && r_uop.dst_rtype == rtype && io_dis_fire_0;
  Bool brTagValid = io_dis_fire_0 && ((r_uop.is_br && !r_uop.is_sfb) || r_uop.is_jalr);
  Bool rbkValid = io_com_uops_0.ldst_val && io_com_uops_0.dst_rtype == rtype && io_rbk_valids_0;
  Bool comFree = io_com_uops_0.ldst_val && io_com_uops_0.dst_rtype == rtype && io_com_valids_0;
  -- the new physical destination (x0 keeps register 0 in the integer file)
  Bit#(6) pdst = zeroFixed == 1 ? (r_uop.ldst != 0 ? freelist.io_alloc_pregs_0_bits : 0)
                                : freelist.io_alloc_pregs_0_bits;
  function Bit#(6) pdstOf(RenameWakeup w) = w.bits_uop_pdst;
  function Bool    validOf(RenameWakeup w) = w.valid;
  function Bit#(6) wakeupPdst(Integer i) = pdstOf(io_wakeups[i]);
  function Bool    wakeupValid(Integer i) = validOf(io_wakeups[i]);
  function Bit#(TMul#(numWbPorts, 6)) wakeupPdsts(Integer i) =
    i == numWbPorts ? 0
      : ((zeroExtend(wakeupPdst(i)) : Bit#(TMul#(numWbPorts, 6))) << (6 * i)) | wakeupPdsts(i + 1);
  function Bit#(numWbPorts) wakeupValids(Integer i) =
    i == numWbPorts ? 0
      : ((zeroExtend(wakeupValid(i)) : Bit#(numWbPorts)) << i) | wakeupValids(i + 1);

  maptable.reset = reset;
  maptable.io_map_reqs_0_lrs1 = io_dec_uops_0.lrs1;
  maptable.io_map_reqs_0_lrs2 = io_dec_uops_0.lrs2;
  maptable.io_map_reqs_0_lrs3 = io_dec_uops_0.lrs3;
  maptable.io_map_reqs_0_ldst = io_dec_uops_0.ldst;
  maptable.io_remap_reqs_0_ldst = io_rollback ? io_com_uops_0.ldst : r_uop.ldst;
  maptable.io_remap_reqs_0_pdst = io_rollback ? io_com_uops_0.stale_pdst : pdst;
  maptable.io_remap_reqs_0_valid = allocReq || rbkValid;
  maptable.io_ren_br_tags_0_valid = brTagValid;
  maptable.io_ren_br_tags_0_bits = r_uop.br_tag;
  maptable.io_brupdate_b2_uop_br_tag = io_brupdate_b2_uop_br_tag;
  maptable.io_brupdate_b2_mispredict = io_brupdate_b2_mispredict;
  maptable.io_rollback = io_rollback;

  freelist.reset = reset;
  freelist.io_reqs_0 = allocReq;
  freelist.io_dealloc_pregs_0_valid = comFree || rbkValid;
  freelist.io_dealloc_pregs_0_bits = io_rollback ? io_com_uops_0.pdst : io_com_uops_0.stale_pdst;
  freelist.io_ren_br_tags_0_valid = brTagValid;
  freelist.io_ren_br_tags_0_bits = r_uop.br_tag;
  freelist.io_brupdate_b2_uop_br_tag = io_brupdate_b2_uop_br_tag;
  freelist.io_brupdate_b2_mispredict = io_brupdate_b2_mispredict;
  freelist.io_debug_pipeline_empty = io_debug_rob_empty;

  busytable.reset = reset;
  busytable.io_ren_uops_0_pdst = pdst;
  busytable.io_ren_uops_0_prs1 = r_prs1;
  busytable.io_ren_uops_0_prs2 = r_prs2;
  busytable.io_ren_uops_0_prs3 = r_prs3;
  busytable.io_rebusy_reqs_0 = allocReq;
  busytable.io_wb_pdsts = wakeupPdsts(0);
  busytable.io_wb_valids = wakeupValids(0);

  method Bool io_ren_stalls_0 = r_uop.dst_rtype == regType && !freelist.io_alloc_pregs_0_valid;
  method Bool io_ren2_mask_0 = r_valid;
  Bool prs1Busy = r_uop.lrs1_rtype == regType && busytable.io_busy_resps_0_prs1_busy;
  Bool prs2Busy = r_uop.lrs2_rtype == regType && busytable.io_busy_resps_0_prs2_busy;
  Bool prs3Busy = r_uop.frs3_en && busytable.io_busy_resps_0_prs3_busy;
  -- r_uop with the fields rename fills in; no predicate, queue or ROB slot yet
  -- (a value, not `with`, so that a parent can instantiate this module)
  MicroOp ren2Uop =
    (r_uop & ~MicroOp { pdst: 6'h3f, prs1: 6'h3f, prs2: 6'h3f, prs3: 6'h3f, stale_pdst: 6'h3f,
                        br_mask: 8'hff, prs1_busy: 1, prs2_busy: 1, prs3_busy: 1,
                        ppred_busy: 1, ppred: 4'hf, stq_idx: 3'h7, ldq_idx: 3'h7, rob_idx: 5'h1f })
    | MicroOp { pdst: pdst, prs1: r_prs1, prs2: r_prs2, prs3: r_prs3, stale_pdst: r_stale_pdst,
                br_mask: r_br_mask & ~io_brupdate_b1_resolve_mask,
                prs1_busy: prs1Busy, prs2_busy: prs2Busy, prs3_busy: prs3Busy };
  method MicroOp io_ren2_uops_0 = ren2Uop except {ppred_busy, ppred, stq_idx, ldq_idx, rob_idx};

  -- a source that names the register allocated in rename 2 takes its new mapping
  function Bit#(6) source(Bit#(6) held, Bit#(6) lreg, Bit#(6) mapped) =
    allocReq && r_uop.ldst == lreg ? pdst : (stall ? held : mapped);

  rule rename1;
    r_valid <= !reset && !io_kill && (io_dis_ready ? io_dec_fire_0 : r_valid && !io_dis_fire_0);
    let next = stall ? r_uop : io_dec_uops_0;
    if (!stall) r_uop <= io_dec_uops_0;
    r_br_mask <= (stall ? r_br_mask : io_dec_uops_0.br_mask) & ~io_brupdate_b1_resolve_mask;
    r_prs1 <= source(r_prs1, next.lrs1, maptable.io_map_resps_0_prs1);
    r_prs2 <= source(r_prs2, next.lrs2, maptable.io_map_resps_0_prs2);
    r_prs3 <= source(r_prs3, next.lrs3, maptable.io_map_resps_0_prs3);
    r_stale_pdst <= source(r_stale_pdst, next.ldst, maptable.io_map_resps_0_stale_pdst);
  endrule

  schedule rename1 ∥ maptable.schedule ∥ freelist.schedule ∥ busytable.schedule;
endmodule

xblue module mkRenameStage = RenameStage mkRenameStage(0, 52, 3, 1)
  except {io_ren2_uops_0_prs3, io_ren2_uops_0_prs3_busy};
-- firtool kept only the physical-register fields of the floating-point stage
xblue module mkRenameStage_1 = RenameStage mkRenameStage(1, 48, 2, 0) except {
    io_dec_fire_0, io_ren2_mask_0, io_brupdate_b1_resolve_mask,
    io_dec_uops_0_debug_fsrc, io_dec_uops_0_bp_xcpt_if, io_dec_uops_0_bp_debug_if,
    io_dec_uops_0_xcpt_ae_if, io_dec_uops_0_xcpt_pf_if, io_dec_uops_0_fp_single,
    io_dec_uops_0_fp_val, io_dec_uops_0_flush_on_commit, io_dec_uops_0_is_unique,
    io_dec_uops_0_is_sys_pc2epc, io_dec_uops_0_uses_stq, io_dec_uops_0_uses_ldq,
    io_dec_uops_0_is_amo, io_dec_uops_0_is_fencei, io_dec_uops_0_is_fence,
    io_dec_uops_0_mem_signed, io_dec_uops_0_mem_size, io_dec_uops_0_mem_cmd,
    io_dec_uops_0_bypassable, io_dec_uops_0_exc_cause, io_dec_uops_0_exception,
    io_dec_uops_0_imm_packed, io_dec_uops_0_taken, io_dec_uops_0_pc_lob,
    io_dec_uops_0_edge_inst, io_dec_uops_0_ftq_idx, io_dec_uops_0_br_mask, io_dec_uops_0_is_jal,
    io_dec_uops_0_fu_code, io_dec_uops_0_iq_type, io_dec_uops_0_debug_pc, io_dec_uops_0_is_rvc,
    io_dec_uops_0_debug_inst, io_dec_uops_0_inst, io_dec_uops_0_uopc, io_ren2_uops_0_debug_tsrc,
    io_ren2_uops_0_debug_fsrc, io_ren2_uops_0_bp_xcpt_if, io_ren2_uops_0_bp_debug_if,
    io_ren2_uops_0_xcpt_ma_if, io_ren2_uops_0_xcpt_ae_if, io_ren2_uops_0_xcpt_pf_if,
    io_ren2_uops_0_fp_single, io_ren2_uops_0_fp_val, io_ren2_uops_0_frs3_en,
    io_ren2_uops_0_lrs2_rtype, io_ren2_uops_0_lrs1_rtype, io_ren2_uops_0_dst_rtype,
    io_ren2_uops_0_ldst_val, io_ren2_uops_0_lrs3, io_ren2_uops_0_lrs2, io_ren2_uops_0_lrs1,
    io_ren2_uops_0_ldst, io_ren2_uops_0_ldst_is_rs1, io_ren2_uops_0_flush_on_commit,
    io_ren2_uops_0_is_unique, io_ren2_uops_0_is_sys_pc2epc, io_ren2_uops_0_uses_stq,
    io_ren2_uops_0_uses_ldq, io_ren2_uops_0_is_amo, io_ren2_uops_0_is_fencei,
    io_ren2_uops_0_is_fence, io_ren2_uops_0_mem_signed, io_ren2_uops_0_mem_size,
    io_ren2_uops_0_mem_cmd, io_ren2_uops_0_bypassable, io_ren2_uops_0_exc_cause,
    io_ren2_uops_0_exception, io_ren2_uops_0_rxq_idx, io_ren2_uops_0_csr_addr,
    io_ren2_uops_0_imm_packed, io_ren2_uops_0_taken, io_ren2_uops_0_pc_lob,
    io_ren2_uops_0_edge_inst, io_ren2_uops_0_ftq_idx, io_ren2_uops_0_br_tag,
    io_ren2_uops_0_br_mask, io_ren2_uops_0_is_sfb, io_ren2_uops_0_is_jal,
    io_ren2_uops_0_is_jalr, io_ren2_uops_0_is_br, io_ren2_uops_0_iw_p2_poisoned,
    io_ren2_uops_0_iw_p1_poisoned, io_ren2_uops_0_iw_state, io_ren2_uops_0_ctrl_is_std,
    io_ren2_uops_0_ctrl_is_sta, io_ren2_uops_0_ctrl_is_load, io_ren2_uops_0_ctrl_csr_cmd,
    io_ren2_uops_0_ctrl_fcn_dw, io_ren2_uops_0_ctrl_op_fcn, io_ren2_uops_0_ctrl_imm_sel,
    io_ren2_uops_0_ctrl_op2_sel, io_ren2_uops_0_ctrl_op1_sel, io_ren2_uops_0_ctrl_br_type,
    io_ren2_uops_0_fu_code, io_ren2_uops_0_iq_type, io_ren2_uops_0_debug_pc,
    io_ren2_uops_0_is_rvc, io_ren2_uops_0_debug_inst, io_ren2_uops_0_inst, io_ren2_uops_0_uopc};

end Examples.Boom.Rename
