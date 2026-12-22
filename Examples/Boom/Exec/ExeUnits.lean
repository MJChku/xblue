-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.Exec.ALUUnit
import Examples.Boom.Exec.MulDiv
import Examples.Boom.Exec.IntToFP
import Examples.Boom.Exec.KillableQueue
open XBlue

/-
  BOOM's `ALUExeUnit` with ALU, multiplier, divider and int-to-FP units
  (`ALUExeUnit_1`, execution-unit.scala):

  * One request goes to the unit its functional-unit code names (ALU, jump
    or CSR → ALU; MUL; DIV; I2F).
  * Integer write-back: the ALU, then the multiplier, then the divider (the
    divider waits while either of the others answers).
  * The int-to-FP results queue in a flow-through `BranchKillableQueue` of
    5 entries for the FP register file's long-latency port; the unit stops
    accepting I2F work while the queue holds anything.
  * `io_fu_types` advertises what can issue: ALU, jump, CSR and MUL always,
    DIV unless busy, I2F when the queue is empty.
-/

namespace Examples.Boom.Exec
open Examples.Boom.FPU
-- Nested instances retain hardware names such as fpu.fpu and alu.alu.
set_option linter.dupNamespace false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

xblue module mkALUExeUnit_1;
  input Bool     reset;
  input Bool     io_req_valid;
  input MicroOp  io_req_bits_uop except {iw_p2_poisoned, iw_p1_poisoned};
  input Bit#(65) io_req_bits_rs1_data;
  input Bit#(65) io_req_bits_rs2_data;
  input Bool     io_req_bits_kill;
  input Bool     io_ll_fresp_ready;
  input Bit#(8)  io_brupdate_b1_resolve_mask;
  input Bit#(8)  io_brupdate_b1_mispredict_mask;
  input Bool     io_get_ftq_pc_entry_cfi_idx_valid;
  input Bit#(2)  io_get_ftq_pc_entry_cfi_idx_bits;
  input Bool     io_get_ftq_pc_entry_start_bank;
  input Bit#(40) io_get_ftq_pc_pc;
  input Bool     io_get_ftq_pc_next_val;
  input Bit#(40) io_get_ftq_pc_next_pc;
  input Bit#(3)  io_fcsr_rm;

  MicroOp uop = io_req_bits_uop;
  Bit#(10) fu = uop.fu_code;   -- FU_ALU 1, FU_JMP 2, FU_MEM 4, FU_MUL 8, FU_DIV 16, FU_CSR 32, FU_I2F 256

  ALUUnit alu <- mkALUUnit;
  alu.reset = reset;
  -- uopROCC (0x6c) is not the ALU's
  alu.io_req_valid = io_req_valid && (fu == 1 || fu == 2 || (fu == 10'h20 && uop.uopc != 7'h6c));
  alu.io_req_bits_uop = uop;
  alu.io_req_bits_rs1_data = io_req_bits_rs1_data[63:0];
  alu.io_req_bits_rs2_data = io_req_bits_rs2_data[63:0];
  alu.io_req_bits_kill = io_req_bits_kill;
  alu.io_brupdate_b1_resolve_mask = io_brupdate_b1_resolve_mask;
  alu.io_brupdate_b1_mispredict_mask = io_brupdate_b1_mispredict_mask;
  alu.io_get_ftq_pc_entry_cfi_idx_valid = io_get_ftq_pc_entry_cfi_idx_valid;
  alu.io_get_ftq_pc_entry_cfi_idx_bits = io_get_ftq_pc_entry_cfi_idx_bits;
  alu.io_get_ftq_pc_entry_start_bank = io_get_ftq_pc_entry_start_bank;
  alu.io_get_ftq_pc_pc = io_get_ftq_pc_pc;
  alu.io_get_ftq_pc_next_val = io_get_ftq_pc_next_val;
  alu.io_get_ftq_pc_next_pc = io_get_ftq_pc_next_pc;

  PipelinedMulUnit imul <- mkPipelinedMulUnit;
  imul.reset = reset;
  imul.io_req_valid = io_req_valid && fu[3];
  imul.io_req_bits_uop = uop;
  imul.io_req_bits_rs1_data = io_req_bits_rs1_data[63:0];
  imul.io_req_bits_rs2_data = io_req_bits_rs2_data[63:0];
  imul.io_req_bits_kill = io_req_bits_kill;
  imul.io_brupdate_b1_resolve_mask = io_brupdate_b1_resolve_mask;
  imul.io_brupdate_b1_mispredict_mask = io_brupdate_b1_mispredict_mask;

  -- the divider answers only when the pipelined units do not
  Bool pipesAnswer = alu.io_resp_valid || imul.io_resp_valid;
  DivUnit div <- mkDivUnit;
  div.reset = reset;
  div.io_req_valid = io_req_valid && fu[4];
  div.io_req_bits_uop = uop;
  div.io_req_bits_rs1_data = io_req_bits_rs1_data[63:0];
  div.io_req_bits_rs2_data = io_req_bits_rs2_data[63:0];
  div.io_req_bits_kill = io_req_bits_kill;
  div.io_resp_ready = !pipesAnswer;
  div.io_brupdate_b1_resolve_mask = io_brupdate_b1_resolve_mask;
  div.io_brupdate_b1_mispredict_mask = io_brupdate_b1_mispredict_mask;
  Bool div_busy = !div.io_req_ready || (io_req_valid && fu[4]);

  IntToFPUnit ifpu <- mkIntToFPUnit;
  ifpu.reset = reset;
  ifpu.io_req_valid = io_req_valid && fu[8];
  ifpu.io_req_bits_uop = uop;
  ifpu.io_req_bits_rs1_data = io_req_bits_rs1_data;
  ifpu.io_req_bits_kill = io_req_bits_kill;
  ifpu.io_brupdate_b1_resolve_mask = io_brupdate_b1_resolve_mask;
  ifpu.io_brupdate_b1_mispredict_mask = io_brupdate_b1_mispredict_mask;
  ifpu.io_fcsr_rm = io_fcsr_rm;

  BranchKillableQueue#(ExeUnitResult#(65)) queue <- mkBranchKillableQueue(5, 1, 0);
  queue.reset = reset;
  queue.io_enq_valid = ifpu.io_resp_valid;
  queue.io_enq_bits_uop = ifpu.io_resp_bits_uop;
  queue.io_enq_bits = {ifpu.io_resp_bits_fflags_bits_flags, ifpu.io_resp_bits_fflags_bits_uop,
                       ifpu.io_resp_bits_fflags_valid, 1'b0, ifpu.io_resp_bits_data};
  queue.io_deq_ready = io_ll_fresp_ready;
  queue.io_brupdate_b1_resolve_mask = io_brupdate_b1_resolve_mask;
  queue.io_brupdate_b1_mispredict_mask = io_brupdate_b1_mispredict_mask;
  queue.io_flush = io_req_bits_kill;

  -- integer write-back: ALU, else multiplier, else divider
  MicroOp iresp_uop = alu.io_resp_valid ? alu.io_resp_bits_uop
                    : imul.io_resp_valid ? imul.io_resp_bits_uop : div.io_resp_bits_uop;
  Bit#(64) iresp_data = alu.io_resp_valid ? alu.io_resp_bits_data
                      : imul.io_resp_valid ? imul.io_resp_bits_data : div.io_resp_bits_data;

  method Bit#(10) io_fu_types = {1'b0, queue.io_empty, 3'b001, !div_busy, 4'hb};
  method Bool     io_iresp_valid = pipesAnswer || div.io_resp_valid;
  method MicroOp  io_iresp_bits_uop = MicroOp {
    ctrl_csr_cmd: alu.io_resp_bits_uop.ctrl_csr_cmd, csr_addr: alu.io_resp_bits_uop.imm_packed[19:8],
    rob_idx: iresp_uop.rob_idx, pdst: iresp_uop.pdst, bypassable: iresp_uop.bypassable,
    is_amo: iresp_uop.is_amo, uses_stq: iresp_uop.uses_stq, dst_rtype: iresp_uop.dst_rtype } except {
    debug_tsrc, debug_fsrc, bp_xcpt_if, bp_debug_if, xcpt_ma_if, xcpt_ae_if, xcpt_pf_if,
    fp_single, fp_val, frs3_en, lrs2_rtype, lrs1_rtype, ldst_val, lrs3, lrs2, lrs1, ldst,
    ldst_is_rs1, flush_on_commit, is_unique, is_sys_pc2epc, uses_ldq, is_fencei, is_fence,
    mem_signed, mem_size, mem_cmd, exc_cause, exception, stale_pdst, ppred_busy, prs3_busy,
    prs2_busy, prs1_busy, ppred, prs3, prs2, prs1, rxq_idx, stq_idx, ldq_idx, imm_packed,
    taken, pc_lob, edge_inst, ftq_idx, br_tag, br_mask, is_sfb, is_jal, is_jalr, is_br,
    iw_p2_poisoned, iw_p1_poisoned, iw_state, ctrl_is_std, ctrl_is_sta, ctrl_is_load,
    ctrl_fcn_dw, ctrl_op_fcn, ctrl_imm_sel, ctrl_op2_sel, ctrl_op1_sel, ctrl_br_type, fu_code,
    iq_type, debug_pc, is_rvc, debug_inst, inst, uopc};
  method Bit#(65) io_iresp_bits_data = zeroExtend(iresp_data);
  method Bool     io_ll_fresp_valid = queue.io_deq_valid;
  method MicroOp  io_ll_fresp_bits_uop = queue.io_deq_bits_uop except {
    debug_tsrc, debug_fsrc, bp_xcpt_if, bp_debug_if, xcpt_ma_if, xcpt_ae_if, xcpt_pf_if,
    fp_single, frs3_en, lrs2_rtype, lrs1_rtype, ldst_val, lrs3, lrs2, lrs1, ldst, ldst_is_rs1,
    flush_on_commit, is_unique, is_sys_pc2epc, uses_ldq, is_fencei, is_fence, mem_signed,
    mem_size, mem_cmd, bypassable, exc_cause, exception, stale_pdst, ppred_busy, prs3_busy,
    prs2_busy, prs1_busy, ppred, prs3, prs2, prs1, rxq_idx, ldq_idx, csr_addr, imm_packed,
    taken, pc_lob, edge_inst, ftq_idx, br_tag, is_sfb, is_jal, is_jalr, is_br, iw_p2_poisoned,
    iw_p1_poisoned, iw_state, ctrl_is_std, ctrl_is_sta, ctrl_is_load, ctrl_csr_cmd,
    ctrl_fcn_dw, ctrl_op_fcn, ctrl_imm_sel, ctrl_op2_sel, ctrl_op1_sel, ctrl_br_type, fu_code,
    iq_type, debug_pc, is_rvc, debug_inst, inst};
  method ExeUnitResult#(65) io_ll_fresp_bits = queue.io_deq_bits except {
    fflags_bits_uop_debug_tsrc, fflags_bits_uop_debug_fsrc, fflags_bits_uop_bp_xcpt_if,
    fflags_bits_uop_bp_debug_if, fflags_bits_uop_xcpt_ma_if, fflags_bits_uop_xcpt_ae_if,
    fflags_bits_uop_xcpt_pf_if, fflags_bits_uop_fp_single, fflags_bits_uop_fp_val,
    fflags_bits_uop_frs3_en, fflags_bits_uop_lrs2_rtype, fflags_bits_uop_lrs1_rtype,
    fflags_bits_uop_dst_rtype, fflags_bits_uop_ldst_val, fflags_bits_uop_lrs3,
    fflags_bits_uop_lrs2, fflags_bits_uop_lrs1, fflags_bits_uop_ldst,
    fflags_bits_uop_ldst_is_rs1, fflags_bits_uop_flush_on_commit, fflags_bits_uop_is_unique,
    fflags_bits_uop_is_sys_pc2epc, fflags_bits_uop_uses_stq, fflags_bits_uop_uses_ldq,
    fflags_bits_uop_is_amo, fflags_bits_uop_is_fencei, fflags_bits_uop_is_fence,
    fflags_bits_uop_mem_signed, fflags_bits_uop_mem_size, fflags_bits_uop_mem_cmd,
    fflags_bits_uop_bypassable, fflags_bits_uop_exc_cause, fflags_bits_uop_exception,
    fflags_bits_uop_stale_pdst, fflags_bits_uop_ppred_busy, fflags_bits_uop_prs3_busy,
    fflags_bits_uop_prs2_busy, fflags_bits_uop_prs1_busy, fflags_bits_uop_ppred,
    fflags_bits_uop_prs3, fflags_bits_uop_prs2, fflags_bits_uop_prs1, fflags_bits_uop_pdst,
    fflags_bits_uop_rxq_idx, fflags_bits_uop_stq_idx, fflags_bits_uop_ldq_idx,
    fflags_bits_uop_csr_addr, fflags_bits_uop_imm_packed, fflags_bits_uop_taken,
    fflags_bits_uop_pc_lob, fflags_bits_uop_edge_inst, fflags_bits_uop_ftq_idx,
    fflags_bits_uop_br_tag, fflags_bits_uop_br_mask, fflags_bits_uop_is_sfb,
    fflags_bits_uop_is_jal, fflags_bits_uop_is_jalr, fflags_bits_uop_is_br,
    fflags_bits_uop_iw_p2_poisoned, fflags_bits_uop_iw_p1_poisoned, fflags_bits_uop_iw_state,
    fflags_bits_uop_ctrl_is_std, fflags_bits_uop_ctrl_is_sta, fflags_bits_uop_ctrl_is_load,
    fflags_bits_uop_ctrl_csr_cmd, fflags_bits_uop_ctrl_fcn_dw, fflags_bits_uop_ctrl_op_fcn,
    fflags_bits_uop_ctrl_imm_sel, fflags_bits_uop_ctrl_op2_sel, fflags_bits_uop_ctrl_op1_sel,
    fflags_bits_uop_ctrl_br_type, fflags_bits_uop_fu_code, fflags_bits_uop_iq_type,
    fflags_bits_uop_debug_pc, fflags_bits_uop_is_rvc, fflags_bits_uop_debug_inst,
    fflags_bits_uop_inst, fflags_bits_uop_uopc};
  method Bool     io_bypass_0_valid = alu.io_bypass_0_valid;
  method Bit#(6)  io_bypass_0_bits_uop_pdst = alu.io_bypass_0_bits_uop_pdst;
  method Bit#(2)  io_bypass_0_bits_uop_dst_rtype = alu.io_bypass_0_bits_uop_dst_rtype;
  method Bit#(65) io_bypass_0_bits_data = zeroExtend(alu.io_bypass_0_bits_data);
  method Bool     io_bypass_1_valid = alu.io_bypass_1_valid;
  method Bit#(6)  io_bypass_1_bits_uop_pdst = alu.io_bypass_1_bits_uop_pdst;
  method Bit#(2)  io_bypass_1_bits_uop_dst_rtype = alu.io_bypass_1_bits_uop_dst_rtype;
  method Bit#(65) io_bypass_1_bits_data = zeroExtend(alu.io_bypass_1_bits_data);
  method Bool     io_bypass_2_valid = alu.io_bypass_2_valid;
  method Bit#(6)  io_bypass_2_bits_uop_pdst = alu.io_bypass_2_bits_uop_pdst;
  method Bit#(2)  io_bypass_2_bits_uop_dst_rtype = alu.io_bypass_2_bits_uop_dst_rtype;
  method Bit#(65) io_bypass_2_bits_data = zeroExtend(alu.io_bypass_2_bits_data);
  method MicroOp  io_brinfo_uop = alu.io_brinfo_uop except {
    debug_tsrc, debug_fsrc, bp_xcpt_if, bp_debug_if, xcpt_ma_if, xcpt_ae_if, xcpt_pf_if,
    fp_single, fp_val, frs3_en, lrs2_rtype, lrs1_rtype, dst_rtype, ldst_val, lrs3, lrs2, lrs1,
    ldst, ldst_is_rs1, flush_on_commit, is_unique, is_sys_pc2epc, uses_stq, uses_ldq, is_amo,
    is_fencei, is_fence, mem_signed, mem_size, mem_cmd, bypassable, exc_cause, exception,
    stale_pdst, ppred_busy, prs3_busy, prs2_busy, prs1_busy, ppred, prs3, prs2, prs1, pdst,
    rxq_idx, csr_addr, imm_packed, taken, is_sfb, is_jal, is_jalr, is_br, iw_p2_poisoned,
    iw_p1_poisoned, iw_state, ctrl_is_std, ctrl_is_sta, ctrl_is_load, ctrl_csr_cmd,
    ctrl_fcn_dw, ctrl_op_fcn, ctrl_imm_sel, ctrl_op2_sel, ctrl_op1_sel, ctrl_br_type, fu_code,
    iq_type, debug_pc, debug_inst, inst, uopc};
  method Bool     io_brinfo_valid = alu.io_brinfo_valid;
  method Bool     io_brinfo_mispredict = alu.io_brinfo_mispredict;
  method Bool     io_brinfo_taken = alu.io_brinfo_taken;
  method Bit#(3)  io_brinfo_cfi_type = alu.io_brinfo_cfi_type;
  method Bit#(2)  io_brinfo_pc_sel = alu.io_brinfo_pc_sel;
  method Bit#(40) io_brinfo_jalr_target = alu.io_brinfo_jalr_target;
  method Bit#(21) io_brinfo_target_offset = alu.io_brinfo_target_offset;

  -- the ALU's operand and result wires first, then the outputs, then every
  -- unit's state from this cycle's values
  schedule alu.operands ≫ alu.alu.schedule ≫ interfaces
         ≫ (alu.advance ∥ imul.schedule ∥ div.schedule ∥ ifpu.schedule ∥ queue.schedule);
endmodule

end Examples.Boom.Exec
