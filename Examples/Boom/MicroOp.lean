-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.BSV
open XBlue

/-
  BOOM's `MicroOp` as the data cache sees it (389 bits), declared from the
  most significant field down, so a port `x` lists `x_uopc` (bit 0) first.
  Used by the MSHR, its replay queue and the IO MSHR.
-/

xblue typedef struct {
  Bit#(2) debug_tsrc;
  Bit#(2) debug_fsrc;
  Bool bp_xcpt_if;
  Bool bp_debug_if;
  Bool xcpt_ma_if;
  Bool xcpt_ae_if;
  Bool xcpt_pf_if;
  Bool fp_single;
  Bool fp_val;
  Bool frs3_en;
  Bit#(2) lrs2_rtype;
  Bit#(2) lrs1_rtype;
  Bit#(2) dst_rtype;
  Bool ldst_val;
  Bit#(6) lrs3;
  Bit#(6) lrs2;
  Bit#(6) lrs1;
  Bit#(6) ldst;
  Bool ldst_is_rs1;
  Bool flush_on_commit;
  Bool is_unique;
  Bool is_sys_pc2epc;
  Bool uses_stq;
  Bool uses_ldq;
  Bool is_amo;
  Bool is_fencei;
  Bool is_fence;
  Bool mem_signed;
  Bit#(2) mem_size;
  Bit#(5) mem_cmd;
  Bool bypassable;
  Bit#(64) exc_cause;
  Bool exception;
  Bit#(6) stale_pdst;
  Bool ppred_busy;
  Bool prs3_busy;
  Bool prs2_busy;
  Bool prs1_busy;
  Bit#(4) ppred;
  Bit#(6) prs3;
  Bit#(6) prs2;
  Bit#(6) prs1;
  Bit#(6) pdst;
  Bit#(2) rxq_idx;
  Bit#(3) stq_idx;
  Bit#(3) ldq_idx;
  Bit#(5) rob_idx;
  Bit#(12) csr_addr;
  Bit#(20) imm_packed;
  Bool taken;
  Bit#(6) pc_lob;
  Bool edge_inst;
  Bit#(4) ftq_idx;
  Bit#(3) br_tag;
  Bit#(8) br_mask;
  Bool is_sfb;
  Bool is_jal;
  Bool is_jalr;
  Bool is_br;
  Bool iw_p2_poisoned;
  Bool iw_p1_poisoned;
  Bit#(2) iw_state;
  Bool ctrl_is_std;
  Bool ctrl_is_sta;
  Bool ctrl_is_load;
  Bit#(3) ctrl_csr_cmd;
  Bool ctrl_fcn_dw;
  Bit#(5) ctrl_op_fcn;
  Bit#(3) ctrl_imm_sel;
  Bit#(3) ctrl_op2_sel;
  Bit#(2) ctrl_op1_sel;
  Bit#(4) ctrl_br_type;
  Bit#(10) fu_code;
  Bit#(3) iq_type;
  Bit#(40) debug_pc;
  Bool is_rvc;
  Bit#(32) debug_inst;
  Bit#(32) inst;
  Bit#(7) uopc;
} MicroOp;
