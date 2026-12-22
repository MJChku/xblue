-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.Exec.RocketALU
import Examples.Boom.MicroOp
open XBlue

/-
  BOOM's `ALUUnit` (functional-unit.scala): a 3-stage pipelined unit around
  rocket's ALU that also resolves branches and jumps.

  * Operands: rs1, the instruction's PC (from the fetch-target queue's
    block PC and the micro-op's offset) or zero; rs2, the immediate,
    a 5-bit CSR immediate, the next-PC offset (2 or 4) or zero.
  * Branches: the condition gives `pc_sel` (0 fall through, 1 branch/jump
    target, 2 jalr target); a jalr's target is checked against the next
    fetch PC, a branch's direction against its prediction (`taken`).
  * The result is bypassed at each of the three stages and written back
    after the last; the micro-op travels beside it, killed by a mispredicted
    branch in its mask or by `kill`.
-/

namespace Examples.Boom.Exec
open Examples.Boom.FPU   -- orR, sra, … (Lean calls)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

xblue module mkALUUnit;
  input Bool     reset;
  input Bool     io_req_valid;
  input MicroOp  io_req_bits_uop except {
    debug_tsrc, debug_fsrc, bp_xcpt_if, bp_debug_if, xcpt_ma_if, xcpt_ae_if, xcpt_pf_if,
    fp_single, fp_val, frs3_en, lrs2_rtype, lrs1_rtype, ldst_val, lrs3, lrs2, lrs1, ldst,
    ldst_is_rs1, flush_on_commit, is_unique, is_sys_pc2epc, uses_ldq, is_fencei, is_fence,
    mem_signed, mem_size, mem_cmd, exc_cause, exception, stale_pdst, ppred_busy, prs3_busy,
    prs2_busy, prs1_busy, ppred, prs3, prs2, rxq_idx, csr_addr, iw_p2_poisoned, iw_p1_poisoned,
    iw_state, ctrl_is_std, ctrl_is_sta, ctrl_is_load, fu_code, iq_type, debug_pc, debug_inst,
    inst};
  input Bit#(64) io_req_bits_rs1_data;
  input Bit#(64) io_req_bits_rs2_data;
  input Bool     io_req_bits_kill;
  input Bit#(8)  io_brupdate_b1_resolve_mask;
  input Bit#(8)  io_brupdate_b1_mispredict_mask;
  input Bool     io_get_ftq_pc_entry_cfi_idx_valid;
  input Bit#(2)  io_get_ftq_pc_entry_cfi_idx_bits;
  input Bool     io_get_ftq_pc_entry_start_bank;
  input Bit#(40) io_get_ftq_pc_pc;
  input Bool     io_get_ftq_pc_next_val;
  input Bit#(40) io_get_ftq_pc_next_pc;

  MicroOp uop = io_req_bits_uop;
  Bit#(64) rs1 = io_req_bits_rs1_data;
  Bit#(64) rs2 = io_req_bits_rs2_data;

  -- ImmGen: the packed immediate by format (I 0, S 1, B 2, U 3, J 4)
  Bit#(20) ip = uop.imm_packed;
  Bit#(3) isel = uop.ctrl_imm_sel;
  Bool sign = ip[19];
  Bit#(11) i30_20 = isel == 3 ? ip[18:8] : {11{sign}};
  Bit#(8)  i19_12 = isel == 3 || isel == 4 ? ip[7:0] : {8{sign}};
  Bool     i11    = isel == 3 ? False : (isel == 4 || isel == 2 ? ip[8] : sign);
  Bit#(5)  i10_5  = isel == 3 ? 0 : ip[18:14];
  Bit#(5)  i4_1   = isel == 3 ? 0 : ip[13:9];
  Bool     i0     = (isel == 1 || isel == 0) && ip[8];
  Bit#(32) imm    = {sign, i30_20, i19_12, i11, i10_5, i4_1, i0};
  Bit#(21) target_offset = imm[20:0];

  -- the instruction's PC: the fetch block's PC with its offset, less 2 for an
  -- instruction that started in the previous block
  Bit#(40) uop_pc = {io_get_ftq_pc_pc[39:6], uop.pc_lob} - {38'd0, uop.edge_inst, 1'b0};

  Wire#(Bit#(64)) op1 <- mkDWire(0);
  Wire#(Bit#(64)) op2 <- mkDWire(0);
  RocketALU alu <- mkRocketALU;
  alu.io_dw  = uop.ctrl_fcn_dw;
  alu.io_fn  = uop.ctrl_op_fcn;
  alu.io_in1 = op1;
  alu.io_in2 = op2;
  -- uopMOV (0x6d) passes rs2 through
  Bit#(64) aluResult = uop.uopc == 7'h6d ? rs2 : alu.io_out;

  -- branch resolution (br_type: N 0, NE 1, EQ 2, GE 3, GEU 4, LT 5, LTU 6, J 7, JR 8)
  Bool killed = io_req_bits_kill || (io_brupdate_b1_mispredict_mask & uop.br_mask) != 0;
  Bool br_eq  = rs1 == rs2;
  Bool br_ltu = rs1 < rs2;
  Bool br_lt  = rs1[63] == rs2[63] ? br_ltu : rs1[63];
  Bit#(4) bt = uop.ctrl_br_type;
  Bit#(2) pc_sel = bt == 8 ? 2 : bt == 7 ? 1
    : zeroExtend(bt == 6 ? br_ltu : bt == 5 ? br_lt : bt == 4 ? !br_ltu : bt == 3 ? !br_lt
                 : bt == 2 ? br_eq : bt == 1 && !br_eq);
  Bool is_br   = io_req_valid && !killed && uop.is_br && !uop.is_sfb;
  Bool is_jalr = io_req_valid && !killed && uop.is_jalr;
  Bool brinfo_valid = is_br || is_jalr;
  -- the jalr target, as a canonical 40-bit virtual address
  Bit#(64) jalr_target_xlen = rs1 + signExtend(target_offset);
  Bool jalrHiOk = jalr_target_xlen[63:39] == 0 || jalr_target_xlen[63:39] == 25'h1ffffff;
  Bit#(40) jalr_target = {jalrHiOk ? jalr_target_xlen[39] : !jalr_target_xlen[38],
                          jalr_target_xlen[38:1], 1'b0};

  -- the pipeline: micro-ops (with live branch masks) and results
  Reg#(Bit#(3))              valids  <- mkReg(0);
  Reg#(Vector#(3, MicroOp))  uops    <- mkRegU;
  Reg#(Vector#(3, Bit#(8)))  brMasks <- mkRegU;
  Reg#(Bit#(2))              r_val   <- mkReg(0);
  Reg#(Bit#(64))             r_data_0 <- mkRegU;
  Reg#(Bit#(64))             r_data_1 <- mkRegU;
  Reg#(Bit#(64))             r_data_2 <- mkRegU;
  function Bool survives(Bit#(8) brMask) = (io_brupdate_b1_mispredict_mask & brMask) == 0;

  method Bool     io_resp_valid = valids[2] && survives(brMasks[2]);
  method MicroOp  io_resp_bits_uop = uops[2] except {
    debug_tsrc, debug_fsrc, bp_xcpt_if, bp_debug_if, xcpt_ma_if, xcpt_ae_if, xcpt_pf_if,
    fp_single, fp_val, frs3_en, lrs2_rtype, lrs1_rtype, ldst_val, lrs3, lrs2, lrs1, ldst,
    ldst_is_rs1, flush_on_commit, is_unique, is_sys_pc2epc, uses_ldq, is_fencei, is_fence,
    mem_signed, mem_size, mem_cmd, exc_cause, exception, stale_pdst, ppred_busy, prs3_busy,
    prs2_busy, prs1_busy, ppred, prs3, prs2, prs1, rxq_idx, stq_idx, ldq_idx, csr_addr, taken,
    pc_lob, edge_inst, ftq_idx, br_tag, br_mask, is_sfb, is_jal, is_jalr, is_br,
    iw_p2_poisoned, iw_p1_poisoned, iw_state, ctrl_is_std, ctrl_is_sta, ctrl_is_load,
    ctrl_fcn_dw, ctrl_op_fcn, ctrl_imm_sel, ctrl_op2_sel, ctrl_op1_sel, ctrl_br_type, fu_code,
    iq_type, debug_pc, is_rvc, debug_inst, inst, uopc};
  method Bit#(64) io_resp_bits_data = r_data_2;
  method Bool     io_bypass_0_valid = io_req_valid;
  method Bit#(6)  io_bypass_0_bits_uop_pdst = uop.pdst;
  method Bit#(2)  io_bypass_0_bits_uop_dst_rtype = uop.dst_rtype;
  method Bit#(64) io_bypass_0_bits_data = aluResult;
  method Bool     io_bypass_1_valid = r_val[0];
  method Bit#(6)  io_bypass_1_bits_uop_pdst = uops[0].pdst;
  method Bit#(2)  io_bypass_1_bits_uop_dst_rtype = uops[0].dst_rtype;
  method Bit#(64) io_bypass_1_bits_data = r_data_0;
  method Bool     io_bypass_2_valid = r_val[1];
  method Bit#(6)  io_bypass_2_bits_uop_pdst = uops[1].pdst;
  method Bit#(2)  io_bypass_2_bits_uop_dst_rtype = uops[1].dst_rtype;
  method Bit#(64) io_bypass_2_bits_data = r_data_1;
  method MicroOp  io_brinfo_uop = uop except {
    debug_tsrc, debug_fsrc, bp_xcpt_if, bp_debug_if, xcpt_ma_if, xcpt_ae_if, xcpt_pf_if,
    fp_single, fp_val, frs3_en, lrs2_rtype, lrs1_rtype, dst_rtype, ldst_val, lrs3, lrs2, lrs1,
    ldst, ldst_is_rs1, flush_on_commit, is_unique, is_sys_pc2epc, uses_stq, uses_ldq, is_amo,
    is_fencei, is_fence, mem_signed, mem_size, mem_cmd, bypassable, exc_cause, exception,
    stale_pdst, ppred_busy, prs3_busy, prs2_busy, prs1_busy, ppred, prs3, prs2, prs1, pdst,
    rxq_idx, csr_addr, imm_packed, taken, is_sfb, is_jal, is_jalr, is_br, iw_p2_poisoned,
    iw_p1_poisoned, iw_state, ctrl_is_std, ctrl_is_sta, ctrl_is_load, ctrl_csr_cmd,
    ctrl_fcn_dw, ctrl_op_fcn, ctrl_imm_sel, ctrl_op2_sel, ctrl_op1_sel, ctrl_br_type, fu_code,
    iq_type, debug_pc, debug_inst, inst, uopc};
  method Bool     io_brinfo_valid = brinfo_valid;
  -- a jalr mispredicts unless the next fetch is its target from the predicted slot
  method Bool     io_brinfo_mispredict = pc_sel == 2
    ? !io_get_ftq_pc_next_val || io_get_ftq_pc_next_pc != jalr_target
      || !io_get_ftq_pc_entry_cfi_idx_valid || io_get_ftq_pc_entry_cfi_idx_bits != uop.pc_lob[2:1]
    : brinfo_valid && (pc_sel == 1 ? !uop.taken : pc_sel == 0 && uop.taken);
  method Bool     io_brinfo_taken = io_req_valid && !killed && (uop.is_br || uop.is_jalr || uop.is_jal)
                                    && pc_sel != 0;
  method Bit#(3)  io_brinfo_cfi_type = is_jalr ? 3 : zeroExtend(is_br);
  method Bit#(2)  io_brinfo_pc_sel = pc_sel;
  method Bit#(40) io_brinfo_jalr_target = jalr_target;
  method Bit#(21) io_brinfo_target_offset = target_offset;

  rule operands;
    op1 <= uop.ctrl_op1_sel == 0 ? rs1 : uop.ctrl_op1_sel == 2 ? signExtend(uop_pc) : 0;
    op2 <= uop.ctrl_op2_sel == 1 ? signExtend(imm)
         : uop.ctrl_op2_sel == 4 ? zeroExtend(uop.prs1[4:0])
         : uop.ctrl_op2_sel == 0 ? rs2
         : uop.ctrl_op2_sel == 3 ? (uop.is_rvc ? 2 : 4) : 0;
  endrule
  rule advance;
    valids[0:0] <= !reset && io_req_valid && survives(uop.br_mask) && !io_req_bits_kill;
    uops[0] <= uop;
    brMasks[0] <= uop.br_mask & ~io_brupdate_b1_resolve_mask;
    for (Integer i = 1; i < 3; i = i + 1) begin
      valids[i:i] <= !reset && valids[i - 1] && survives(brMasks[i - 1]) && !io_req_bits_kill;
      uops[i] <= uops[i - 1];
      brMasks[i] <= brMasks[i - 1] & ~io_brupdate_b1_resolve_mask;
    end
    r_val <= reset ? 0 : {r_val[0], io_req_valid};
    r_data_0 <= aluResult;
    r_data_1 <= r_data_0;
    r_data_2 <= r_data_1;
  endrule
  schedule operands ≫ alu.schedule ≫ interfaces ≫ advance;
endmodule

/-
  BOOM's `MemAddrCalcUnit`: a load's, store's or AMO's address, rs1 plus
  the 12-bit offset, as a canonical 40-bit virtual address; misalignment
  for the access size; an sfence's operands. Combinational.
  (Micro-op codes: uopLD 1, uopSTA 2, uopAMO_AG 0x43; memory command
  SFENCE 0x14.)
-/
xblue module mkMemAddrCalcUnit;
  input Clock    clock;   -- unused: the unit is combinational
  input Bool     reset;
  input Bool     io_req_valid;
  input MicroOp  io_req_bits_uop except {iw_p2_poisoned, iw_p1_poisoned};
  input Bit#(65) io_req_bits_rs1_data;
  input Bit#(65) io_req_bits_rs2_data;
  input Bit#(8)  io_brupdate_b1_resolve_mask;
  input Bit#(8)  io_brupdate_b1_mispredict_mask;

  MicroOp uop = io_req_bits_uop;
  -- the micro-op with another branch mask (MicroOp.br_mask is bits 164:157)
  function MicroOp withBrMask(MicroOp u, Bit#(8) m) = {u[388:165], m, u[156:0]};
  Bit#(64) sum = io_req_bits_rs1_data[63:0] + signExtend(uop.imm_packed[19:8]);
  -- bits 63:38 all equal: a canonical address, bit 39 is their value; otherwise
  -- bit 39 differs from bit 38, so that the access faults
  Bit#(26) top = sum[63:38];
  Bit#(40) addr = {top == 0 ? False : top == 26'h3ffffff ? True : !sum[38], sum[38:0]};
  Bit#(2) size = uop.mem_size;
  Bool misaligned = (size == 1 && sum[0]) || (size == 2 && sum[1:0] != 0) || (size == 3 && sum[2:0] != 0);
  Bool ma_ld = io_req_valid && uop.uopc == 1 && misaligned;
  Bool ma_st = io_req_valid && (uop.uopc == 2 || uop.uopc == 7'h43) && misaligned;

  method Bool     io_resp_valid = io_req_valid && (io_brupdate_b1_mispredict_mask & uop.br_mask) == 0;
  method MicroOp  io_resp_bits_uop = withBrMask(uop, uop.br_mask & ~io_brupdate_b1_resolve_mask)
    except {iw_p2_poisoned, iw_p1_poisoned};
  method Bit#(65) io_resp_bits_data = io_req_bits_rs2_data;
  method Bit#(40) io_resp_bits_addr = addr;
  method Bool     io_resp_bits_mxcpt_valid = ma_ld || ma_st;
  method Bool     io_resp_bits_sfence_valid = io_req_valid && uop.mem_cmd == 5'h14;
  method Bool     io_resp_bits_sfence_bits_rs1 = size[0];
  method Bool     io_resp_bits_sfence_bits_rs2 = size[1];
  method Bit#(39) io_resp_bits_sfence_bits_addr = io_req_bits_rs1_data[38:0];
  schedule interfaces;
endmodule

/-
  BOOM's `ALUExeUnit` as the memory execution unit (`hasMem`): the address
  unit computes a request for the load/store unit; the LSU's integer and FP
  load responses return as the unit's long-latency write-backs.
-/
xblue module mkALUExeUnit;
  input Clock    clock;
  input Bool     reset;
  input Bool     io_req_valid;
  input MicroOp  io_req_bits_uop except {iw_p2_poisoned, iw_p1_poisoned};
  input Bit#(65) io_req_bits_rs1_data;
  input Bit#(65) io_req_bits_rs2_data;
  input Bit#(8)  io_brupdate_b1_resolve_mask;
  input Bit#(8)  io_brupdate_b1_mispredict_mask;
  input Bool     io_lsu_io_iresp_valid;
  input MicroOp  io_lsu_io_iresp_bits_uop except {
    debug_tsrc, debug_fsrc, bp_xcpt_if, bp_debug_if, xcpt_ma_if, xcpt_ae_if, xcpt_pf_if,
    fp_single, fp_val, frs3_en, lrs2_rtype, lrs1_rtype, ldst_val, lrs3, lrs2, lrs1, ldst,
    ldst_is_rs1, flush_on_commit, is_unique, is_sys_pc2epc, uses_ldq, is_fencei, is_fence,
    mem_signed, mem_size, mem_cmd, bypassable, exc_cause, exception, stale_pdst, ppred_busy,
    prs3_busy, prs2_busy, prs1_busy, ppred, prs3, prs2, prs1, rxq_idx, stq_idx, ldq_idx,
    csr_addr, imm_packed, taken, pc_lob, edge_inst, ftq_idx, br_tag, br_mask, is_sfb, is_jal,
    is_jalr, is_br, iw_p2_poisoned, iw_p1_poisoned, iw_state, ctrl_is_std, ctrl_is_sta,
    ctrl_is_load, ctrl_csr_cmd, ctrl_fcn_dw, ctrl_op_fcn, ctrl_imm_sel, ctrl_op2_sel,
    ctrl_op1_sel, ctrl_br_type, fu_code, iq_type, debug_pc, is_rvc, debug_inst, inst, uopc};
  input Bit#(64) io_lsu_io_iresp_bits_data;
  input Bool     io_lsu_io_fresp_valid;
  input MicroOp  io_lsu_io_fresp_bits_uop except {
    debug_tsrc, debug_fsrc, bp_xcpt_if, bp_debug_if, xcpt_ma_if, xcpt_ae_if, xcpt_pf_if,
    fp_single, frs3_en, lrs2_rtype, lrs1_rtype, ldst_val, lrs3, lrs2, lrs1, ldst, ldst_is_rs1,
    flush_on_commit, is_unique, is_sys_pc2epc, uses_ldq, is_fencei, is_fence, mem_signed,
    mem_cmd, bypassable, exc_cause, exception, stale_pdst, ppred_busy, prs3_busy, prs2_busy,
    prs1_busy, ppred, prs3, prs2, prs1, rxq_idx, ldq_idx, csr_addr, imm_packed, taken, pc_lob,
    edge_inst, ftq_idx, br_tag, is_sfb, is_jal, is_jalr, is_br, iw_p2_poisoned, iw_p1_poisoned,
    iw_state, ctrl_is_std, ctrl_is_sta, ctrl_is_load, ctrl_csr_cmd, ctrl_fcn_dw, ctrl_op_fcn,
    ctrl_imm_sel, ctrl_op2_sel, ctrl_op1_sel, ctrl_br_type, fu_code, iq_type, debug_pc, is_rvc,
    debug_inst, inst};
  input Bit#(65) io_lsu_io_fresp_bits_data;

  MemAddrCalcUnit maddrcalc <- mkMemAddrCalcUnit;
  maddrcalc.clock = clock;
  maddrcalc.reset = reset;
  maddrcalc.io_req_valid = io_req_valid && io_req_bits_uop.fu_code[2];   -- FU_MEM
  maddrcalc.io_req_bits_uop = io_req_bits_uop;
  maddrcalc.io_req_bits_rs1_data = io_req_bits_rs1_data;
  maddrcalc.io_req_bits_rs2_data = io_req_bits_rs2_data;
  maddrcalc.io_brupdate_b1_resolve_mask = io_brupdate_b1_resolve_mask;
  maddrcalc.io_brupdate_b1_mispredict_mask = io_brupdate_b1_mispredict_mask;

  method Bool     io_lsu_io_req_valid = maddrcalc.io_resp_valid;
  method MicroOp  io_lsu_io_req_bits_uop = maddrcalc.io_resp_bits_uop
    except {iw_p2_poisoned, iw_p1_poisoned};
  method Bit#(64) io_lsu_io_req_bits_data = maddrcalc.io_resp_bits_data[63:0];
  method Bit#(40) io_lsu_io_req_bits_addr = maddrcalc.io_resp_bits_addr;
  method Bool     io_lsu_io_req_bits_mxcpt_valid = maddrcalc.io_resp_bits_mxcpt_valid;
  method Bool     io_lsu_io_req_bits_sfence_valid = maddrcalc.io_resp_bits_sfence_valid;
  method Bool     io_lsu_io_req_bits_sfence_bits_rs1 = maddrcalc.io_resp_bits_sfence_bits_rs1;
  method Bool     io_lsu_io_req_bits_sfence_bits_rs2 = maddrcalc.io_resp_bits_sfence_bits_rs2;
  method Bit#(39) io_lsu_io_req_bits_sfence_bits_addr = maddrcalc.io_resp_bits_sfence_bits_addr;
  method Bool     io_ll_iresp_valid = io_lsu_io_iresp_valid;
  method MicroOp  io_ll_iresp_bits_uop = io_lsu_io_iresp_bits_uop except {
    debug_tsrc, debug_fsrc, bp_xcpt_if, bp_debug_if, xcpt_ma_if, xcpt_ae_if, xcpt_pf_if,
    fp_single, fp_val, frs3_en, lrs2_rtype, lrs1_rtype, ldst_val, lrs3, lrs2, lrs1, ldst,
    ldst_is_rs1, flush_on_commit, is_unique, is_sys_pc2epc, uses_ldq, is_fencei, is_fence,
    mem_signed, mem_size, mem_cmd, bypassable, exc_cause, exception, stale_pdst, ppred_busy,
    prs3_busy, prs2_busy, prs1_busy, ppred, prs3, prs2, prs1, rxq_idx, stq_idx, ldq_idx,
    csr_addr, imm_packed, taken, pc_lob, edge_inst, ftq_idx, br_tag, br_mask, is_sfb, is_jal,
    is_jalr, is_br, iw_p2_poisoned, iw_p1_poisoned, iw_state, ctrl_is_std, ctrl_is_sta,
    ctrl_is_load, ctrl_csr_cmd, ctrl_fcn_dw, ctrl_op_fcn, ctrl_imm_sel, ctrl_op2_sel,
    ctrl_op1_sel, ctrl_br_type, fu_code, iq_type, debug_pc, is_rvc, debug_inst, inst, uopc};
  method Bit#(65) io_ll_iresp_bits_data = zeroExtend(io_lsu_io_iresp_bits_data);
  method Bool     io_ll_fresp_valid = io_lsu_io_fresp_valid;
  method MicroOp  io_ll_fresp_bits_uop = io_lsu_io_fresp_bits_uop except {
    debug_tsrc, debug_fsrc, bp_xcpt_if, bp_debug_if, xcpt_ma_if, xcpt_ae_if, xcpt_pf_if,
    fp_single, frs3_en, lrs2_rtype, lrs1_rtype, ldst_val, lrs3, lrs2, lrs1, ldst, ldst_is_rs1,
    flush_on_commit, is_unique, is_sys_pc2epc, uses_ldq, is_fencei, is_fence, mem_signed,
    mem_cmd, bypassable, exc_cause, exception, stale_pdst, ppred_busy, prs3_busy, prs2_busy,
    prs1_busy, ppred, prs3, prs2, prs1, rxq_idx, ldq_idx, csr_addr, imm_packed, taken, pc_lob,
    edge_inst, ftq_idx, br_tag, is_sfb, is_jal, is_jalr, is_br, iw_p2_poisoned, iw_p1_poisoned,
    iw_state, ctrl_is_std, ctrl_is_sta, ctrl_is_load, ctrl_csr_cmd, ctrl_fcn_dw, ctrl_op_fcn,
    ctrl_imm_sel, ctrl_op2_sel, ctrl_op1_sel, ctrl_br_type, fu_code, iq_type, debug_pc, is_rvc,
    debug_inst, inst};
  method Bit#(65) io_ll_fresp_bits_data = io_lsu_io_fresp_bits_data;
  schedule interfaces;
endmodule

end Examples.Boom.Exec
