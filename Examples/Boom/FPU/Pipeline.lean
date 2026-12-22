-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.FPU.ExeUnit
import Examples.Boom.FPU.Recode
import Examples.Boom.Issue.IssueUnitCollapsing
import Examples.Boom.Issue.RegisterFile
import Examples.Boom.Issue.RegisterRead
open XBlue

/-
  BOOM's FpPipeline: the FP issue queue, register file (three read ports;
  write port 0 registered, for loads and integer-to-FP results; write port 1
  the FPU's), register read and the FPUExeUnit. Loads arrive as IEEE data
  and are recoded (rocket's recode; a single NaN-boxed); they and the
  integer side's results (`from_int`) share write port 0 through a
  fixed-priority arbiter. Results bound for the integer side leave as
  `to_int`, or `to_sdq` for FP store data. The issue queue, register file
  and register read are group K2's generic modules
  (Examples/Boom/Issue), the exe unit and recoding this group's.
-/

namespace Examples.Boom.FPU
-- K2's modules call Lean helpers of their namespace
open Examples.Boom.Issue
-- Nested instances retain hardware names such as fpu.fpu and alu.alu.
set_option linter.dupNamespace false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

xblue module mkFpPipeline;
  input Bool reset;
  input Bit#(8) io_brupdate_b1_resolve_mask;
  input Bit#(8) io_brupdate_b1_mispredict_mask;
  input Bool io_flush_pipeline;
  input Bit#(3) io_fcsr_rm;
  input Bool io_dis_uops_0_valid;
  input MicroOp io_dis_uops_0_bits except {ppred_busy, ppred, iw_p2_poisoned, iw_p1_poisoned, iw_state, ctrl_is_std, ctrl_is_sta,
    ctrl_is_load, ctrl_csr_cmd, ctrl_fcn_dw, ctrl_op_fcn, ctrl_imm_sel, ctrl_op2_sel,
    ctrl_op1_sel, ctrl_br_type};
  input Bool io_ll_wports_0_valid;
  input MicroOp io_ll_wports_0_bits_uop only {fp_val, dst_rtype, uses_stq, is_amo, mem_size, pdst, stq_idx, rob_idx, br_mask, uopc};
  input Bit#(65) io_ll_wports_0_bits_data;
  input Bool io_from_int_valid;
  input MicroOp io_from_int_bits_uop only {fp_val, dst_rtype, uses_stq, is_amo, pdst, stq_idx, rob_idx, br_mask, uopc};
  input ExeUnitResult#(65) io_from_int_bits only {data, predicated, fflags_valid, fflags_bits_flags, fflags_bits_uop_rob_idx};
  input Bool io_to_sdq_ready;
  input Bool io_to_int_ready;

  -- issue, register read, register file, execute
  IssueUnitCollapsing fp_issue_unit <- mkIssueUnitCollapsing(8, 2, 1);
  RegisterRead fregister_read <- mkRegisterRead(1, 0, 65, 3, 1);
  RegisterFile fregfile <- mkRegisterFile(48, 6, 65, 3, 2, 0);
  FPUExeUnit fpu_exe_unit <- mkFPUExeUnit;
  FPRecode ll_recode <- mkFPRecode;
  Arbiter#(DecoupledExeUnitResult65) ll_wbarb <- mkArbiter(2);

  -- the exe unit's divider is busy for the cycle after a divide issues
  Reg#(Bit#(10)) fu_types_mask <- mkRegU;
  Reg#(Bool) wport0_valid <- mkRegU;
  Reg#(Bit#(6)) wport0_addr <- mkRegU;
  Reg#(Bit#(65)) wport0_data <- mkRegU;

  MicroOp issUop = fp_issue_unit.io_iss_uops_0;
  Bool issValid = fp_issue_unit.io_iss_valids_0;
  RegisterReadOut#(1, 3, 65) rr = fregister_read.io;
  DecoupledExeUnitResult65 ll = ll_wbarb.io_out;
  MicroOp llUop = ll.bits_uop;
  MicroOp frespUop = fpu_exe_unit.io_fresp_bits_uop;
  Bool fresp_valid = fpu_exe_unit.io_fresp_valid;
  Bool wakeup1_valid = fresp_valid && frespUop.dst_rtype == 1;
  MicroOp iresp = fpu_exe_unit.io_ll_iresp_bits_uop;
  Bool iresp_fire = io_to_sdq_ready && io_to_int_ready && fpu_exe_unit.io_ll_iresp_valid;
  Bool is_sdq = iresp.uopc == 2;

  fp_issue_unit.reset = reset;
  fp_issue_unit.io_dis_uops_0_valid = io_dis_uops_0_valid;
  fp_issue_unit.io_dis_uops_0_bits = io_dis_uops_0_bits;
  fp_issue_unit.io_wakeup_ports = vec(IssueWakeup { valid: ll.valid, bits_pdst: llUop.pdst },
                                      IssueWakeup { valid: wakeup1_valid, bits_pdst: frespUop.pdst });
  fp_issue_unit.io_spec_ld_wakeup_0_valid = False;
  fp_issue_unit.io_spec_ld_wakeup_0_bits = 0;
  fp_issue_unit.io_fu_types_0 = fpu_exe_unit.io_fu_types & fu_types_mask;
  fp_issue_unit.io_brupdate_b1_resolve_mask = io_brupdate_b1_resolve_mask;
  fp_issue_unit.io_brupdate_b1_mispredict_mask = io_brupdate_b1_mispredict_mask;
  fp_issue_unit.io_flush_pipeline = io_flush_pipeline;
  fp_issue_unit.io_ld_miss = False;

  fregister_read.reset = reset;
  fregister_read.io_iss_valids = issValid;
  fregister_read.io_iss_uops = issUop;
  fregister_read.io_rf_read_ports = fregfile.io;
  fregister_read.io_bypass = 0;
  fregister_read.io_kill = io_flush_pipeline;
  fregister_read.io_brupdate_b1_resolve_mask = io_brupdate_b1_resolve_mask;
  fregister_read.io_brupdate_b1_mispredict_mask = io_brupdate_b1_mispredict_mask;

  fregfile.reset = reset;
  fregfile.io_read_ports = rr.rf_read_ports;
  fregfile.io_write_ports = vec(RFWrite6x65 { valid: wport0_valid, bits_addr: wport0_addr, bits_data: wport0_data },
    RFWrite6x65 { valid: fresp_valid && frespUop.dst_rtype != 2, bits_addr: frespUop.pdst,
                  bits_data: fpu_exe_unit.io_fresp_bits_data });

  fpu_exe_unit.reset = reset;
  fpu_exe_unit.io_req_valid = rr.exe_reqs[0].valid;
  fpu_exe_unit.io_req_bits_uop = rr.exe_reqs[0].bits_uop;
  fpu_exe_unit.io_req_bits_rs1_data = rr.exe_reqs[0].bits_rs1_data;
  fpu_exe_unit.io_req_bits_rs2_data = rr.exe_reqs[0].bits_rs2_data;
  fpu_exe_unit.io_req_bits_rs3_data = rr.exe_reqs[0].bits_rs3_data;
  fpu_exe_unit.io_req_bits_kill = io_flush_pipeline;
  fpu_exe_unit.io_ll_iresp_ready = io_to_sdq_ready && io_to_int_ready;
  fpu_exe_unit.io_brupdate_b1_resolve_mask = io_brupdate_b1_resolve_mask;
  fpu_exe_unit.io_brupdate_b1_mispredict_mask = io_brupdate_b1_mispredict_mask;
  fpu_exe_unit.io_fcsr_rm = io_fcsr_rm;

  -- loads (a single is NaN-boxed) and the integer side's results share write port 0
  ll_recode.io_in = io_ll_wports_0_bits_data[63 : 0];
  ll_recode.io_single = io_ll_wports_0_bits_uop.mem_size == 2;
  ll_wbarb.io_in = vec({io_ll_wports_0_bits_uop, {396'd0, ll_recode.io_out}, io_ll_wports_0_valid},
                       {io_from_int_bits_uop, io_from_int_bits, io_from_int_valid});
  ll_wbarb.io_out_ready = True;
  Bit#(2) arbReadys = ll_wbarb.io;

  method Bool io_dis_uops_0_ready = fp_issue_unit.io_dis_uops_0_ready;
  method Bool io_from_int_ready = arbReadys[1];
  method Bool io_to_sdq_valid = iresp_fire && is_sdq;
  method MicroOp io_to_sdq_bits_uop = iresp only {stq_idx, rob_idx, br_mask};
  method Bit#(64) io_to_sdq_bits_data = fpu_exe_unit.io_ll_iresp_bits_data[63 : 0];
  method Bool io_to_int_valid = iresp_fire && !is_sdq;
  method MicroOp io_to_int_bits_uop = iresp only {dst_rtype, uses_stq, is_amo, pdst, rob_idx};
  method Bit#(64) io_to_int_bits_data = fpu_exe_unit.io_ll_iresp_bits_data[63 : 0];
  method Bool io_to_int_bits_predicated = fpu_exe_unit.io_ll_iresp_bits_predicated;
  method Bool io_wakeups_0_valid = ll.valid;
  method MicroOp io_wakeups_0_bits_uop = llUop only {fp_val, dst_rtype, pdst, rob_idx};
  method ExeUnitResult#(65) io_wakeups_0_bits = ll.bits only {predicated, fflags_valid, fflags_bits_flags, fflags_bits_uop_rob_idx};
  method Bool io_wakeups_1_valid = wakeup1_valid;
  method MicroOp io_wakeups_1_bits_uop = frespUop only {fp_val, dst_rtype, pdst, rob_idx};
  method Bool io_wakeups_1_bits_fflags_valid = fpu_exe_unit.io_fresp_bits_fflags_valid;
  method Bit#(5) io_wakeups_1_bits_fflags_bits_uop_rob_idx = fpu_exe_unit.io_fresp_bits_fflags_bits_uop_rob_idx;
  method Bit#(5) io_wakeups_1_bits_fflags_bits_flags = fpu_exe_unit.io_fresp_bits_fflags_bits_flags;

  rule registers;
    fu_types_mask <= {2'b11, !(issValid && issUop.fu_code[7]), 7'h7F};
    wport0_valid <= ll.valid && llUop.dst_rtype == 1;
    wport0_addr <= llUop.pdst;
    wport0_data <= ll.bits.data;
  endrule
  schedule fpu_exe_unit.fpu.fpu.dfma.fma.preMul.schedule ≫
    fpu_exe_unit.fpu.fpu.dfma.fma.postMul.schedule ≫
    fpu_exe_unit.fpu.fpu.dfma.fma.round.schedule ≫
    fpu_exe_unit.fpu.fpu.sfma.fma.preMul.schedule ≫
    fpu_exe_unit.fpu.fpu.sfma.fma.postMul.schedule ≫
    fpu_exe_unit.fpu.fpu.sfma.fma.round.schedule ≫
    fpu_exe_unit.fpu.fpu.fpiu.conv.schedule ≫
    fpu_exe_unit.fpu.fpu.fpiu.narrow.schedule ≫
    fpu_exe_unit.fpu.fpu.fpiu.results ≫
    fpu_exe_unit.fpu.fpu.fpmu.narrower.schedule ≫
    fpu_exe_unit.fdiv.divsqrt.ds.divSqrtRecF64ToRaw.handshake ≫
    fpu_exe_unit.fdiv.divsqrt.ds.divSqrtRecF64ToRaw.handshakePB ≫
    fpu_exe_unit.fdiv.divsqrt.ds.divSqrtRecF64ToRaw.handshakePA ≫
    fpu_exe_unit.fdiv.divsqrt.ds.divSqrtRecF64ToRaw.accept ≫
    fpu_exe_unit.fdiv.divsqrt.ds.divSqrtRecF64ToRaw.mulAdd9C ≫
    fpu_exe_unit.fdiv.divsqrt.ds.divSqrtRecF64ToRaw.mulAdd9 ≫
    fpu_exe_unit.fdiv.divsqrt.ds.divSqrtRecF64ToRaw.complSigT ≫
    fpu_exe_unit.fdiv.divsqrt.ds.roundRawFNToRecFN.schedule ≫
    fpu_exe_unit.fdiv.in1_upconvert_s2d.schedule ≫
    fpu_exe_unit.fdiv.in2_upconvert_s2d.schedule ≫
    fpu_exe_unit.fdiv.downvert_d2s.schedule ≫
    fp_issue_unit.select ≫
    fp_issue_unit.collapse ≫
    interfaces ≫
    fp_issue_unit.dispatch_ready ≫
    fp_issue_unit.slots.shift ≫
    (fpu_exe_unit.fpu.fpu.dfma.fma.multiplyAdd ∥
     fpu_exe_unit.fpu.fpu.dfma.fma.normalize ∥
     fpu_exe_unit.fpu.fpu.dfma.fma.advance ∥
     fpu_exe_unit.fpu.fpu.dfma.capture ∥
     fpu_exe_unit.fpu.fpu.dfma.result ∥
     fpu_exe_unit.fpu.fpu.dfma.advance ∥
     fpu_exe_unit.fpu.fpu.sfma.fma.multiplyAdd ∥
     fpu_exe_unit.fpu.fpu.sfma.fma.normalize ∥
     fpu_exe_unit.fpu.fpu.sfma.fma.advance ∥
     fpu_exe_unit.fpu.fpu.sfma.capture ∥
     fpu_exe_unit.fpu.fpu.sfma.result ∥
     fpu_exe_unit.fpu.fpu.sfma.advance ∥
     fpu_exe_unit.fpu.fpu.fpiu.capture ∥
     fpu_exe_unit.fpu.fpu.fpmu.capture ∥
     fpu_exe_unit.fpu.fpu.fpmu.results ∥
     fpu_exe_unit.fpu.fpu.fpmu.advance ∥
     fpu_exe_unit.fpu.fpu.pad ∥
     fpu_exe_unit.fpu.pipeline ∥
     fpu_exe_unit.fdiv.divsqrt.ds.divSqrtRecF64ToRaw.counters ∥
     fpu_exe_unit.fdiv.divsqrt.ds.divSqrtRecF64ToRaw.stagePA ∥
     fpu_exe_unit.fdiv.divsqrt.ds.divSqrtRecF64ToRaw.stagePB ∥
     fpu_exe_unit.fdiv.divsqrt.ds.divSqrtRecF64ToRaw.stagePC ∥
     fpu_exe_unit.fdiv.divsqrt.ds.divSqrtRecF64ToRaw.approximate ∥
     fpu_exe_unit.fdiv.divsqrt.ds.divSqrtRecF64ToRaw.refine ∥
     fpu_exe_unit.fdiv.divsqrt.mul.s0 ∥
     fpu_exe_unit.fdiv.divsqrt.mul.s1 ∥
     fpu_exe_unit.fdiv.divsqrt.mul.s2 ∥
     fpu_exe_unit.fdiv.divsqrt.mul.advance ∥
     fpu_exe_unit.fdiv.buffer ∥
     fpu_exe_unit.fdiv.compute ∥
     fpu_exe_unit.fdiv.respond ∥
     fpu_exe_unit.queue.update ∥
     fpu_exe_unit.queue.pointers ∥
     fpu_exe_unit.fp_sdq.update ∥
     fpu_exe_unit.fp_sdq.pointers ∥
     fp_issue_unit.slots.update ∥
     fregister_read.advance ∥
     fregfile.latch ∥
     fregfile.st.write ∥
     ll_recode.recD.normalize ∥
     ll_recode.recS.normalize ∥
     registers) ≫
    fpu_exe_unit.fpu.fpu.dfma.fma.clear ≫
    fpu_exe_unit.fpu.fpu.dfma.clear ≫
    fpu_exe_unit.fpu.fpu.sfma.fma.clear ≫
    fpu_exe_unit.fpu.fpu.sfma.clear ≫
    fpu_exe_unit.fpu.fpu.fpmu.clear ≫
    fpu_exe_unit.fpu.fpu.clear ≫
    fpu_exe_unit.fpu.clear ≫
    fpu_exe_unit.fdiv.divsqrt.ds.divSqrtRecF64ToRaw.clear ≫
    fpu_exe_unit.fdiv.clear ≫
    fp_issue_unit.slots.reset_slots ≫
    fregister_read.reset_valids;
endmodule

end Examples.Boom.FPU
