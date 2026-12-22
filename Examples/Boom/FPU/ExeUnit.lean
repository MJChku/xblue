-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.FPU.FPU
import Examples.Boom.FPU.FDiv
import Examples.Boom.Exec.KillableQueue
import Examples.Boom.Arbiter
open XBlue

/-
  BOOM's FPUExeUnit: the FPU (FPUUnit) and the divide/sqrt unit share one
  issue port. Floating-point results go to the FP register file (`fresp`);
  results bound for the integer side (fu_code F2I: moves, compares,
  conversions) wait in a branch-killable queue, store data of FP stores
  (uopSTA, converted to IEEE) in a second one, and a fixed-priority arbiter
  sends them to the integer writeback (`ll_iresp`). The queues are group
  K4's generic `mkBranchKillableQueue` (Examples/Boom/Exec/KillableQueue)
  and the arbiter the library's `mkArbiter`.
-/

-- an execution-unit response as the arbiter carries it: the micro-op beside
-- the rest of BOOM's ExeUnitResp
xblue typedef struct { MicroOp bits_uop; ExeUnitResult#(65) bits; Bool valid; } DecoupledExeUnitResult65;

namespace Examples.Boom.FPU
-- Nested instances retain hardware names such as fpu.fpu and alu.alu.
set_option linter.dupNamespace false
set_option maxHeartbeats 0
set_option maxRecDepth 100000

xblue module mkFPUExeUnit;
  input Bool reset;
  input Bool io_req_valid;
  input MicroOp io_req_bits_uop;
  input Bit#(65) io_req_bits_rs1_data;
  input Bit#(65) io_req_bits_rs2_data;
  input Bit#(65) io_req_bits_rs3_data;
  input Bool io_req_bits_kill;
  input Bool io_ll_iresp_ready;
  input Bit#(8) io_brupdate_b1_resolve_mask;
  input Bit#(8) io_brupdate_b1_mispredict_mask;
  input Bit#(3) io_fcsr_rm;

  Bit#(10) fu_code = io_req_bits_uop.fu_code;   -- bit 6 FPU, 7 FDV, 9 F2I

  FPUUnit fpu <- mkFPUUnit;
  fpu.reset = reset;
  fpu.io_req_valid = io_req_valid && (fu_code[6] || fu_code[9]);
  fpu.io_req_bits_uop = io_req_bits_uop;
  fpu.io_req_bits_rs1_data = io_req_bits_rs1_data;
  fpu.io_req_bits_rs2_data = io_req_bits_rs2_data;
  fpu.io_req_bits_rs3_data = io_req_bits_rs3_data;
  fpu.io_req_bits_kill = io_req_bits_kill;
  fpu.io_brupdate_b1_resolve_mask = io_brupdate_b1_resolve_mask;
  fpu.io_brupdate_b1_mispredict_mask = io_brupdate_b1_mispredict_mask;
  fpu.io_fcsr_rm = io_fcsr_rm;
  MicroOp fpuUop = fpu.io_resp_bits_uop;
  Bool fpuToInt = fpu.io_resp_valid && fpuUop.fu_code[9];

  FDivSqrtUnit fdiv <- mkFDivSqrtUnit;
  fdiv.reset = reset;
  fdiv.io_req_valid = io_req_valid && fu_code[7];
  fdiv.io_req_bits_uop = io_req_bits_uop;
  fdiv.io_req_bits_rs1_data = io_req_bits_rs1_data;
  fdiv.io_req_bits_rs2_data = io_req_bits_rs2_data;
  fdiv.io_req_bits_kill = io_req_bits_kill;
  fdiv.io_resp_ready = !fpu.io_resp_valid;
  fdiv.io_brupdate_b1_resolve_mask = io_brupdate_b1_resolve_mask;
  fdiv.io_brupdate_b1_mispredict_mask = io_brupdate_b1_mispredict_mask;
  fdiv.io_fcsr_rm = io_fcsr_rm;
  MicroOp fdivUop = fdiv.io_resp_bits_uop;

  -- results for the integer side, and FP store data (uopSTA = 2) as IEEE
  BranchKillableQueue#(ExeUnitResult#(65)) queue <-
    mkBranchKillableQueue(7, 1, 0);
  queue.reset = reset;
  queue.io_enq_valid = fpuToInt && fpuUop.uopc != 2;
  queue.io_enq_bits_uop = fpuUop;
  queue.io_enq_bits = {{fpu.io_resp_bits_fflags_bits_flags, fpu.io_resp_bits_fflags_bits_uop},
                       fpu.io_resp_bits_fflags_valid, 1'b0, fpu.io_resp_bits_data};
  queue.io_brupdate_b1_resolve_mask = io_brupdate_b1_resolve_mask;
  queue.io_brupdate_b1_mispredict_mask = io_brupdate_b1_mispredict_mask;
  queue.io_flush = io_req_bits_kill;

  FPIeee storeData <- mkFPIeee;
  storeData.io_in = io_req_bits_rs2_data;
  BranchKillableQueue#(ExeUnitResult#(65)) fp_sdq <-
    mkBranchKillableQueue(3, 1, 0);
  fp_sdq.reset = reset;
  fp_sdq.io_enq_valid = io_req_valid && io_req_bits_uop.uopc == 2
    && (io_brupdate_b1_mispredict_mask & io_req_bits_uop.br_mask) == 0;
  fp_sdq.io_enq_bits_uop = io_req_bits_uop;
  fp_sdq.io_enq_bits = zeroExtend(storeData.io_out);
  fp_sdq.io_brupdate_b1_resolve_mask = io_brupdate_b1_resolve_mask;
  fp_sdq.io_brupdate_b1_mispredict_mask = io_brupdate_b1_mispredict_mask;
  fp_sdq.io_flush = io_req_bits_kill;

  Arbiter#(DecoupledExeUnitResult65) resp_arb <- mkArbiter(2);
  resp_arb.io_in = vec({queue.io_deq_bits_uop, queue.io_deq_bits, queue.io_deq_valid},
                       {fp_sdq.io_deq_bits_uop, fp_sdq.io_deq_bits, fp_sdq.io_deq_valid});
  resp_arb.io_out_ready = io_ll_iresp_ready;
  Bit#(2) arbReadys = resp_arb.io;
  queue.io_deq_ready = arbReadys[0];
  fp_sdq.io_deq_ready = arbReadys[1];
  DecoupledExeUnitResult65 ll = resp_arb.io_out;

  Bool fdiv_busy = !fdiv.io_req_ready || (io_req_valid && fu_code[7]);
  Bool fpuFirst = fpu.io_resp_valid;
  MicroOp frespUop = fpuFirst ? fpuUop : fdivUop;

  method Bit#(10) io_fu_types = {queue.io_empty && fp_sdq.io_empty, 1'b0, !fdiv_busy, 7'h40};
  method Bool io_fresp_valid = (fpu.io_resp_valid || fdiv.io_resp_valid) && !fpuToInt;
  method MicroOp io_fresp_bits_uop = frespUop only {rob_idx, pdst, is_amo, uses_ldq, uses_stq, dst_rtype, fp_val};
  method Bit#(65) io_fresp_bits_data = fpuFirst ? fpu.io_resp_bits_data : fdiv.io_resp_bits_data;
  method Bool io_fresp_bits_fflags_valid =
    fpuFirst ? fpu.io_resp_bits_fflags_valid : fdiv.io_resp_bits_fflags_valid;
  method Bit#(5) io_fresp_bits_fflags_bits_uop_rob_idx =
    fpuFirst ? fpu.io_resp_bits_fflags_bits_uop.rob_idx : fdiv.io_resp_bits_fflags_bits_uop_rob_idx;
  method Bit#(5) io_fresp_bits_fflags_bits_flags =
    fpuFirst ? fpu.io_resp_bits_fflags_bits_flags : fdiv.io_resp_bits_fflags_bits_flags;
  method Bool io_ll_iresp_valid = ll.valid;
  method MicroOp io_ll_iresp_bits_uop = ll.bits_uop only {uopc, br_mask, rob_idx, stq_idx, pdst, is_amo, uses_stq, dst_rtype};
  method Bit#(65) io_ll_iresp_bits_data = ll.bits.data;
  method Bool io_ll_iresp_bits_predicated = ll.bits.predicated;
  schedule fpu.fpu.dfma.fma.preMul.schedule ≫
    fpu.fpu.dfma.fma.postMul.schedule ≫
    fpu.fpu.dfma.fma.round.schedule ≫
    fpu.fpu.sfma.fma.preMul.schedule ≫
    fpu.fpu.sfma.fma.postMul.schedule ≫
    fpu.fpu.sfma.fma.round.schedule ≫
    fpu.fpu.fpiu.conv.schedule ≫
    fpu.fpu.fpiu.narrow.schedule ≫
    fpu.fpu.fpiu.results ≫
    fpu.fpu.fpmu.narrower.schedule ≫
    fdiv.divsqrt.ds.divSqrtRecF64ToRaw.handshake ≫
    fdiv.divsqrt.ds.divSqrtRecF64ToRaw.handshakePB ≫
    fdiv.divsqrt.ds.divSqrtRecF64ToRaw.handshakePA ≫
    fdiv.divsqrt.ds.divSqrtRecF64ToRaw.accept ≫
    fdiv.divsqrt.ds.divSqrtRecF64ToRaw.mulAdd9C ≫
    fdiv.divsqrt.ds.divSqrtRecF64ToRaw.mulAdd9 ≫
    fdiv.divsqrt.ds.divSqrtRecF64ToRaw.complSigT ≫
    fdiv.divsqrt.ds.roundRawFNToRecFN.schedule ≫
    fdiv.in1_upconvert_s2d.schedule ≫
    fdiv.in2_upconvert_s2d.schedule ≫
    fdiv.downvert_d2s.schedule ≫
    interfaces
    ≫
    (fpu.fpu.dfma.fma.multiplyAdd ∥
     fpu.fpu.dfma.fma.normalize ∥
     fpu.fpu.dfma.fma.advance ∥
     fpu.fpu.dfma.capture ∥
     fpu.fpu.dfma.result ∥
     fpu.fpu.dfma.advance ∥
     fpu.fpu.sfma.fma.multiplyAdd ∥
     fpu.fpu.sfma.fma.normalize ∥
     fpu.fpu.sfma.fma.advance ∥
     fpu.fpu.sfma.capture ∥
     fpu.fpu.sfma.result ∥
     fpu.fpu.sfma.advance ∥
     fpu.fpu.fpiu.capture ∥
     fpu.fpu.fpmu.capture ∥
     fpu.fpu.fpmu.results ∥
     fpu.fpu.fpmu.advance ∥
     fpu.fpu.pad ∥
     fpu.pipeline ∥
     fdiv.divsqrt.ds.divSqrtRecF64ToRaw.counters ∥
     fdiv.divsqrt.ds.divSqrtRecF64ToRaw.stagePA ∥
     fdiv.divsqrt.ds.divSqrtRecF64ToRaw.stagePB ∥
     fdiv.divsqrt.ds.divSqrtRecF64ToRaw.stagePC ∥
     fdiv.divsqrt.ds.divSqrtRecF64ToRaw.approximate ∥
     fdiv.divsqrt.ds.divSqrtRecF64ToRaw.refine ∥
     fdiv.divsqrt.mul.s0 ∥
     fdiv.divsqrt.mul.s1 ∥
     fdiv.divsqrt.mul.s2 ∥
     fdiv.divsqrt.mul.advance ∥
     fdiv.buffer ∥
     fdiv.compute ∥
     fdiv.respond ∥
     queue.update ∥
     queue.pointers ∥
     fp_sdq.update ∥
     fp_sdq.pointers)
    ≫
    fpu.fpu.dfma.fma.clear ≫
    fpu.fpu.dfma.clear ≫
    fpu.fpu.sfma.fma.clear ≫
    fpu.fpu.sfma.clear ≫
    fpu.fpu.fpmu.clear ≫
    fpu.fpu.clear ≫
    fpu.clear ≫
    fdiv.divsqrt.ds.divSqrtRecF64ToRaw.clear ≫
    fdiv.clear;
endmodule

end Examples.Boom.FPU
