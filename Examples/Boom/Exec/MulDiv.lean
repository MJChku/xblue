-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.Exec.Ops
import Examples.Boom.MicroOp
open XBlue

/-
  rocket-chip's multiply and divide units, at BOOM's 64 bits.

  * `mkPipelinedMultiplier`: `PipelinedMultiplier(64, latency 3)`: the
    request is registered, multiplied in the second stage and the product
    passes one more register.
  * `mkMulDiv`: `MulDiv` with `mulUnroll = 1`, `divEarlyOut`: an iterative
    unit, one multiplier bit or one quotient bit per cycle. Signed operands
    are negated first (`s_neg_inputs`) and the result last (`s_neg_output`);
    a 32-bit multiply starts half way; a division skips the leading
    quotient bits it can see are zero.

  rocket's function codes: MUL 0, MULH 1, MULHSU 2, MULHU 3, DIV 4, DIVU 5,
  REM 6, REMU 7 (bits 2:0 of `fn`).

  BOOM's functional units around them (functional-unit.scala):

  * `mkPipelinedMulUnit`: a `PipelinedFunctionalUnit` of 3 stages: the
    micro-op travels beside the multiplier, killed on a mispredicted branch
    in its mask or on `kill`; resolved branches leave its mask.
  * `mkDivUnit`: an `IterativeFunctionalUnit`: the micro-op of the
    operation in flight is held while `MulDiv` iterates; a kill aborts it.

  The micro-op ports carry the fields the core reads (`except` lists the
  ones firtool removed).
-/

namespace Examples.Boom.Exec
open Examples.Boom.FPU   -- orR, sra, … (Lean calls)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

xblue module mkPipelinedMultiplier;
  input Bool     reset;
  input Bool     io_req_valid;
  input Bit#(5)  io_req_bits_fn;
  input Bool     io_req_bits_dw;
  input Bit#(64) io_req_bits_in1;
  input Bit#(64) io_req_bits_in2;

  -- stage 1: the request
  Reg#(Bool)     in_v   <- mkReg(0);
  Reg#(Bit#(5))  in_fn  <- mkRegU;
  Reg#(Bool)     in_dw  <- mkRegU;
  Reg#(Bit#(64)) in_in1 <- mkRegU;
  Reg#(Bit#(64)) in_in2 <- mkRegU;
  -- stages 2 and 3: the result
  Reg#(Bool)     res_v  <- mkReg(0);
  Reg#(Bit#(64)) res    <- mkRegU;
  Reg#(Bit#(64)) res_2  <- mkRegU;

  Bool lhsSigned = in_fn[1:0] != 3;   -- MUL, MULH, MULHSU
  Bool rhsSigned = !in_fn[1];         -- MUL, MULH
  Bit#(128) prod = {{64{lhsSigned && in_in1[63]}}, in_in1} * {{64{rhsSigned && in_in2[63]}}, in_in2};
  Bit#(64) result = in_fn[1:0] != 0 ? prod[127:64]
                  : in_dw ? prod[63:0] : signExtend(prod[31:0]);

  method Bit#(64) io_resp_bits_data = res_2;

  rule request;
    in_v <= !reset && io_req_valid;
    if (io_req_valid) begin
      in_fn <= io_req_bits_fn;  in_dw <= io_req_bits_dw;
      in_in1 <= io_req_bits_in1;  in_in2 <= io_req_bits_in2;
    end
  endrule
  rule multiply;
    res_v <= !reset && in_v;
    if (in_v) res <= result;
    if (res_v) res_2 <= res;
  endrule
  schedule request ∥ multiply;
endmodule

xblue module mkMulDiv;
  input Bool     reset;
  input Bool     io_req_valid;
  input Bit#(5)  io_req_bits_fn;
  input Bool     io_req_bits_dw;
  input Bit#(64) io_req_bits_in1;
  input Bit#(64) io_req_bits_in2;
  input Bool     io_kill;
  input Bool     io_resp_ready;

  -- s_ready 0, s_neg_inputs 1, s_mul 2, s_div 3, s_neg_output 5, s_done_mul 6, s_done_div 7
  Reg#(Bit#(3))   state     <- mkReg(0);
  Reg#(Bool)      req_dw    <- mkRegU;
  Reg#(Bit#(7))   count     <- mkRegU;
  Reg#(Bool)      neg_out   <- mkRegU;
  Reg#(Bool)      isHi      <- mkRegU;
  Reg#(Bool)      resHi     <- mkRegU;
  Reg#(Bit#(65))  divisor   <- mkRegU;
  Reg#(Bit#(130)) remainder <- mkRegU;

  -- the request
  Bit#(3) fn = io_req_bits_fn[2:0];
  Bool cmdMul    = !fn[2];
  Bool cmdHi     = fn[1] || (fn[0] && !fn[2]);       -- MULH*, REM*
  Bool lhsSigned = !fn[0] || fn[2:1] == 0;           -- MUL MULH MULHSU DIV REM
  Bool rhsSigned = fn[2:1] == 0 || (!fn[0] && fn[2]); -- MUL MULH DIV REM
  Bool halfWidth = !io_req_bits_dw;
  Bool lhs_sign = lhsSigned && (halfWidth ? io_req_bits_in1[31] : io_req_bits_in1[63]);
  Bool rhs_sign = rhsSigned && (halfWidth ? io_req_bits_in2[31] : io_req_bits_in2[63]);
  Bit#(64) lhs_in = {halfWidth ? (lhs_sign ? 32'hffffffff : 0) : io_req_bits_in1[63:32], io_req_bits_in1[31:0]};
  Bit#(64) rhs_in = {halfWidth ? (rhs_sign ? 32'hffffffff : 0) : io_req_bits_in2[63:32], io_req_bits_in2[31:0]};
  Bool req_fire = state == 0 && io_req_valid;
  Bool resp_valid = state == 6 || state == 7;

  -- remainder[128:64] - divisor, as one sum with the carry-in at bit 0
  Bit#(66) difference = {remainder[128:64], 1'b1} + {~divisor, 1'b1};
  Bit#(65) subtractor = difference[65:1];
  Bit#(64) result = resHi ? remainder[128:65] : remainder[63:0];
  Bit#(64) negated = 0 - result;

  -- s_mul: one multiplier bit (with the sign bit below the accumulator)
  Bit#(66) prod = signExtend({remainder[64], remainder[0]}) * signExtend(divisor)
                + signExtend(remainder[129:65]);
  Bit#(130) mulNext = {prod[65:1], count == 62 && neg_out, prod[0], remainder[63:1]};

  -- s_div: one quotient bit
  Bool less = subtractor[64];
  Bit#(130) divNext = {1'b0, less ? remainder[127:64] : subtractor[63:0], remainder[63:0], !less};
  -- early out: skip the quotient bits above the dividend's leading one
  function Bit#(6) log2Of(Bit#(64) x, Integer lo, Integer k) = k == 1 ? zeroExtend(x[lo + 1])
    : k == 2 ? (x[lo + 3] ? 3 : x[lo + 2] ? 2 : zeroExtend(x[lo + 1]))
    : (x[lo + 2 ** k - 1 : lo + 2 ** (k - 1)] != 0 ? 2 ** (k - 1) | log2Of(x, lo + 2 ** (k - 1), k - 1)
                                                   : log2Of(x, lo, k - 1));
  Bit#(6) eOutPos = ~(log2Of(remainder[63:0], 0, 6) - log2Of(divisor[63:0], 0, 6));
  Bool divby0 = count == 0 && !subtractor[64];
  Bool eOut = count == 0 && subtractor[64] && eOutPos != 0;   -- not divby0
  Bit#(127) earlyRem = zeroExtend(remainder[63:0]) << zeroExtend(eOutPos);

  Bool mulDone = state == 2 && count == 63;
  Bool divDone = state == 3 && count == 64;
  Bit#(32) loOut = req_dw || state[0] ? result[31:0] : result[63:32];

  method Bool     io_req_ready  = state == 0;
  method Bool     io_resp_valid = resp_valid;
  method Bit#(64) io_resp_bits_data = {req_dw ? result[63:32] : (loOut[31] ? 32'hffffffff : 0), loOut};

  rule step;
    state <= reset ? 0
           : req_fire ? (cmdMul ? 2 : lhs_sign || rhs_sign ? 1 : 3)
           : (io_resp_ready && resp_valid) || io_kill ? 0
           : divDone ? (neg_out ? 5 : 7)
           : mulDone ? 6
           : state == 5 ? 7
           : state == 1 ? 3 : state;
    if (req_fire) begin
      req_dw <= io_req_bits_dw;
      isHi <= cmdHi;
    end
    count <= req_fire ? (cmdMul && halfWidth ? 32 : 0)
           : state == 3 && eOut ? zeroExtend(eOutPos)
           : state == 2 || state == 3 ? count + 1 : count;
    neg_out <= req_fire ? (cmdHi ? lhs_sign : lhs_sign != rhs_sign)
             : !(state == 3 && divby0 && !isHi) && neg_out;
    resHi <= !req_fire && (divDone || mulDone ? isHi : state != 5 && resHi);
    divisor <= req_fire ? {rhs_sign, rhs_in}
             : state == 1 && divisor[63] ? subtractor : divisor;
    -- (a request fires only in s_ready: the divide step, on the carry path, is chosen last)
    remainder <= state == 3 ? (eOut ? zeroExtend(earlyRem) : divNext)
               : req_fire ? zeroExtend(lhs_in)
               : state == 2 ? mulNext
               : state == 5 || (state == 1 && remainder[63]) ? zeroExtend(negated)
               : remainder;
  endrule
  schedule step;
endmodule

xblue module mkPipelinedMulUnit;
  input Bool     reset;
  input Bool     io_req_valid;
  input MicroOp  io_req_bits_uop except {
    debug_tsrc, debug_fsrc, bp_xcpt_if, bp_debug_if, xcpt_ma_if, xcpt_ae_if, xcpt_pf_if,
    fp_single, fp_val, frs3_en, lrs2_rtype, lrs1_rtype, ldst_val, lrs3, lrs2, lrs1, ldst,
    ldst_is_rs1, flush_on_commit, is_unique, is_sys_pc2epc, uses_ldq, is_fencei, is_fence,
    mem_signed, mem_size, mem_cmd, exc_cause, exception, stale_pdst, ppred_busy, prs3_busy,
    prs2_busy, prs1_busy, ppred, prs3, prs2, prs1, rxq_idx, stq_idx, ldq_idx, csr_addr,
    imm_packed, taken, pc_lob, edge_inst, ftq_idx, br_tag, is_sfb, is_jal, is_jalr, is_br,
    iw_p2_poisoned, iw_p1_poisoned, iw_state, ctrl_is_std, ctrl_is_sta, ctrl_is_load,
    ctrl_csr_cmd, ctrl_imm_sel, ctrl_op2_sel, ctrl_op1_sel, ctrl_br_type, fu_code, iq_type,
    debug_pc, is_rvc, debug_inst, inst, uopc};
  input Bit#(64) io_req_bits_rs1_data;
  input Bit#(64) io_req_bits_rs2_data;
  input Bool     io_req_bits_kill;
  input Bit#(8)  io_brupdate_b1_resolve_mask;
  input Bit#(8)  io_brupdate_b1_mispredict_mask;

  PipelinedMultiplier imul <- mkPipelinedMultiplier;
  imul.reset           = reset;
  imul.io_req_valid    = io_req_valid;
  imul.io_req_bits_fn  = io_req_bits_uop.ctrl_op_fcn;
  imul.io_req_bits_dw  = io_req_bits_uop.ctrl_fcn_dw;
  imul.io_req_bits_in1 = io_req_bits_rs1_data;
  imul.io_req_bits_in2 = io_req_bits_rs2_data;

  -- the micro-op of each stage, and its live branch mask
  Reg#(Bit#(3))              valids  <- mkReg(0);
  Reg#(Vector#(3, MicroOp))  uops    <- mkRegU;
  Reg#(Vector#(3, Bit#(8)))  brMasks <- mkRegU;
  function Bool survives(Bit#(8) brMask) = (io_brupdate_b1_mispredict_mask & brMask) == 0;

  method Bool    io_resp_valid = valids[2] && survives(brMasks[2]);
  method MicroOp io_resp_bits_uop = uops[2] except {
    debug_tsrc, debug_fsrc, bp_xcpt_if, bp_debug_if, xcpt_ma_if, xcpt_ae_if, xcpt_pf_if,
    fp_single, fp_val, frs3_en, lrs2_rtype, lrs1_rtype, ldst_val, lrs3, lrs2, lrs1, ldst,
    ldst_is_rs1, flush_on_commit, is_unique, is_sys_pc2epc, uses_ldq, is_fencei, is_fence,
    mem_signed, mem_size, mem_cmd, exc_cause, exception, stale_pdst, ppred_busy, prs3_busy,
    prs2_busy, prs1_busy, ppred, prs3, prs2, prs1, rxq_idx, stq_idx, ldq_idx, csr_addr,
    imm_packed, taken, pc_lob, edge_inst, ftq_idx, br_tag, br_mask, is_sfb, is_jal, is_jalr,
    is_br, iw_p2_poisoned, iw_p1_poisoned, iw_state, ctrl_is_std, ctrl_is_sta, ctrl_is_load,
    ctrl_csr_cmd, ctrl_fcn_dw, ctrl_op_fcn, ctrl_imm_sel, ctrl_op2_sel, ctrl_op1_sel,
    ctrl_br_type, fu_code, iq_type, debug_pc, is_rvc, debug_inst, inst, uopc};
  method Bit#(64) io_resp_bits_data = imul.io_resp_bits_data;

  rule advance;
    valids[0:0] <= !reset && io_req_valid && survives(io_req_bits_uop.br_mask) && !io_req_bits_kill;
    uops[0] <= io_req_bits_uop;
    brMasks[0] <= io_req_bits_uop.br_mask & ~io_brupdate_b1_resolve_mask;
    for (Integer i = 1; i < 3; i = i + 1) begin
      valids[i:i] <= !reset && valids[i - 1] && survives(brMasks[i - 1]) && !io_req_bits_kill;
      uops[i] <= uops[i - 1];
      brMasks[i] <= brMasks[i - 1] & ~io_brupdate_b1_resolve_mask;
    end
  endrule
  schedule imul.schedule ∥ advance;
endmodule

xblue module mkDivUnit;
  input Bool     reset;
  input Bool     io_req_valid;
  input MicroOp  io_req_bits_uop except {
    debug_tsrc, debug_fsrc, bp_xcpt_if, bp_debug_if, xcpt_ma_if, xcpt_ae_if, xcpt_pf_if,
    fp_single, fp_val, frs3_en, lrs2_rtype, lrs1_rtype, ldst_val, lrs3, lrs2, lrs1, ldst,
    ldst_is_rs1, flush_on_commit, is_unique, is_sys_pc2epc, uses_ldq, is_fencei, is_fence,
    mem_signed, mem_size, mem_cmd, exc_cause, exception, stale_pdst, ppred_busy, prs3_busy,
    prs2_busy, prs1_busy, ppred, prs3, prs2, prs1, rxq_idx, stq_idx, ldq_idx, csr_addr,
    imm_packed, taken, pc_lob, edge_inst, ftq_idx, br_tag, is_sfb, is_jal, is_jalr, is_br,
    iw_p2_poisoned, iw_p1_poisoned, iw_state, ctrl_is_std, ctrl_is_sta, ctrl_is_load,
    ctrl_csr_cmd, ctrl_imm_sel, ctrl_op2_sel, ctrl_op1_sel, ctrl_br_type, fu_code, iq_type,
    debug_pc, is_rvc, debug_inst, inst, uopc};
  input Bit#(64) io_req_bits_rs1_data;
  input Bit#(64) io_req_bits_rs2_data;
  input Bool     io_req_bits_kill;
  input Bool     io_resp_ready;
  input Bit#(8)  io_brupdate_b1_resolve_mask;
  input Bit#(8)  io_brupdate_b1_mispredict_mask;

  -- the operation in flight
  Reg#(MicroOp)  r_uop        <- mkRegU;
  Reg#(Bit#(8))  r_uop_brMask <- mkRegU;

  MulDiv div <- mkMulDiv;
  Bool req_fire = div.io_req_ready && io_req_valid;
  -- a new request, or the one in flight, is killed by a mispredicted branch or `kill`
  Bit#(8) brMask = req_fire ? io_req_bits_uop.br_mask : r_uop_brMask;
  Bool do_kill = (io_brupdate_b1_mispredict_mask & brMask) != 0 || io_req_bits_kill;
  div.reset           = reset;
  div.io_req_valid    = io_req_valid && !do_kill;
  div.io_req_bits_fn  = io_req_bits_uop.ctrl_op_fcn;
  div.io_req_bits_dw  = io_req_bits_uop.ctrl_fcn_dw;
  div.io_req_bits_in1 = io_req_bits_rs1_data;
  div.io_req_bits_in2 = io_req_bits_rs2_data;
  div.io_kill         = do_kill;
  div.io_resp_ready   = io_resp_ready;

  method Bool     io_req_ready  = div.io_req_ready;
  method Bool     io_resp_valid = div.io_resp_valid && !do_kill;
  method MicroOp  io_resp_bits_uop = r_uop except {
    debug_tsrc, debug_fsrc, bp_xcpt_if, bp_debug_if, xcpt_ma_if, xcpt_ae_if, xcpt_pf_if,
    fp_single, fp_val, frs3_en, lrs2_rtype, lrs1_rtype, ldst_val, lrs3, lrs2, lrs1, ldst,
    ldst_is_rs1, flush_on_commit, is_unique, is_sys_pc2epc, uses_ldq, is_fencei, is_fence,
    mem_signed, mem_size, mem_cmd, exc_cause, exception, stale_pdst, ppred_busy, prs3_busy,
    prs2_busy, prs1_busy, ppred, prs3, prs2, prs1, rxq_idx, stq_idx, ldq_idx, csr_addr,
    imm_packed, taken, pc_lob, edge_inst, ftq_idx, br_tag, br_mask, is_sfb, is_jal, is_jalr,
    is_br, iw_p2_poisoned, iw_p1_poisoned, iw_state, ctrl_is_std, ctrl_is_sta, ctrl_is_load,
    ctrl_csr_cmd, ctrl_fcn_dw, ctrl_op_fcn, ctrl_imm_sel, ctrl_op2_sel, ctrl_op1_sel,
    ctrl_br_type, fu_code, iq_type, debug_pc, is_rvc, debug_inst, inst, uopc};
  method Bit#(64) io_resp_bits_data = div.io_resp_bits_data;

  rule capture;
    if (req_fire) r_uop <= io_req_bits_uop;
    r_uop_brMask <= brMask & ~io_brupdate_b1_resolve_mask;
  endrule
  schedule div.schedule ∥ capture;
endmodule

end Examples.Boom.Exec
