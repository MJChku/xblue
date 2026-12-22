-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.Exec.Bundles
import Examples.Boom.Exec.Ops
open XBlue

/-
  BOOM's `BranchKillableQueue(gen, entries, flush_fn, flow)` (util.scala),
  generic in its depth, its payload type `t` and two options:

  * `flow` = 1: an empty queue hands an arriving entry straight to a ready
    consumer (`io_deq_*` show the enqueue side, and nothing is stored).
  * `flushLoadsOnly` = 1: `io_flush` kills only entries whose micro-op
    `uses_ldq` (the MSHR file's response queue); 0: it kills every entry.

  Each entry keeps its micro-op in registers and its payload in an entry
  register (firtool's `ram_<entries>x<bits>` macro, written at the enqueue
  pointer and read combinationally at the dequeue pointer). An entry whose
  branch mask meets a mispredicted branch, or a flushed one, turns invalid in
  place; an invalid head is dropped without waiting for `io_deq_ready`.
  Resolved branches leave the masks of live entries every cycle.

  Pointers wrap after the last entry, so `entries` need not be a power of
  two. Heads are read through a tree on the pointer's bits; a pointer value
  past the last entry never occurs, and reads the last entry (so that
  branch of the tree folds away).
-/

namespace Examples.Boom.Exec
open Examples.Boom.FPU   -- orR, sra, … (Lean calls)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- firtool's register-array macro `ram_<n>x<w>`: one write port on W0_clk, a
-- combinational read (undefined when R0_en is low or the row does not exist;
-- here 0, as Verilator reads them)
xblue module mkRamMacro#(Integer entries, numeric type w);
  input Clock    W0_clk;
  input Bool     R0_clk;
  input Bit#(TLog#(entries)) R0_addr;
  input Bool     R0_en;
  input Bit#(TLog#(entries)) W0_addr;
  input Bool     W0_en;
  input Bit#(w)  W0_data;

  Reg#(Vector#(entries, Bit#(w))) memory <- mkRegU;
  -- row `a`, through a tree on its bits (k bits left, from row s)
  function Bit#(w) rowBy(Bit#(TLog#(entries)) a, Integer k, Integer s) = k == 0
    ? (s < entries ? memory[s] : 0)
    : (a[k - 1] ? rowBy(a, k - 1, s + 2 ** (k - 1)) : rowBy(a, k - 1, s));
  Bit#(w) row = rowBy(R0_addr, clog2(entries), 0);

  method Bit#(w) R0_data = R0_en ? row : 0;
  rule write;
    for (Integer i = 0; i < entries; i = i + 1)
      if (W0_en && W0_addr == i) memory[i] <= W0_data;
  endrule
  schedule write;
endmodule

xblue module mkRam_5x77 = RamMacro mkRamMacro(5, 77);
xblue module mkRam_7x77 = RamMacro mkRamMacro(7, 77);
xblue module mkRam_3x77 = RamMacro mkRamMacro(3, 77);

xblue module mkBranchKillableQueue#(Integer entries, Integer flow, Integer flushLoadsOnly, type t);
  input Bool    reset;
  input Bool    io_enq_valid;
  input MicroOp io_enq_bits_uop;
  input t       io_enq_bits;
  input Bool    io_deq_ready;
  input Bit#(8) io_brupdate_b1_resolve_mask;
  input Bit#(8) io_brupdate_b1_mispredict_mask;
  input Bool    io_flush;

  Reg#(Bit#(entries))              valids  <- mkReg(0);
  Reg#(Vector#(entries, MicroOp))  uops    <- mkRegU;
  Reg#(Vector#(entries, Bit#(8)))  brMasks <- mkRegU;   -- the live branch mask of each entry
  Reg#(Vector#(entries, t))        ram     <- mkRegU;
  Reg#(Bit#(TLog#(entries)))       enq_ptr <- mkReg(0);
  Reg#(Bit#(TLog#(entries)))       deq_ptr <- mkReg(0);
  Reg#(Bool)                       maybe_full <- mkReg(0);

  -- entry `p`'s state, through a tree on the pointer's bits (k bits left, from entry s)
  function Bool validBy(Bit#(TLog#(entries)) p, Integer k, Integer s) = k == 0
    ? (s < entries ? valids[s] : valids[entries - 1])
    : (p[k - 1] ? validBy(p, k - 1, s + 2 ** (k - 1)) : validBy(p, k - 1, s));
  function MicroOp uopBy(Bit#(TLog#(entries)) p, Integer k, Integer s) = k == 0
    ? (s < entries ? uops[s] : uops[entries - 1])
    : (p[k - 1] ? uopBy(p, k - 1, s + 2 ** (k - 1)) : uopBy(p, k - 1, s));
  function Bit#(8) brMaskBy(Bit#(TLog#(entries)) p, Integer k, Integer s) = k == 0
    ? (s < entries ? brMasks[s] : brMasks[entries - 1])
    : (p[k - 1] ? brMaskBy(p, k - 1, s + 2 ** (k - 1)) : brMaskBy(p, k - 1, s));
  function t dataBy(Bit#(TLog#(entries)) p, Integer k, Integer s) = k == 0
    ? (s < entries ? ram[s] : ram[entries - 1])
    : (p[k - 1] ? dataBy(p, k - 1, s + 2 ** (k - 1)) : dataBy(p, k - 1, s));
  Integer ptrBits = clog2(entries);

  -- the options, as values (`?:` on a compile-time condition keeps one side)
  Bool flows    = flow == 1 ? True : False;
  Bool flushAll = flushLoadsOnly == 0 ? True : False;
  -- an entry survives a cycle unless a mispredicted branch or a flush kills it
  function Bool survives(Bit#(8) brMask, Bool usesLdq) =
    (io_brupdate_b1_mispredict_mask & brMask) == 0
    && !(io_flush && (flushAll || usesLdq));
  function Bit#(TLog#(entries)) next(Bit#(TLog#(entries)) p) = p == entries - 1 ? 0 : p + 1;

  -- the micro-op with another branch mask (MicroOp.br_mask is bits 164:157)
  function MicroOp withBrMask(MicroOp u, Bit#(8) m) = {u[388:165], m, u[156:0]};
  Bool ptr_match = enq_ptr == deq_ptr;
  Bool empty     = ptr_match && !maybe_full;
  Bool full      = ptr_match && maybe_full;
  Bool flowing   = flows && empty;
  Bool    headValid  = validBy(deq_ptr, ptrBits, 0);
  MicroOp headUop    = uopBy(deq_ptr, ptrBits, 0);
  Bit#(8) headBrMask = brMaskBy(deq_ptr, ptrBits, 0);
  -- an entry taken straight through is not stored
  Bool do_enq = !full && io_enq_valid && !(flowing && io_deq_ready);
  -- a killed or already-invalid head leaves without a handshake
  Bool do_deq = (io_deq_ready || !headValid) && !empty;

  method Bool    io_enq_ready = !full;
  method Bool    io_deq_valid = flowing ? io_enq_valid
                              : !empty && headValid && survives(headBrMask, headUop.uses_ldq);
  method MicroOp io_deq_bits_uop = withBrMask(flowing ? io_enq_bits_uop : headUop,
    (flowing ? io_enq_bits_uop.br_mask : headBrMask) & ~io_brupdate_b1_resolve_mask);
  method t       io_deq_bits  = flowing ? io_enq_bits : dataBy(deq_ptr, ptrBits, 0);
  method Bool    io_empty     = empty;

  rule update;
    for (Integer i = 0; i < entries; i = i + 1) begin
      let enqHere = do_enq && enq_ptr == i;
      let brMask  = brMasks[i];
      valids[i:i] <= !reset && !(do_deq && deq_ptr == i)
                     && (enqHere || (valids[i] && survives(brMask, uops[i].uses_ldq)));
      -- resolved branches leave the mask of every live entry
      brMasks[i] <= enqHere ? io_enq_bits_uop.br_mask & ~io_brupdate_b1_resolve_mask
                                  : valids[i] ? brMask & ~io_brupdate_b1_resolve_mask : brMask;
      if (enqHere) begin
        uops[i] <= io_enq_bits_uop;
        ram[i] <= io_enq_bits;
      end
    end
  endrule
  rule pointers;
    enq_ptr    <= reset ? 0 : do_enq ? next(enq_ptr) : enq_ptr;
    deq_ptr    <= reset ? 0 : do_deq ? next(deq_ptr) : deq_ptr;
    maybe_full <= reset ? False : do_enq != do_deq ? do_enq : maybe_full;
  endrule
  schedule update ∥ pointers;
endmodule

-- BOOM's three response queues of execution units: flow-through, every entry flushed,
-- 65-bit data. firtool keeps only the fields the
-- consumer reads: the lists below are the outputs it removed, and the inputs it dropped.
xblue module mkBranchKillableQueue_3 = BranchKillableQueue#(ExeUnitResult#(65))
  mkBranchKillableQueue(5, 1, 0) except {
  io_enq_bits_predicated, io_deq_bits_uop_debug_tsrc, io_deq_bits_uop_debug_fsrc,
  io_deq_bits_uop_bp_xcpt_if, io_deq_bits_uop_bp_debug_if, io_deq_bits_uop_xcpt_ma_if,
  io_deq_bits_uop_xcpt_ae_if, io_deq_bits_uop_xcpt_pf_if, io_deq_bits_uop_fp_single,
  io_deq_bits_uop_frs3_en, io_deq_bits_uop_lrs2_rtype, io_deq_bits_uop_lrs1_rtype,
  io_deq_bits_uop_ldst_val, io_deq_bits_uop_lrs3, io_deq_bits_uop_lrs2, io_deq_bits_uop_lrs1,
  io_deq_bits_uop_ldst, io_deq_bits_uop_ldst_is_rs1, io_deq_bits_uop_flush_on_commit,
  io_deq_bits_uop_is_unique, io_deq_bits_uop_is_sys_pc2epc, io_deq_bits_uop_uses_ldq,
  io_deq_bits_uop_is_fencei, io_deq_bits_uop_is_fence, io_deq_bits_uop_mem_signed,
  io_deq_bits_uop_mem_size, io_deq_bits_uop_mem_cmd, io_deq_bits_uop_bypassable,
  io_deq_bits_uop_exc_cause, io_deq_bits_uop_exception, io_deq_bits_uop_stale_pdst,
  io_deq_bits_uop_ppred_busy, io_deq_bits_uop_prs3_busy, io_deq_bits_uop_prs2_busy,
  io_deq_bits_uop_prs1_busy, io_deq_bits_uop_ppred, io_deq_bits_uop_prs3, io_deq_bits_uop_prs2,
  io_deq_bits_uop_prs1, io_deq_bits_uop_rxq_idx, io_deq_bits_uop_ldq_idx,
  io_deq_bits_uop_csr_addr, io_deq_bits_uop_imm_packed, io_deq_bits_uop_taken,
  io_deq_bits_uop_pc_lob, io_deq_bits_uop_edge_inst, io_deq_bits_uop_ftq_idx,
  io_deq_bits_uop_br_tag, io_deq_bits_uop_is_sfb, io_deq_bits_uop_is_jal,
  io_deq_bits_uop_is_jalr, io_deq_bits_uop_is_br, io_deq_bits_uop_iw_p2_poisoned,
  io_deq_bits_uop_iw_p1_poisoned, io_deq_bits_uop_iw_state, io_deq_bits_uop_ctrl_is_std,
  io_deq_bits_uop_ctrl_is_sta, io_deq_bits_uop_ctrl_is_load, io_deq_bits_uop_ctrl_csr_cmd,
  io_deq_bits_uop_ctrl_fcn_dw, io_deq_bits_uop_ctrl_op_fcn, io_deq_bits_uop_ctrl_imm_sel,
  io_deq_bits_uop_ctrl_op2_sel, io_deq_bits_uop_ctrl_op1_sel, io_deq_bits_uop_ctrl_br_type,
  io_deq_bits_uop_fu_code, io_deq_bits_uop_iq_type, io_deq_bits_uop_debug_pc,
  io_deq_bits_uop_is_rvc, io_deq_bits_uop_debug_inst, io_deq_bits_uop_inst,
  io_deq_bits_fflags_bits_uop_debug_tsrc, io_deq_bits_fflags_bits_uop_debug_fsrc,
  io_deq_bits_fflags_bits_uop_bp_xcpt_if, io_deq_bits_fflags_bits_uop_bp_debug_if,
  io_deq_bits_fflags_bits_uop_xcpt_ma_if, io_deq_bits_fflags_bits_uop_xcpt_ae_if,
  io_deq_bits_fflags_bits_uop_xcpt_pf_if, io_deq_bits_fflags_bits_uop_fp_single,
  io_deq_bits_fflags_bits_uop_fp_val, io_deq_bits_fflags_bits_uop_frs3_en,
  io_deq_bits_fflags_bits_uop_lrs2_rtype, io_deq_bits_fflags_bits_uop_lrs1_rtype,
  io_deq_bits_fflags_bits_uop_dst_rtype, io_deq_bits_fflags_bits_uop_ldst_val,
  io_deq_bits_fflags_bits_uop_lrs3, io_deq_bits_fflags_bits_uop_lrs2,
  io_deq_bits_fflags_bits_uop_lrs1, io_deq_bits_fflags_bits_uop_ldst,
  io_deq_bits_fflags_bits_uop_ldst_is_rs1, io_deq_bits_fflags_bits_uop_flush_on_commit,
  io_deq_bits_fflags_bits_uop_is_unique, io_deq_bits_fflags_bits_uop_is_sys_pc2epc,
  io_deq_bits_fflags_bits_uop_uses_stq, io_deq_bits_fflags_bits_uop_uses_ldq,
  io_deq_bits_fflags_bits_uop_is_amo, io_deq_bits_fflags_bits_uop_is_fencei,
  io_deq_bits_fflags_bits_uop_is_fence, io_deq_bits_fflags_bits_uop_mem_signed,
  io_deq_bits_fflags_bits_uop_mem_size, io_deq_bits_fflags_bits_uop_mem_cmd,
  io_deq_bits_fflags_bits_uop_bypassable, io_deq_bits_fflags_bits_uop_exc_cause,
  io_deq_bits_fflags_bits_uop_exception, io_deq_bits_fflags_bits_uop_stale_pdst,
  io_deq_bits_fflags_bits_uop_ppred_busy, io_deq_bits_fflags_bits_uop_prs3_busy,
  io_deq_bits_fflags_bits_uop_prs2_busy, io_deq_bits_fflags_bits_uop_prs1_busy,
  io_deq_bits_fflags_bits_uop_ppred, io_deq_bits_fflags_bits_uop_prs3,
  io_deq_bits_fflags_bits_uop_prs2, io_deq_bits_fflags_bits_uop_prs1,
  io_deq_bits_fflags_bits_uop_pdst, io_deq_bits_fflags_bits_uop_rxq_idx,
  io_deq_bits_fflags_bits_uop_stq_idx, io_deq_bits_fflags_bits_uop_ldq_idx,
  io_deq_bits_fflags_bits_uop_csr_addr, io_deq_bits_fflags_bits_uop_imm_packed,
  io_deq_bits_fflags_bits_uop_taken, io_deq_bits_fflags_bits_uop_pc_lob,
  io_deq_bits_fflags_bits_uop_edge_inst, io_deq_bits_fflags_bits_uop_ftq_idx,
  io_deq_bits_fflags_bits_uop_br_tag, io_deq_bits_fflags_bits_uop_br_mask,
  io_deq_bits_fflags_bits_uop_is_sfb, io_deq_bits_fflags_bits_uop_is_jal,
  io_deq_bits_fflags_bits_uop_is_jalr, io_deq_bits_fflags_bits_uop_is_br,
  io_deq_bits_fflags_bits_uop_iw_p2_poisoned, io_deq_bits_fflags_bits_uop_iw_p1_poisoned,
  io_deq_bits_fflags_bits_uop_iw_state, io_deq_bits_fflags_bits_uop_ctrl_is_std,
  io_deq_bits_fflags_bits_uop_ctrl_is_sta, io_deq_bits_fflags_bits_uop_ctrl_is_load,
  io_deq_bits_fflags_bits_uop_ctrl_csr_cmd, io_deq_bits_fflags_bits_uop_ctrl_fcn_dw,
  io_deq_bits_fflags_bits_uop_ctrl_op_fcn, io_deq_bits_fflags_bits_uop_ctrl_imm_sel,
  io_deq_bits_fflags_bits_uop_ctrl_op2_sel, io_deq_bits_fflags_bits_uop_ctrl_op1_sel,
  io_deq_bits_fflags_bits_uop_ctrl_br_type, io_deq_bits_fflags_bits_uop_fu_code,
  io_deq_bits_fflags_bits_uop_iq_type, io_deq_bits_fflags_bits_uop_debug_pc,
  io_deq_bits_fflags_bits_uop_is_rvc, io_deq_bits_fflags_bits_uop_debug_inst,
  io_deq_bits_fflags_bits_uop_inst, io_deq_bits_fflags_bits_uop_uopc};
xblue module mkBranchKillableQueue_4 = BranchKillableQueue#(ExeUnitResult#(65))
  mkBranchKillableQueue(7, 1, 0) except {
  io_enq_bits_predicated, io_deq_bits_uop_debug_tsrc, io_deq_bits_uop_debug_fsrc,
  io_deq_bits_uop_bp_xcpt_if, io_deq_bits_uop_bp_debug_if, io_deq_bits_uop_xcpt_ma_if,
  io_deq_bits_uop_xcpt_ae_if, io_deq_bits_uop_xcpt_pf_if, io_deq_bits_uop_fp_single,
  io_deq_bits_uop_frs3_en, io_deq_bits_uop_lrs2_rtype, io_deq_bits_uop_lrs1_rtype,
  io_deq_bits_uop_ldst_val, io_deq_bits_uop_lrs3, io_deq_bits_uop_lrs2, io_deq_bits_uop_lrs1,
  io_deq_bits_uop_ldst, io_deq_bits_uop_ldst_is_rs1, io_deq_bits_uop_flush_on_commit,
  io_deq_bits_uop_is_unique, io_deq_bits_uop_is_sys_pc2epc, io_deq_bits_uop_uses_ldq,
  io_deq_bits_uop_is_fencei, io_deq_bits_uop_is_fence, io_deq_bits_uop_mem_signed,
  io_deq_bits_uop_mem_size, io_deq_bits_uop_mem_cmd, io_deq_bits_uop_bypassable,
  io_deq_bits_uop_exc_cause, io_deq_bits_uop_exception, io_deq_bits_uop_stale_pdst,
  io_deq_bits_uop_ppred_busy, io_deq_bits_uop_prs3_busy, io_deq_bits_uop_prs2_busy,
  io_deq_bits_uop_prs1_busy, io_deq_bits_uop_ppred, io_deq_bits_uop_prs3, io_deq_bits_uop_prs2,
  io_deq_bits_uop_prs1, io_deq_bits_uop_rxq_idx, io_deq_bits_uop_ldq_idx,
  io_deq_bits_uop_csr_addr, io_deq_bits_uop_imm_packed, io_deq_bits_uop_taken,
  io_deq_bits_uop_pc_lob, io_deq_bits_uop_edge_inst, io_deq_bits_uop_ftq_idx,
  io_deq_bits_uop_br_tag, io_deq_bits_uop_is_sfb, io_deq_bits_uop_is_jal,
  io_deq_bits_uop_is_jalr, io_deq_bits_uop_is_br, io_deq_bits_uop_iw_p2_poisoned,
  io_deq_bits_uop_iw_p1_poisoned, io_deq_bits_uop_iw_state, io_deq_bits_uop_ctrl_is_std,
  io_deq_bits_uop_ctrl_is_sta, io_deq_bits_uop_ctrl_is_load, io_deq_bits_uop_ctrl_csr_cmd,
  io_deq_bits_uop_ctrl_fcn_dw, io_deq_bits_uop_ctrl_op_fcn, io_deq_bits_uop_ctrl_imm_sel,
  io_deq_bits_uop_ctrl_op2_sel, io_deq_bits_uop_ctrl_op1_sel, io_deq_bits_uop_ctrl_br_type,
  io_deq_bits_uop_fu_code, io_deq_bits_uop_iq_type, io_deq_bits_uop_debug_pc,
  io_deq_bits_uop_is_rvc, io_deq_bits_uop_debug_inst, io_deq_bits_uop_inst,
  io_deq_bits_fflags_bits_uop_debug_tsrc, io_deq_bits_fflags_bits_uop_debug_fsrc,
  io_deq_bits_fflags_bits_uop_bp_xcpt_if, io_deq_bits_fflags_bits_uop_bp_debug_if,
  io_deq_bits_fflags_bits_uop_xcpt_ma_if, io_deq_bits_fflags_bits_uop_xcpt_ae_if,
  io_deq_bits_fflags_bits_uop_xcpt_pf_if, io_deq_bits_fflags_bits_uop_fp_single,
  io_deq_bits_fflags_bits_uop_fp_val, io_deq_bits_fflags_bits_uop_frs3_en,
  io_deq_bits_fflags_bits_uop_lrs2_rtype, io_deq_bits_fflags_bits_uop_lrs1_rtype,
  io_deq_bits_fflags_bits_uop_dst_rtype, io_deq_bits_fflags_bits_uop_ldst_val,
  io_deq_bits_fflags_bits_uop_lrs3, io_deq_bits_fflags_bits_uop_lrs2,
  io_deq_bits_fflags_bits_uop_lrs1, io_deq_bits_fflags_bits_uop_ldst,
  io_deq_bits_fflags_bits_uop_ldst_is_rs1, io_deq_bits_fflags_bits_uop_flush_on_commit,
  io_deq_bits_fflags_bits_uop_is_unique, io_deq_bits_fflags_bits_uop_is_sys_pc2epc,
  io_deq_bits_fflags_bits_uop_uses_stq, io_deq_bits_fflags_bits_uop_uses_ldq,
  io_deq_bits_fflags_bits_uop_is_amo, io_deq_bits_fflags_bits_uop_is_fencei,
  io_deq_bits_fflags_bits_uop_is_fence, io_deq_bits_fflags_bits_uop_mem_signed,
  io_deq_bits_fflags_bits_uop_mem_size, io_deq_bits_fflags_bits_uop_mem_cmd,
  io_deq_bits_fflags_bits_uop_bypassable, io_deq_bits_fflags_bits_uop_exc_cause,
  io_deq_bits_fflags_bits_uop_exception, io_deq_bits_fflags_bits_uop_stale_pdst,
  io_deq_bits_fflags_bits_uop_ppred_busy, io_deq_bits_fflags_bits_uop_prs3_busy,
  io_deq_bits_fflags_bits_uop_prs2_busy, io_deq_bits_fflags_bits_uop_prs1_busy,
  io_deq_bits_fflags_bits_uop_ppred, io_deq_bits_fflags_bits_uop_prs3,
  io_deq_bits_fflags_bits_uop_prs2, io_deq_bits_fflags_bits_uop_prs1,
  io_deq_bits_fflags_bits_uop_pdst, io_deq_bits_fflags_bits_uop_rxq_idx,
  io_deq_bits_fflags_bits_uop_stq_idx, io_deq_bits_fflags_bits_uop_ldq_idx,
  io_deq_bits_fflags_bits_uop_csr_addr, io_deq_bits_fflags_bits_uop_imm_packed,
  io_deq_bits_fflags_bits_uop_taken, io_deq_bits_fflags_bits_uop_pc_lob,
  io_deq_bits_fflags_bits_uop_edge_inst, io_deq_bits_fflags_bits_uop_ftq_idx,
  io_deq_bits_fflags_bits_uop_br_tag, io_deq_bits_fflags_bits_uop_br_mask,
  io_deq_bits_fflags_bits_uop_is_sfb, io_deq_bits_fflags_bits_uop_is_jal,
  io_deq_bits_fflags_bits_uop_is_jalr, io_deq_bits_fflags_bits_uop_is_br,
  io_deq_bits_fflags_bits_uop_iw_p2_poisoned, io_deq_bits_fflags_bits_uop_iw_p1_poisoned,
  io_deq_bits_fflags_bits_uop_iw_state, io_deq_bits_fflags_bits_uop_ctrl_is_std,
  io_deq_bits_fflags_bits_uop_ctrl_is_sta, io_deq_bits_fflags_bits_uop_ctrl_is_load,
  io_deq_bits_fflags_bits_uop_ctrl_csr_cmd, io_deq_bits_fflags_bits_uop_ctrl_fcn_dw,
  io_deq_bits_fflags_bits_uop_ctrl_op_fcn, io_deq_bits_fflags_bits_uop_ctrl_imm_sel,
  io_deq_bits_fflags_bits_uop_ctrl_op2_sel, io_deq_bits_fflags_bits_uop_ctrl_op1_sel,
  io_deq_bits_fflags_bits_uop_ctrl_br_type, io_deq_bits_fflags_bits_uop_fu_code,
  io_deq_bits_fflags_bits_uop_iq_type, io_deq_bits_fflags_bits_uop_debug_pc,
  io_deq_bits_fflags_bits_uop_is_rvc, io_deq_bits_fflags_bits_uop_debug_inst,
  io_deq_bits_fflags_bits_uop_inst, io_deq_bits_fflags_bits_uop_uopc};
xblue module mkBranchKillableQueue_5 = BranchKillableQueue#(ExeUnitResult#(65))
  mkBranchKillableQueue(3, 1, 0) except {
  io_enq_bits_predicated, io_enq_bits_fflags_valid, io_enq_bits_fflags_bits_flags,
  io_enq_bits_fflags_bits_uop_debug_tsrc, io_enq_bits_fflags_bits_uop_debug_fsrc,
  io_enq_bits_fflags_bits_uop_bp_xcpt_if, io_enq_bits_fflags_bits_uop_bp_debug_if,
  io_enq_bits_fflags_bits_uop_xcpt_ma_if, io_enq_bits_fflags_bits_uop_xcpt_ae_if,
  io_enq_bits_fflags_bits_uop_xcpt_pf_if, io_enq_bits_fflags_bits_uop_fp_single,
  io_enq_bits_fflags_bits_uop_fp_val, io_enq_bits_fflags_bits_uop_frs3_en,
  io_enq_bits_fflags_bits_uop_lrs2_rtype, io_enq_bits_fflags_bits_uop_lrs1_rtype,
  io_enq_bits_fflags_bits_uop_dst_rtype, io_enq_bits_fflags_bits_uop_ldst_val,
  io_enq_bits_fflags_bits_uop_lrs3, io_enq_bits_fflags_bits_uop_lrs2,
  io_enq_bits_fflags_bits_uop_lrs1, io_enq_bits_fflags_bits_uop_ldst,
  io_enq_bits_fflags_bits_uop_ldst_is_rs1, io_enq_bits_fflags_bits_uop_flush_on_commit,
  io_enq_bits_fflags_bits_uop_is_unique, io_enq_bits_fflags_bits_uop_is_sys_pc2epc,
  io_enq_bits_fflags_bits_uop_uses_stq, io_enq_bits_fflags_bits_uop_uses_ldq,
  io_enq_bits_fflags_bits_uop_is_amo, io_enq_bits_fflags_bits_uop_is_fencei,
  io_enq_bits_fflags_bits_uop_is_fence, io_enq_bits_fflags_bits_uop_mem_signed,
  io_enq_bits_fflags_bits_uop_mem_size, io_enq_bits_fflags_bits_uop_mem_cmd,
  io_enq_bits_fflags_bits_uop_bypassable, io_enq_bits_fflags_bits_uop_exc_cause,
  io_enq_bits_fflags_bits_uop_exception, io_enq_bits_fflags_bits_uop_stale_pdst,
  io_enq_bits_fflags_bits_uop_ppred_busy, io_enq_bits_fflags_bits_uop_prs3_busy,
  io_enq_bits_fflags_bits_uop_prs2_busy, io_enq_bits_fflags_bits_uop_prs1_busy,
  io_enq_bits_fflags_bits_uop_ppred, io_enq_bits_fflags_bits_uop_prs3,
  io_enq_bits_fflags_bits_uop_prs2, io_enq_bits_fflags_bits_uop_prs1,
  io_enq_bits_fflags_bits_uop_pdst, io_enq_bits_fflags_bits_uop_rxq_idx,
  io_enq_bits_fflags_bits_uop_stq_idx, io_enq_bits_fflags_bits_uop_ldq_idx,
  io_enq_bits_fflags_bits_uop_rob_idx, io_enq_bits_fflags_bits_uop_csr_addr,
  io_enq_bits_fflags_bits_uop_imm_packed, io_enq_bits_fflags_bits_uop_taken,
  io_enq_bits_fflags_bits_uop_pc_lob, io_enq_bits_fflags_bits_uop_edge_inst,
  io_enq_bits_fflags_bits_uop_ftq_idx, io_enq_bits_fflags_bits_uop_br_tag,
  io_enq_bits_fflags_bits_uop_br_mask, io_enq_bits_fflags_bits_uop_is_sfb,
  io_enq_bits_fflags_bits_uop_is_jal, io_enq_bits_fflags_bits_uop_is_jalr,
  io_enq_bits_fflags_bits_uop_is_br, io_enq_bits_fflags_bits_uop_iw_p2_poisoned,
  io_enq_bits_fflags_bits_uop_iw_p1_poisoned, io_enq_bits_fflags_bits_uop_iw_state,
  io_enq_bits_fflags_bits_uop_ctrl_is_std, io_enq_bits_fflags_bits_uop_ctrl_is_sta,
  io_enq_bits_fflags_bits_uop_ctrl_is_load, io_enq_bits_fflags_bits_uop_ctrl_csr_cmd,
  io_enq_bits_fflags_bits_uop_ctrl_fcn_dw, io_enq_bits_fflags_bits_uop_ctrl_op_fcn,
  io_enq_bits_fflags_bits_uop_ctrl_imm_sel, io_enq_bits_fflags_bits_uop_ctrl_op2_sel,
  io_enq_bits_fflags_bits_uop_ctrl_op1_sel, io_enq_bits_fflags_bits_uop_ctrl_br_type,
  io_enq_bits_fflags_bits_uop_fu_code, io_enq_bits_fflags_bits_uop_iq_type,
  io_enq_bits_fflags_bits_uop_debug_pc, io_enq_bits_fflags_bits_uop_is_rvc,
  io_enq_bits_fflags_bits_uop_debug_inst, io_enq_bits_fflags_bits_uop_inst,
  io_enq_bits_fflags_bits_uop_uopc, io_deq_bits_uop_debug_tsrc, io_deq_bits_uop_debug_fsrc,
  io_deq_bits_uop_bp_xcpt_if, io_deq_bits_uop_bp_debug_if, io_deq_bits_uop_xcpt_ma_if,
  io_deq_bits_uop_xcpt_ae_if, io_deq_bits_uop_xcpt_pf_if, io_deq_bits_uop_fp_single,
  io_deq_bits_uop_frs3_en, io_deq_bits_uop_lrs2_rtype, io_deq_bits_uop_lrs1_rtype,
  io_deq_bits_uop_ldst_val, io_deq_bits_uop_lrs3, io_deq_bits_uop_lrs2, io_deq_bits_uop_lrs1,
  io_deq_bits_uop_ldst, io_deq_bits_uop_ldst_is_rs1, io_deq_bits_uop_flush_on_commit,
  io_deq_bits_uop_is_unique, io_deq_bits_uop_is_sys_pc2epc, io_deq_bits_uop_uses_ldq,
  io_deq_bits_uop_is_fencei, io_deq_bits_uop_is_fence, io_deq_bits_uop_mem_signed,
  io_deq_bits_uop_mem_size, io_deq_bits_uop_mem_cmd, io_deq_bits_uop_bypassable,
  io_deq_bits_uop_exc_cause, io_deq_bits_uop_exception, io_deq_bits_uop_stale_pdst,
  io_deq_bits_uop_ppred_busy, io_deq_bits_uop_prs3_busy, io_deq_bits_uop_prs2_busy,
  io_deq_bits_uop_prs1_busy, io_deq_bits_uop_ppred, io_deq_bits_uop_prs3, io_deq_bits_uop_prs2,
  io_deq_bits_uop_prs1, io_deq_bits_uop_rxq_idx, io_deq_bits_uop_ldq_idx,
  io_deq_bits_uop_csr_addr, io_deq_bits_uop_imm_packed, io_deq_bits_uop_taken,
  io_deq_bits_uop_pc_lob, io_deq_bits_uop_edge_inst, io_deq_bits_uop_ftq_idx,
  io_deq_bits_uop_br_tag, io_deq_bits_uop_is_sfb, io_deq_bits_uop_is_jal,
  io_deq_bits_uop_is_jalr, io_deq_bits_uop_is_br, io_deq_bits_uop_iw_p2_poisoned,
  io_deq_bits_uop_iw_p1_poisoned, io_deq_bits_uop_iw_state, io_deq_bits_uop_ctrl_is_std,
  io_deq_bits_uop_ctrl_is_sta, io_deq_bits_uop_ctrl_is_load, io_deq_bits_uop_ctrl_csr_cmd,
  io_deq_bits_uop_ctrl_fcn_dw, io_deq_bits_uop_ctrl_op_fcn, io_deq_bits_uop_ctrl_imm_sel,
  io_deq_bits_uop_ctrl_op2_sel, io_deq_bits_uop_ctrl_op1_sel, io_deq_bits_uop_ctrl_br_type,
  io_deq_bits_uop_fu_code, io_deq_bits_uop_iq_type, io_deq_bits_uop_debug_pc,
  io_deq_bits_uop_is_rvc, io_deq_bits_uop_debug_inst, io_deq_bits_uop_inst,
  io_deq_bits_fflags_bits_uop_debug_tsrc, io_deq_bits_fflags_bits_uop_debug_fsrc,
  io_deq_bits_fflags_bits_uop_bp_xcpt_if, io_deq_bits_fflags_bits_uop_bp_debug_if,
  io_deq_bits_fflags_bits_uop_xcpt_ma_if, io_deq_bits_fflags_bits_uop_xcpt_ae_if,
  io_deq_bits_fflags_bits_uop_xcpt_pf_if, io_deq_bits_fflags_bits_uop_fp_single,
  io_deq_bits_fflags_bits_uop_fp_val, io_deq_bits_fflags_bits_uop_frs3_en,
  io_deq_bits_fflags_bits_uop_lrs2_rtype, io_deq_bits_fflags_bits_uop_lrs1_rtype,
  io_deq_bits_fflags_bits_uop_dst_rtype, io_deq_bits_fflags_bits_uop_ldst_val,
  io_deq_bits_fflags_bits_uop_lrs3, io_deq_bits_fflags_bits_uop_lrs2,
  io_deq_bits_fflags_bits_uop_lrs1, io_deq_bits_fflags_bits_uop_ldst,
  io_deq_bits_fflags_bits_uop_ldst_is_rs1, io_deq_bits_fflags_bits_uop_flush_on_commit,
  io_deq_bits_fflags_bits_uop_is_unique, io_deq_bits_fflags_bits_uop_is_sys_pc2epc,
  io_deq_bits_fflags_bits_uop_uses_stq, io_deq_bits_fflags_bits_uop_uses_ldq,
  io_deq_bits_fflags_bits_uop_is_amo, io_deq_bits_fflags_bits_uop_is_fencei,
  io_deq_bits_fflags_bits_uop_is_fence, io_deq_bits_fflags_bits_uop_mem_signed,
  io_deq_bits_fflags_bits_uop_mem_size, io_deq_bits_fflags_bits_uop_mem_cmd,
  io_deq_bits_fflags_bits_uop_bypassable, io_deq_bits_fflags_bits_uop_exc_cause,
  io_deq_bits_fflags_bits_uop_exception, io_deq_bits_fflags_bits_uop_stale_pdst,
  io_deq_bits_fflags_bits_uop_ppred_busy, io_deq_bits_fflags_bits_uop_prs3_busy,
  io_deq_bits_fflags_bits_uop_prs2_busy, io_deq_bits_fflags_bits_uop_prs1_busy,
  io_deq_bits_fflags_bits_uop_ppred, io_deq_bits_fflags_bits_uop_prs3,
  io_deq_bits_fflags_bits_uop_prs2, io_deq_bits_fflags_bits_uop_prs1,
  io_deq_bits_fflags_bits_uop_pdst, io_deq_bits_fflags_bits_uop_rxq_idx,
  io_deq_bits_fflags_bits_uop_stq_idx, io_deq_bits_fflags_bits_uop_ldq_idx,
  io_deq_bits_fflags_bits_uop_csr_addr, io_deq_bits_fflags_bits_uop_imm_packed,
  io_deq_bits_fflags_bits_uop_taken, io_deq_bits_fflags_bits_uop_pc_lob,
  io_deq_bits_fflags_bits_uop_edge_inst, io_deq_bits_fflags_bits_uop_ftq_idx,
  io_deq_bits_fflags_bits_uop_br_tag, io_deq_bits_fflags_bits_uop_br_mask,
  io_deq_bits_fflags_bits_uop_is_sfb, io_deq_bits_fflags_bits_uop_is_jal,
  io_deq_bits_fflags_bits_uop_is_jalr, io_deq_bits_fflags_bits_uop_is_br,
  io_deq_bits_fflags_bits_uop_iw_p2_poisoned, io_deq_bits_fflags_bits_uop_iw_p1_poisoned,
  io_deq_bits_fflags_bits_uop_iw_state, io_deq_bits_fflags_bits_uop_ctrl_is_std,
  io_deq_bits_fflags_bits_uop_ctrl_is_sta, io_deq_bits_fflags_bits_uop_ctrl_is_load,
  io_deq_bits_fflags_bits_uop_ctrl_csr_cmd, io_deq_bits_fflags_bits_uop_ctrl_fcn_dw,
  io_deq_bits_fflags_bits_uop_ctrl_op_fcn, io_deq_bits_fflags_bits_uop_ctrl_imm_sel,
  io_deq_bits_fflags_bits_uop_ctrl_op2_sel, io_deq_bits_fflags_bits_uop_ctrl_op1_sel,
  io_deq_bits_fflags_bits_uop_ctrl_br_type, io_deq_bits_fflags_bits_uop_fu_code,
  io_deq_bits_fflags_bits_uop_iq_type, io_deq_bits_fflags_bits_uop_debug_pc,
  io_deq_bits_fflags_bits_uop_is_rvc, io_deq_bits_fflags_bits_uop_debug_inst,
  io_deq_bits_fflags_bits_uop_inst, io_deq_bits_fflags_bits_uop_uopc};

end Examples.Boom.Exec
