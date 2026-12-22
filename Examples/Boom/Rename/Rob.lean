-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.MicroOp
open XBlue

/-
  BOOM's reorder buffer (rob.scala), one wide: a circular buffer of
  `numEntries` uops between `rob_head` and `rob_tail`.

  * Dispatch enqueues at the tail. Each entry keeps the uop fields needed at
    commit (`rob_uop`, a vector of `RobUop`) and the state that changes later:
    one bit per entry for valid, busy, unsafe, exception and predicated
    (updated as whole vectors through one-hot entry masks), and per-entry
    fflags, branch mask and fetch source.
  * The entries at the head and at the commit index are read once a cycle,
    through mux trees on the index bits, into wires (`rule reads`).
  * Writebacks and the LSU clear busy (and unsafe); FP units post fflags.
  * The head commits when it is valid, not busy and not excepting. An
    exception at the head is thrown, the core flushes, and two cycles later
    the ROB rolls back: it walks the tail back to the head, one entry a
    cycle, so rename can restore its maps.
  * The oldest exception is kept in `r_xcpt_*` (from the LSU or from
    dispatch); a mispredict kills entries in the wrong path and moves the
    tail back to the branch.
  * `rob_pnr` (point of no return) runs ahead of the head over entries that
    can no longer throw.

  Generic in the number of entries and writeback ports; firtool's `Rob`
  drops the `predicated` bit of writeback ports 1 and 3.
-/
namespace Examples.Boom.Rename
set_option maxHeartbeats 0
set_option maxRecDepth 100000

xblue typedef struct {
  Bool bits_predicated; Bit#(6) bits_uop_pdst; Bit#(5) bits_uop_rob_idx; Bool valid;
} RobWbResp;
xblue typedef struct { Bit#(5) bits_flags; Bit#(5) bits_uop_rob_idx; Bool valid; } RobFFlags;
xblue typedef struct { Bit#(5) bits; Bool valid; } RobClrBsy;
-- the fields of a uop the ROB keeps until commit
xblue typedef struct {
  Bit#(7) uopc; Bool is_rvc; Bool is_br; Bool is_jalr; Bool is_jal; Bit#(4) ftq_idx;
  Bool edge_inst; Bit#(6) pc_lob; Bit#(6) pdst; Bit#(6) stale_pdst; Bool is_fencei;
  Bool uses_ldq; Bool uses_stq; Bool is_sys_pc2epc; Bool flush_on_commit; Bit#(6) ldst;
  Bool ldst_val; Bit#(2) dst_rtype; Bool fp_val;
} RobUop;

xblue module mkRob#(Integer numEntries, Integer numWbPorts);
  input Bool reset;
  input Bool io_enq_valids_0;
  input MicroOp io_enq_uops_0 except {
    debug_tsrc, bp_xcpt_if, bp_debug_if, xcpt_ma_if, xcpt_ae_if, xcpt_pf_if, fp_single,
    frs3_en, lrs2_rtype, lrs1_rtype, lrs3, lrs2, lrs1, ldst_is_rs1, is_amo, mem_signed,
    mem_size, mem_cmd, bypassable, ppred_busy, prs3_busy, prs2_busy, prs1_busy, ppred, prs3,
    prs2, prs1, rxq_idx, stq_idx, ldq_idx, csr_addr, imm_packed, taken, br_tag, is_sfb,
    iw_p2_poisoned, iw_p1_poisoned, iw_state, ctrl_is_std, ctrl_is_sta, ctrl_is_load,
    ctrl_csr_cmd, ctrl_fcn_dw, ctrl_op_fcn, ctrl_imm_sel, ctrl_op2_sel, ctrl_op1_sel,
    ctrl_br_type, fu_code, iq_type, debug_pc, debug_inst, inst};
  input Bool     io_enq_partial_stall;
  input Bit#(40) io_xcpt_fetch_pc;
  input Bit#(8)  io_brupdate_b1_resolve_mask;
  input Bit#(8)  io_brupdate_b1_mispredict_mask;
  input Bit#(5)  io_brupdate_b2_uop_rob_idx;
  input Bool     io_brupdate_b2_mispredict;
  input Vector#(numWbPorts, RobWbResp) io_wb_resps;
  input Vector#(2, RobClrBsy) io_lsu_clr_bsy;
  input Vector#(2, RobFFlags) io_fflags;
  input Bool     io_lxcpt_valid;
  input Bit#(8)  io_lxcpt_bits_uop_br_mask;
  input Bit#(5)  io_lxcpt_bits_uop_rob_idx;
  input Bit#(5)  io_lxcpt_bits_cause;
  input Bit#(40) io_lxcpt_bits_badvaddr;
  input Bool     io_csr_stall;

  -- rob_state: 0 reset, 1 normal, 2 rollback, 3 wait till empty
  Reg#(Bit#(2)) rob_state  <- mkReg(0);
  Reg#(Bit#(5)) rob_head   <- mkReg(0);
  Reg#(Bit#(5)) rob_tail   <- mkReg(0);
  Reg#(Bit#(5)) rob_pnr    <- mkReg(0);
  Reg#(Bool)    maybe_full <- mkReg(0);
  Reg#(Bool)    pnr_maybe_at_tail <- mkReg(0);
  Reg#(Bool)    r_partial_row <- mkReg(0);

  -- the entries
  Reg#(Vector#(numEntries, RobUop)) rob_uop <- mkRegU;
  Reg#(Bit#(numEntries)) rob_val        <- mkReg(0);
  Reg#(Bit#(numEntries)) rob_bsy        <- mkRegU;
  Reg#(Bit#(numEntries)) rob_unsafe     <- mkRegU;
  Reg#(Bit#(numEntries)) rob_exception  <- mkRegU;
  Reg#(Bit#(numEntries)) rob_predicated <- mkRegU;
  Reg#(Vector#(numEntries, Bit#(5))) rob_fflags     <- mkRegU;
  Reg#(Vector#(numEntries, Bit#(8))) rob_br_mask    <- mkRegU;
  Reg#(Vector#(numEntries, Bit#(2))) rob_debug_fsrc <- mkRegU;

  -- the oldest exception not yet thrown
  Reg#(Bool)     r_xcpt_val <- mkReg(0);
  Reg#(Bit#(8))  r_xcpt_uop_br_mask <- mkRegU;
  Reg#(Bit#(5))  r_xcpt_uop_rob_idx <- mkRegU;
  Reg#(Bit#(64)) r_xcpt_uop_exc_cause <- mkRegU;
  Reg#(Bit#(40)) r_xcpt_badvaddr <- mkRegU;
  -- the thrown exception, one and two cycles later
  Reg#(Bool) xcpt_d1 <- mkRegU;
  Reg#(Bool) xcpt_d2 <- mkRegU;
  Reg#(Bool) io_com_load_is_at_rob_head_REG <- mkRegU;

  -- the entries at the head, at com_idx (head, or tail in rollback) and at the pnr
  Wire#(RobUop)  com_uop     <- mkDWire(0);
  Wire#(Bool)    head_val    <- mkDWire(0);
  Wire#(Bool)    head_bsy    <- mkDWire(0);
  Wire#(Bool)    head_exc    <- mkDWire(0);
  Wire#(Bool)    head_ldq    <- mkDWire(0);
  Wire#(Bit#(5)) head_fflags <- mkDWire(0);
  Wire#(Bool)    com_val     <- mkDWire(0);
  Wire#(Bool)    com_pred    <- mkDWire(0);
  Wire#(Bit#(2)) com_fsrc    <- mkDWire(0);
  Wire#(Bool)    pnr_val     <- mkDWire(0);
  Wire#(Bool)    pnr_unsafe  <- mkDWire(0);
  Wire#(Bool)    pnr_exc     <- mkDWire(0);

  function Bool ldqOf(RobUop u) = u.uses_ldq;
  -- entry idx of a vector, read through a tree of 2:1 muxes on the index bits
  -- (`b` is the index bit, `lo` the first entry of the subtree)
  function Bool bitAt(Bit#(numEntries) v, Bit#(5) idx, Integer lo, Integer b) =
    b == 5 ? v[lo] : (idx[b] ? bitAt(v, idx, lo + 2 ** b, b + 1) : bitAt(v, idx, lo, b + 1));
  function RobUop uopAt(Bit#(5) idx, Integer lo, Integer b) =
    b == 5 ? rob_uop[lo] : (idx[b] ? uopAt(idx, lo + 2 ** b, b + 1) : uopAt(idx, lo, b + 1));
  function Bool uopLdqAt(Bit#(5) idx, Integer lo, Integer b) =
    b == 5 ? ldqOf(rob_uop[lo]) : (idx[b] ? uopLdqAt(idx, lo + 2 ** b, b + 1) : uopLdqAt(idx, lo, b + 1));
  function Bit#(5) fflagsAt(Bit#(5) idx, Integer lo, Integer b) =
    b == 5 ? rob_fflags[lo] : (idx[b] ? fflagsAt(idx, lo + 2 ** b, b + 1) : fflagsAt(idx, lo, b + 1));
  function Bit#(2) fsrcAt(Bit#(5) idx, Integer lo, Integer b) =
    b == 5 ? rob_debug_fsrc[lo] : (idx[b] ? fsrcAt(idx, lo + 2 ** b, b + 1) : fsrcAt(idx, lo, b + 1));
  -- (indices are 5 bits, as MicroOp.rob_idx; a tree starts at index bit 0)

  Bool rollback = rob_state == 2;
  Bit#(5) com_idx = rollback ? rob_tail : rob_head;
  RobUop comUop = com_uop;
  MicroOp enqUop = io_enq_uops_0;
  RobUop enqEntry = RobUop {
    uopc: enqUop.uopc, is_rvc: enqUop.is_rvc, is_br: enqUop.is_br, is_jalr: enqUop.is_jalr,
    is_jal: enqUop.is_jal, ftq_idx: enqUop.ftq_idx, edge_inst: enqUop.edge_inst,
    pc_lob: enqUop.pc_lob, pdst: enqUop.pdst, stale_pdst: enqUop.stale_pdst,
    is_fencei: enqUop.is_fencei, uses_ldq: enqUop.uses_ldq, uses_stq: enqUop.uses_stq,
    is_sys_pc2epc: enqUop.is_sys_pc2epc, flush_on_commit: enqUop.flush_on_commit,
    ldst: enqUop.ldst, ldst_val: enqUop.ldst_val, dst_rtype: enqUop.dst_rtype,
    fp_val: enqUop.fp_val };

  Bool headVal = head_val;
  Bool canThrow = headVal && head_exc;
  Bool blockCommit = (rob_state != 1 && rob_state != 3) || xcpt_d1 || xcpt_d2;
  Bool exceptionThrown = canThrow && !blockCommit;
  Bool willCommit = headVal && !head_bsy && !io_csr_stall && !canThrow && !blockCommit;
  Bool isMiniException = r_xcpt_uop_exc_cause == 16 || r_xcpt_uop_exc_cause == 17;
  Bool flushCommit = willCommit && comUop.flush_on_commit;
  Bool flushVal = exceptionThrown || flushCommit;
  Bool fflagsVal = willCommit && comUop.fp_val && !comUop.uses_stq;

  Bool headIsTail = rob_head == rob_tail;
  Bool full  = headIsTail && maybe_full;
  Bool empty = headIsTail && !headVal;
  Bool rbkRow = rollback && !full;
  Bool finishedRow = willCommit && !(r_partial_row && headIsTail && !maybe_full);
  -- rollback walks the tail back until the ROB is empty
  Bool rollingBack = rollback && !(headIsTail && !maybe_full);
  Bool robDeq = rollingBack || finishedRow;
  Bool doEnq = io_enq_valids_0 && !io_enq_partial_stall;
  -- the pnr passes entries that cannot throw any more
  Bool doIncPnr = !(pnr_val && (pnr_unsafe || pnr_exc))
                  && (rob_pnr != rob_tail || (full && !pnr_maybe_at_tail));

  -- per-port fields
  function Bool    wbValid(RobWbResp r) = r.valid;
  function Bit#(5) wbIdx(RobWbResp r) = r.bits_uop_rob_idx;
  function Bool    wbPred(RobWbResp r) = r.bits_predicated;
  function Bool    clrValid(RobClrBsy r) = r.valid;
  function Bit#(5) clrIdx(RobClrBsy r) = r.bits;
  function Bool    ffValid(RobFFlags r) = r.valid;
  function Bit#(5) ffIdx(RobFFlags r) = r.bits_uop_rob_idx;
  function Bit#(5) ffFlags(RobFFlags r) = r.bits_flags;

  -- one bit per entry: the entry an index names
  function Bit#(numEntries) entry(Bool valid, Bit#(5) idx) =
    valid ? (1 : Bit#(numEntries)) << zeroExtend(idx) : 0;
  function Bit#(numEntries) wbMask(Integer k) =
    entry(wbValid(io_wb_resps[k]), wbIdx(io_wb_resps[k]));
  function Bit#(numEntries) wbMasks(Integer k) = k < 0 ? 0 : wbMask(k) | wbMasks(k - 1);
  function Bit#(numEntries) ffMask(Integer k) = entry(ffValid(io_fflags[k]), ffIdx(io_fflags[k]));
  function Bit#(numEntries) clrMask(Integer k) =
    entry(clrValid(io_lsu_clr_bsy[k]), clrIdx(io_lsu_clr_bsy[k]));
  function Bool killed(Integer i) = (io_brupdate_b1_mispredict_mask & rob_br_mask[i]) != 0;
  function Bit#(numEntries) killedFrom(Integer i) =
    i == numEntries ? 0 : (killed(i) ? 2 ** i : 0) | killedFrom(i + 1);

  Bit#(numEntries) enqMask = entry(io_enq_valids_0, rob_tail);
  -- entries a writeback or a store completion leaves not busy
  Bit#(numEntries) doneMask = wbMasks(numWbPorts - 1) | clrMask(0) | clrMask(1);
  Bit#(numEntries) rbkMask = entry(rbkRow, com_idx);
  Bool unsafeEnq = enqUop.uses_ldq || (enqUop.uses_stq && !enqUop.is_fence)
                   || enqUop.is_br || enqUop.is_jalr;
  -- the predicated bits after enqueue and writeback ports 0 .. k (the last one wins)
  function Bit#(numEntries) predicated(Integer k) =
    k < 0 ? rob_predicated & ~enqMask
          : (predicated(k - 1) & ~wbMask(k)) | (wbPred(io_wb_resps[k]) ? wbMask(k) : 0);

  method Bit#(5) io_rob_tail_idx = rob_tail;
  method Bit#(5) io_rob_head_idx = rob_head;
  method Bool    io_commit_valids_0 = willCommit;
  method Bool    io_commit_arch_valids_0 = willCommit && !com_pred;
  method MicroOp io_commit_uops_0 = MicroOp {
      is_br: comUop.is_br, is_jalr: comUop.is_jalr, is_jal: comUop.is_jal,
      ftq_idx: comUop.ftq_idx, pdst: comUop.pdst, stale_pdst: comUop.stale_pdst,
      is_fencei: comUop.is_fencei, uses_ldq: comUop.uses_ldq, uses_stq: comUop.uses_stq,
      ldst: comUop.ldst, ldst_val: comUop.ldst_val, dst_rtype: comUop.dst_rtype,
      debug_fsrc: io_brupdate_b2_mispredict && io_brupdate_b2_uop_rob_idx == com_idx ? 3 : com_fsrc }
    except {
    debug_tsrc, bp_xcpt_if, bp_debug_if, xcpt_ma_if, xcpt_ae_if, xcpt_pf_if, fp_single,
    fp_val, frs3_en, lrs2_rtype, lrs1_rtype, lrs3, lrs2, lrs1, ldst_is_rs1, flush_on_commit,
    is_unique, is_sys_pc2epc, is_amo, is_fence, mem_signed, mem_size, mem_cmd, bypassable,
    exc_cause, exception, ppred_busy, prs3_busy, prs2_busy, prs1_busy, ppred, prs3, prs2,
    prs1, rxq_idx, stq_idx, ldq_idx, rob_idx, csr_addr, imm_packed, taken, pc_lob,
    edge_inst, br_tag, br_mask, is_sfb, iw_p2_poisoned, iw_p1_poisoned, iw_state,
    ctrl_is_std, ctrl_is_sta, ctrl_is_load, ctrl_csr_cmd, ctrl_fcn_dw, ctrl_op_fcn,
    ctrl_imm_sel, ctrl_op2_sel, ctrl_op1_sel, ctrl_br_type, fu_code, iq_type, debug_pc,
    is_rvc, debug_inst, inst, uopc};
  method Bool    io_commit_fflags_valid = fflagsVal;
  method Bit#(5) io_commit_fflags_bits = fflagsVal ? head_fflags : 0;
  method Bool    io_commit_rbk_valids_0 = rbkRow && com_val;
  method Bool    io_commit_rollback = rollback;
  method Bool    io_com_load_is_at_rob_head = io_com_load_is_at_rob_head_REG;
  method Bool    io_com_xcpt_valid = exceptionThrown && !isMiniException;
  method Bit#(4)  io_com_xcpt_bits_ftq_idx = comUop.ftq_idx;
  method Bool     io_com_xcpt_bits_edge_inst = comUop.edge_inst;
  method Bit#(6)  io_com_xcpt_bits_pc_lob = comUop.pc_lob;
  method Bit#(64) io_com_xcpt_bits_cause = r_xcpt_uop_exc_cause;
  method Bit#(64) io_com_xcpt_bits_badvaddr = signExtend(r_xcpt_badvaddr);
  method Bool     io_flush_valid = flushVal;
  method Bit#(4)  io_flush_bits_ftq_idx = comUop.ftq_idx;
  method Bool     io_flush_bits_edge_inst = comUop.edge_inst;
  method Bool     io_flush_bits_is_rvc = comUop.is_rvc;
  method Bit#(6)  io_flush_bits_pc_lob = comUop.pc_lob;
  -- FLUSH_REFETCH 2, FLUSH_NEXT 4, FLUSH_EXCEPT 1, FLUSH_ERET 3 (uopERET 0x6A)
  method Bit#(3)  io_flush_bits_flush_typ =
    !flushVal ? 0
    : flushCommit && comUop.uopc == 7'h6A ? 3
    : exceptionThrown && !isMiniException ? 1
    : exceptionThrown || (headVal && comUop.is_sys_pc2epc) ? 2 : 4;
  method Bool io_empty = empty;
  method Bool io_ready = rob_state == 1 && !full && !r_xcpt_val;
  method Bool io_flush_frontend = r_xcpt_val;

  rule reads;
    com_uop <= uopAt(com_idx, 0, 0);
    head_val <= bitAt(rob_val, rob_head, 0, 0);
    head_bsy <= bitAt(rob_bsy, rob_head, 0, 0);
    head_exc <= bitAt(rob_exception, rob_head, 0, 0);
    head_ldq <= uopLdqAt(rob_head, 0, 0);
    head_fflags <= fflagsAt(rob_head, 0, 0);
    com_val <= bitAt(rob_val, com_idx, 0, 0);
    com_pred <= bitAt(rob_predicated, com_idx, 0, 0);
    com_fsrc <= fsrcAt(com_idx, 0, 0);
    pnr_val <= bitAt(rob_val, rob_pnr, 0, 0);
    pnr_unsafe <= bitAt(rob_unsafe, rob_pnr, 0, 0);
    pnr_exc <= bitAt(rob_exception, rob_pnr, 0, 0);
  endrule

  rule flags;
    rob_val <= reset ? 0
      : (rob_val | enqMask) & ~(entry(willCommit, rob_head) | killedFrom(0) | rbkMask);
    rob_bsy <= ((rob_bsy & ~enqMask) | (enqUop.is_fence || enqUop.is_fencei ? 0 : enqMask)) & ~doneMask;
    rob_unsafe <= ((rob_unsafe & ~enqMask) | (unsafeEnq ? enqMask : 0)) & ~doneMask;
    rob_exception <= ((rob_exception & ~enqMask) | (enqUop.exception ? enqMask : 0)
                      | entry(io_lxcpt_valid, io_lxcpt_bits_uop_rob_idx)) & ~rbkMask;
    rob_predicated <= predicated(numWbPorts - 1);
  endrule

  rule entries;
    for (Integer i = 0; i < numEntries; i = i + 1) begin
      if (enqMask[i]) rob_uop[i] <= enqEntry;
      rob_fflags[i] <= ffMask(1)[i] ? ffFlags(io_fflags[1])
        : ffMask(0)[i] ? ffFlags(io_fflags[0])
        : enqMask[i] ? 0 : rob_fflags[i];
      -- resolved branches leave the mask of a live entry
      rob_br_mask[i] <= killed(i) || !rob_val[i]
        ? (enqMask[i] ? enqUop.br_mask : rob_br_mask[i])
        : rob_br_mask[i] & ~io_brupdate_b1_resolve_mask;
      -- a mispredicted branch is marked as fetched from the backend (BSRC_C 3)
      rob_debug_fsrc[i] <= io_brupdate_b2_mispredict && io_brupdate_b2_uop_rob_idx == i ? 3
        : enqMask[i] ? enqUop.debug_fsrc : rob_debug_fsrc[i];
    end
  endrule

  rule pointers;
    -- the next state, bit by bit (0 -> 1; 1 -> 2 after an exception, 3 for a
    -- unique uop; 2 -> 1 when empty; 3 -> 2 after an exception, 1 when empty)
    let s = rob_state;
    let uniqueEnq = io_enq_valids_0 && enqUop.is_unique;
    rob_state <= reset ? 0 : {
      (s == 1 && (xcpt_d2 || uniqueEnq)) || (s == 2 && !empty) || (s == 3 && (xcpt_d1 || !empty)),
      s == 0 || (s == 1 && !xcpt_d2) || (s == 2 && empty) || (s == 3 && !xcpt_d1) };
    rob_head <= reset ? 0 : finishedRow ? rob_head + 1 : rob_head;
    rob_tail <= reset ? 0
      : rollingBack ? rob_tail - 1
      : rollback ? rob_tail
      : io_brupdate_b2_mispredict ? io_brupdate_b2_uop_rob_idx + 1
      : doEnq ? rob_tail + 1 : rob_tail;
    rob_pnr <= reset ? 0
      : empty && io_enq_valids_0 ? rob_head
      : (rob_state == 1 || rob_state == 3) && doIncPnr ? rob_pnr + 1 : rob_pnr;
    maybe_full <= !reset && ((!robDeq && ((!(rollback || io_brupdate_b2_mispredict) && doEnq) || maybe_full))
                             || io_brupdate_b1_mispredict_mask != 0);
    pnr_maybe_at_tail <= !reset && !robDeq && (doIncPnr || pnr_maybe_at_tail);
    r_partial_row <= reset ? False : io_enq_valids_0 ? io_enq_partial_stall : r_partial_row;
    xcpt_d1 <= exceptionThrown;
    xcpt_d2 <= xcpt_d1;
    io_com_load_is_at_rob_head_REG <= head_ldq && !willCommit;
  endrule

  -- a uop with branch mask m survives this cycle's mispredict
  function Bool live(Bit#(8) m) = (io_brupdate_b1_mispredict_mask & m) == 0;

  -- keep the oldest exception: from the LSU if it is older, else from dispatch
  rule exceptions;
    let older = !r_xcpt_val
      || ((io_lxcpt_bits_uop_rob_idx < r_xcpt_uop_rob_idx) ^ (io_lxcpt_bits_uop_rob_idx < rob_head)
          ^ (r_xcpt_uop_rob_idx < rob_head));
    -- what would be kept if nothing is flushed (a flush clears it anyway)
    let lxcpt = rob_state != 2 && io_lxcpt_valid && older;
    let enqXcpt = rob_state != 2 && !io_lxcpt_valid && !r_xcpt_val && io_enq_valids_0 && enqUop.exception;
    let takeL = !flushVal && lxcpt;
    let takeE = !flushVal && enqXcpt;
    let brMask = takeL ? io_lxcpt_bits_uop_br_mask : takeE ? enqUop.br_mask : r_xcpt_uop_br_mask;
    r_xcpt_val <= !reset && !flushVal
      && (lxcpt ? live(io_lxcpt_bits_uop_br_mask)
          : enqXcpt ? live(enqUop.br_mask) : r_xcpt_val && live(r_xcpt_uop_br_mask));
    r_xcpt_uop_br_mask <= brMask & ~io_brupdate_b1_resolve_mask;
    if (takeL) begin
      r_xcpt_uop_rob_idx <= io_lxcpt_bits_uop_rob_idx;
      r_xcpt_uop_exc_cause <= zeroExtend(io_lxcpt_bits_cause);
      r_xcpt_badvaddr <= io_lxcpt_bits_badvaddr;
    end else if (takeE) begin
      r_xcpt_uop_rob_idx <= enqUop.rob_idx;
      r_xcpt_uop_exc_cause <= enqUop.exc_cause;
      r_xcpt_badvaddr <= {io_xcpt_fetch_pc[39:6], enqUop.pc_lob};
    end
  endrule

  schedule reads ≫ interfaces ≫ (flags ∥ entries ∥ pointers ∥ exceptions);
endmodule

xblue module mkRob = Rob mkRob(32, 4)
  except {io_wb_resps_1_bits_predicated, io_wb_resps_3_bits_predicated};

end Examples.Boom.Rename
