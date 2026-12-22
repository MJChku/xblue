-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.Issue.IssueUnit
open XBlue

/-
  `mkIssueUnitCollapsing#(n, nw, fp)`: BOOM's collapsing issue unit
  (`issue-unit-age-ordered.scala`), `n` slots (`mkIssueSlots`), `nw` wakeup
  ports, one dispatch and one issue per cycle.

  Collapse: slot i takes slot i+1's micro-op when some slot at or below i is
  empty (`shift(i+1)`) and that micro-op stays; it is then cleared from slot
  i+1. The top slot takes the dispatched micro-op the same way (an exception
  or fence never enters). Dispatch is ready next cycle when some slot will be
  free. Select: the lowest slot that requests and whose functional unit is
  offered (`io_fu_types_0`) is granted; with no grant the issued micro-op is
  NullMicroOp.

  Entry (`fp`): in the FP queue a store's rs1 is an integer register, not
  waited for. In the integer and memory queues a store with an integer rs2
  and an AMO address enter as two halves (state 2); a store with an FP rs2
  waits only for its address; rs3 is never waited for.
-/

namespace Examples.Boom.Issue
set_option maxHeartbeats 0
set_option maxRecDepth 100000

xblue module mkIssueUnitCollapsing#(Integer n, Integer nw, Integer fp);
  input Bool reset;
  input Bool io_dis_uops_0_valid;
  input MicroOp io_dis_uops_0_bits except {ctrl_br_type, ctrl_op1_sel, ctrl_op2_sel, ctrl_imm_sel,
    ctrl_op_fcn, ctrl_fcn_dw, ctrl_csr_cmd, ctrl_is_load, ctrl_is_sta, ctrl_is_std,
    iw_state, iw_p1_poisoned, iw_p2_poisoned, ppred, ppred_busy};
  input Vector#(nw, IssueWakeup) io_wakeup_ports;
  input Bool    io_spec_ld_wakeup_0_valid;
  input Bit#(6) io_spec_ld_wakeup_0_bits;
  input Bit#(10) io_fu_types_0;
  input Bit#(8) io_brupdate_b1_resolve_mask;
  input Bit#(8) io_brupdate_b1_mispredict_mask;
  input Bool    io_flush_pipeline;
  input Bool    io_ld_miss;

  -- the dispatched micro-op as it enters the queue
  function MicroOp fpEntry(MicroOp d) =
    (d & ~MicroOp { iw_state: 3, prs1_busy: 1, lrs1_rtype: 3 })
    | MicroOp { iw_state: 1, prs1_busy: d.uopc != 7'h02 && d.prs1_busy,
                lrs1_rtype: d.uopc == 7'h02 ? 2'd2 : d.lrs1_rtype };
  function MicroOp intEntry(MicroOp d) =
    (d & ~MicroOp { iw_state: 3, prs2_busy: 1, prs3_busy: 1, lrs2_rtype: 3 })
    | MicroOp { iw_state: d.uopc == 7'h02 && d.lrs2_rtype == 0 || d.uopc == 7'h43 ? 2'd2 : 2'd1,
                prs2_busy: !(d.uopc == 7'h02 && d.lrs2_rtype != 0) && d.prs2_busy,
                lrs2_rtype: d.uopc == 7'h02 && d.lrs2_rtype != 0 ? 2'd2 : d.lrs2_rtype };
  MicroOp entering = fp != 0 ? fpEntry(io_dis_uops_0_bits) : intEntry(io_dis_uops_0_bits);
  Bool enters = io_dis_uops_0_valid && !io_dis_uops_0_bits.exception && !io_dis_uops_0_bits.is_fence
    && !io_dis_uops_0_bits.is_fencei;

  IssueSlots slots <- mkIssueSlots(n, nw);

  function Bool bitAt(Bit#(n) x, Integer i) = ((x >> i) & 1) != 0;
  -- some slot below i is empty: what is in slot i moves down one
  function Bool shift(Integer i) = i == 0 ? False : shift(i - 1) || !bitAt(slots.valids, i - 1);
  -- slot i (the dispatched micro-op for i = n) still holds its micro-op next cycle
  function Bool stays(Integer i) = i < n ? bitAt(slots.willBeValids, i) : enters;
  function Bit#(10) fuCode(MicroOp u) = u.fu_code;
  function Bool canIssue(Integer i) =
    bitAt(slots.requests, i) && (fuCode(slots.issueUop(i)) & io_fu_types_0) != 0;
  -- some slot from lo on (cnt of them) can issue: a balanced OR
  function Bool anyCanIssue(Integer lo, Integer cnt) = cnt == 0 ? False : cnt == 1 ? canIssue(lo)
    : anyCanIssue(lo, cnt / 2) || anyCanIssue(lo + cnt / 2, cnt - cnt / 2);
  function Bool lowerCanIssue(Integer i) = anyCanIssue(0, i);
  function Bool free(Integer i) = (!stays(i) || shift(i)) && !bitAt(takes, i);
  function Bool pick(Integer k, Integer i) =
    k == 0 ? shift(i + 1) && stays(i + 1) : k == 1 ? shift(i)
    : k == 2 ? canIssue(i) && !lowerCanIssue(i) : free(i);
  function Bit#(n) bitsOf(Integer k, Integer i) = i < n ? (pick(k, i) ? 2 ** i : 0) | bitsOf(k, i + 1) : 0;
  -- this cycle's decisions, made once (`select`, then `collapse`) and read by the slots
  Wire#(Bit#(n)) grants <- mkDWire(0);
  Wire#(Bit#(n)) takes  <- mkDWire(0);
  Wire#(Bit#(n)) clears <- mkDWire(0);

  slots.reset = reset;
  slots.grant = grants;
  slots.clear = clears;
  slots.in_valid = takes;
  slots.io_brupdate_b1_resolve_mask = io_brupdate_b1_resolve_mask;
  slots.io_brupdate_b1_mispredict_mask = io_brupdate_b1_mispredict_mask;
  slots.io_kill = io_flush_pipeline;
  slots.io_ldspec_miss = io_ld_miss;
  slots.io_wakeup_ports = io_wakeup_ports;
  slots.io_spec_ld_wakeup_0_valid = io_spec_ld_wakeup_0_valid;
  slots.io_spec_ld_wakeup_0_bits = io_spec_ld_wakeup_0_bits;
  slots.io_in_uop_bits = entering;

  -- the granted slot's micro-op (grants are one-hot), else NullMicroOp
  function MicroOp issuedFrom(Integer i) = i < n
    ? (bitAt(grants, i) ? slots.issueUop(i) : issuedFrom(i + 1))
    : MicroOp { dst_rtype: 2, lrs1_rtype: 2, lrs2_rtype: 2 };

  Reg#(Bool) io_dis_uops_0_ready_REG <- mkRegU;
  method Bool io_dis_uops_0_ready = io_dis_uops_0_ready_REG;
  method Bool io_iss_valids_0 = grants != 0;
  method MicroOp io_iss_uops_0 = issuedFrom(0) except {ctrl_br_type, ctrl_op1_sel, ctrl_op2_sel,
    ctrl_imm_sel, ctrl_op_fcn, ctrl_fcn_dw, ctrl_csr_cmd, ctrl_is_load, ctrl_is_sta, ctrl_is_std};

  rule select;
    grants <= bitsOf(2, 0);
  endrule
  rule collapse;
    takes <= bitsOf(0, 0);
    clears <= bitsOf(1, 0);
  endrule
  rule dispatch_ready;
    io_dis_uops_0_ready_REG <= bitsOf(3, 0) != 0;
  endrule
  schedule select ≫ collapse ≫ interfaces ≫ dispatch_ready ≫ slots.schedule;
endmodule

-- the FP queue: two wakeup ports, no speculative load wakeups
xblue module mkIssueUnitCollapsing = IssueUnitCollapsing mkIssueUnitCollapsing(8, 2, 1)
  except {io_spec_ld_wakeup_0_valid, io_spec_ld_wakeup_0_bits, io_ld_miss,
          io_iss_uops_0_iw_p1_poisoned, io_iss_uops_0_iw_p2_poisoned};
-- the memory and integer queues
xblue module mkIssueUnitCollapsing_1 = IssueUnitCollapsing mkIssueUnitCollapsing(8, 3, 0)
  except {io_dis_uops_0_bits_prs3_busy};
xblue module mkIssueUnitCollapsing_2 = IssueUnitCollapsing mkIssueUnitCollapsing(8, 3, 0)
  except {io_dis_uops_0_bits_prs3_busy};

end Examples.Boom.Issue
