-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.MicroOp
open XBlue

/-
  BOOM's collapsing issue queue (`issue-slot.scala`, `issue-unit.scala`,
  `issue-unit-age-ordered.scala`), one dispatch and one issue per cycle.

  `mkIssueSlots#(n, nw)`: a vector of `n` issue slots with `nw` wakeup ports.
  Slot i is refilled from slot i+1 (the queue collapses towards slot 0) and
  the top slot from `io_in_uop_bits`; which slots take a micro-op this cycle
  (`in_valid`), are cleared because their micro-op moved down (`clear`) or
  issue (`grant`) is the parent's decision. A slot's state: `state` (0
  invalid, 1 whole micro-op, 2 store split in address and data), the ready
  bits of its operands `p1 p2 p3 ppred`, the speculative-load poison bits and
  the micro-op. A slot in state 2 granted with only rs1 ready sends the
  address half and stays as the data half (uopc STD, rs1 no longer used);
  with only rs2 ready it sends the data half and keeps the address half.

  `mkIssueSlot#(nw)`: one slot as Chisel's `IssueSlot` module (ports of
  `IssueSlot`/`IssueSlot_8`).

  `mkIssueUnitCollapsing#(n, nw, fp)`: the issue unit. A dispatched micro-op
  enters the top slot; every slot shifts down past the empty slots below it;
  the lowest slot that requests and whose functional unit is offered is
  granted. `fp` selects the FP queue's dispatch rule (a store's rs1 is an
  integer register, not waited for) instead of the integer/memory one (a
  store with an integer rs2 issues in two halves; an FP store waits only for
  its address). Dispatch is ready when a slot will be free (registered).
-/

xblue typedef struct { Bit#(6) bits_pdst; Bool valid; } IssueWakeup;
-- A slot's state, in three parts so that each register is written by a plain
-- choice: the control state and the micro-op fields BOOM resets, the fields that
-- change while the micro-op waits, and the rest of the micro-op (whose copies of
-- the first two parts' fields are unused).
xblue typedef struct {
  Bool p2_poisoned; Bool p1_poisoned; Bool ppred; Bool p3; Bool p2; Bool p1; Bit#(2) state;
  Bit#(7) uopc; Bit#(6) pdst; Bool bypassable; Bool uses_ldq; Bool uses_stq; Bit#(2) dst_rtype; Bool fp_val;
} IssueSlotCtl;
xblue typedef struct { Bit#(8) br_mask; Bit#(2) lrs1_rtype; Bit#(2) lrs2_rtype; } IssueSlotMods;

namespace Examples.Boom.Issue
set_option maxHeartbeats 0
set_option maxRecDepth 100000

xblue module mkIssueSlots#(Integer n, Integer nw);
  input Bool reset;
  input Bit#(n) grant;       -- slot i issues
  input Bit#(n) clear;       -- slot i's micro-op moved down
  input Bit#(n) in_valid;    -- slot i takes the micro-op above it
  input Bit#(8) io_brupdate_b1_resolve_mask;
  input Bit#(8) io_brupdate_b1_mispredict_mask;
  input Bool    io_kill;
  input Bool    io_ldspec_miss;
  input Vector#(nw, IssueWakeup) io_wakeup_ports;
  input Bool    io_spec_ld_wakeup_0_valid;
  input Bit#(6) io_spec_ld_wakeup_0_bits;
  input MicroOp io_in_uop_bits;   -- what the top slot takes

  Reg#(Vector#(n, IssueSlotCtl))  ctl  <- mkRegU;
  Reg#(Vector#(n, IssueSlotMods)) mods <- mkRegU;
  Reg#(Vector#(n, MicroOp))       uops <- mkRegU;
  Wire#(Vector#(n, MicroOp)) incoming <- mkDWire(0);

  -- bit i of x (the SV printer cannot select bit 0 of a 1-bit signal, so no `x[i]`)
  function Bool bitAt(Bit#(n) x, Integer i) = ((x >> i) & 1) != 0;

  function Bool wakesUp(IssueWakeup w, Bit#(6) prs) = w.valid && w.bits_pdst == prs;
  function Bool woken(Bit#(6) prs, Integer p) = p < nw
    ? wakesUp(io_wakeup_ports[p], prs) || woken(prs, p + 1) : False;
  function Bool specWake(Bit#(6) prs, Bit#(2) rtype) =
    io_spec_ld_wakeup_0_valid && io_spec_ld_wakeup_0_bits == prs && rtype == 0;

  function Bool killed(IssueSlotMods d) = (io_brupdate_b1_mispredict_mask & d.br_mask) != 0;
  -- a speculative wakeup of an operand turned out wrong: the grant does not count
  function Bool squash(IssueSlotCtl c) = io_ldspec_miss && (c.p1_poisoned || c.p2_poisoned);
  function Bool ready(IssueSlotCtl c) = c.p1 && c.p2 && c.ppred;
  -- granted with everything it needs: the slot empties
  function Bool vacate(IssueSlotCtl c, Bool g) = g && (c.state == 1 || c.state == 2 && ready(c));
  -- granted as half of a store; with rs1 ready the address half goes
  function Bool split(IssueSlotCtl c, Bool g) =
    !io_kill && g && c.state == 2 && !ready(c) && !squash(c);
  -- the slot empties (killed, or issued whole), or keeps the second half of a store
  function Bool drops(IssueSlotCtl c, IssueSlotMods d, Bool g) =
    io_kill || killed(d) || vacate(c, g) && !squash(c);
  function Bool halves(IssueSlotCtl c, Bool g) = g && c.state == 2 && !ready(c) && !squash(c);
  function Bit#(2) nextState(IssueSlotCtl c, IssueSlotMods d, Bool g) =
    drops(c, d, g) ? 0 : halves(c, g) ? 1 : c.state;
  function Bit#(7) heldUopc(IssueSlotCtl c, Bool g) = split(c, g) && c.p1 ? 7'd3 : c.uopc;
  function Bit#(2) heldLrs1(IssueSlotCtl c, IssueSlotMods d, Bool g) = split(c, g) && c.p1 ? 2'd2 : d.lrs1_rtype;
  function Bit#(2) heldLrs2(IssueSlotCtl c, IssueSlotMods d, Bool g) = split(c, g) && !c.p1 ? 2'd2 : d.lrs2_rtype;
  function Bit#(8) resolved(IssueSlotMods d) = d.br_mask & ~io_brupdate_b1_resolve_mask;

  -- the micro-op with the fields kept in `ctl` and `mods` put back
  function MicroOp withFields(MicroOp r, Bit#(7) uopc, Bit#(8) br_mask, Bit#(2) lrs1, Bit#(2) lrs2,
                              IssueSlotCtl c) =
    (r & ~MicroOp { uopc: 7'h7f, pdst: 6'h3f, bypassable: 1, uses_ldq: 1, uses_stq: 1, dst_rtype: 3,
                    fp_val: 1, br_mask: 8'hff, lrs1_rtype: 3, lrs2_rtype: 3,
                    iw_p1_poisoned: 1, iw_p2_poisoned: 1 })
    | MicroOp { uopc: uopc, pdst: c.pdst, bypassable: c.bypassable, uses_ldq: c.uses_ldq,
                uses_stq: c.uses_stq, dst_rtype: c.dst_rtype, fp_val: c.fp_val, br_mask: br_mask,
                lrs1_rtype: lrs1, lrs2_rtype: lrs2,
                iw_p1_poisoned: c.p1_poisoned, iw_p2_poisoned: c.p2_poisoned };
  -- what the slot below takes from this one
  function MicroOp moved(IssueSlotCtl c, IssueSlotMods d, MicroOp r, Bool g) =
    (withFields(r, heldUopc(c, g), resolved(d), heldLrs1(c, d, g), heldLrs2(c, d, g), c)
       & ~MicroOp { iw_state: 3, prs1_busy: 1, prs2_busy: 1, prs3_busy: 1, ppred_busy: 1 })
    | MicroOp { iw_state: nextState(c, d, g), prs1_busy: !c.p1, prs2_busy: !c.p2, prs3_busy: !c.p3,
                ppred_busy: !c.ppred };
  -- what the slot sends to execute: the half of a store that is ready
  function Bool storeAddr(IssueSlotCtl c) = c.state == 2 && !ready(c) && c.p1 && c.ppred;
  function Bool storeData(IssueSlotCtl c) =
    c.state == 2 && !ready(c) && !(c.p1 && c.ppred) && c.p2 && c.ppred;
  function MicroOp issued(IssueSlotCtl c, IssueSlotMods d, MicroOp r) =
    withFields(r, storeData(c) ? 7'd3 : c.uopc, d.br_mask, storeData(c) ? 2'd2 : d.lrs1_rtype,
               storeAddr(c) ? 2'd2 : d.lrs2_rtype, c);
  function Bool request(IssueSlotCtl c) =
    !io_kill && c.ppred && (c.state == 1 ? c.p1 && c.p2 && c.p3 : c.state == 2 && (c.p1 || c.p2));
  function Bool occupied(IssueSlotCtl c) = c.state != 0;
  function Bool willBeValid(IssueSlotCtl c, Bool g) = c.state != 0 && !(vacate(c, g) && !squash(c));

  -- the slot's next state, taking `u` when `take`
  function IssueSlotCtl nextCtl(IssueSlotCtl c, IssueSlotMods d, MicroOp r, Bool g, Bool clr,
                                Bool take, MicroOp u) = IssueSlotCtl {
    state: io_kill || !take && (clr || drops(c, d, g)) ? 0 : take ? u.iw_state : halves(c, g) ? 1 : c.state,
    p1: specWake(take ? u.prs1 : r.prs1, take ? u.lrs1_rtype : d.lrs1_rtype)
        || woken(take ? u.prs1 : r.prs1, 0)
        || !(io_ldspec_miss && (take ? u.iw_p1_poisoned : c.p1_poisoned)) && (take ? !u.prs1_busy : c.p1),
    p2: specWake(take ? u.prs2 : r.prs2, take ? u.lrs2_rtype : d.lrs2_rtype)
        || woken(take ? u.prs2 : r.prs2, 0)
        || !(io_ldspec_miss && (take ? u.iw_p2_poisoned : c.p2_poisoned)) && (take ? !u.prs2_busy : c.p2),
    p3: woken(take ? u.prs3 : r.prs3, 0) || (take ? !u.prs3_busy : c.p3),
    ppred: take ? !u.ppred_busy : c.ppred,
    p1_poisoned: specWake(take ? u.prs1 : r.prs1, take ? u.lrs1_rtype : d.lrs1_rtype),
    p2_poisoned: specWake(take ? u.prs2 : r.prs2, take ? u.lrs2_rtype : d.lrs2_rtype),
    uopc: take ? u.uopc : heldUopc(c, g),
    pdst: take ? u.pdst : c.pdst,
    bypassable: take ? u.bypassable : c.bypassable,
    uses_ldq: take ? u.uses_ldq : c.uses_ldq,
    uses_stq: take ? u.uses_stq : c.uses_stq,
    dst_rtype: take ? u.dst_rtype : c.dst_rtype,
    fp_val: take ? u.fp_val : c.fp_val };
  function IssueSlotMods nextMods(IssueSlotCtl c, IssueSlotMods d, Bool g, Bool take, MicroOp u) =
    IssueSlotMods {
      br_mask: take ? u.br_mask : resolved(d),
      lrs1_rtype: take ? u.lrs1_rtype : heldLrs1(c, d, g),
      lrs2_rtype: take ? u.lrs2_rtype : heldLrs2(c, d, g) };

  function Bit#(n) bitsFrom(Integer k, Integer i) = i < n
    ? (slotBit(k, i) ? 2 ** i : 0) | bitsFrom(k, i + 1) : 0;
  function Bool slotBit(Integer k, Integer i) =
    k == 0 ? occupied(ctl[i]) : k == 1 ? willBeValid(ctl[i], bitAt(grant, i)) : request(ctl[i]);
  method Bit#(n) valids       = bitsFrom(0, 0);
  method Bit#(n) willBeValids = bitsFrom(1, 0);
  method Bit#(n) requests     = bitsFrom(2, 0);
  method MicroOp issueUop(Integer i) = issued(ctl[i], mods[i], uops[i]);
  method MicroOp outUop(Integer i) = moved(ctl[i], mods[i], uops[i], bitAt(grant, i));

  rule shift;
    for (Integer i = 0; i < n; i = i + 1)
      incoming[i] <= i == n - 1 ? io_in_uop_bits : moved(ctl[i + 1], mods[i + 1], uops[i + 1], bitAt(grant, i + 1));
  endrule
  rule update;
    for (Integer i = 0; i < n; i = i + 1) begin
      ctl[i] <= nextCtl(ctl[i], mods[i], uops[i], bitAt(grant, i), bitAt(clear, i), bitAt(in_valid, i), incoming[i]);
      mods[i] <= nextMods(ctl[i], mods[i], bitAt(grant, i), bitAt(in_valid, i), incoming[i]);
      if (bitAt(in_valid, i)) uops[i] <= incoming[i];
    end
  endrule
  -- after reset a slot is empty and its micro-op's reset fields are NullMicroOp's
  rule reset_slots (reset);
    for (Integer i = 0; i < n; i = i + 1)
      ctl[i] <= IssueSlotCtl { dst_rtype: 2 };
  endrule
  schedule shift ≫ update ≫ reset_slots;
endmodule

xblue module mkIssueSlot#(Integer nw);
  input Bool reset;
  input Bool io_grant;
  input Bit#(8) io_brupdate_b1_resolve_mask;
  input Bit#(8) io_brupdate_b1_mispredict_mask;
  input Bool io_kill;
  input Bool io_clear;
  input Bool io_ldspec_miss;
  input Vector#(nw, IssueWakeup) io_wakeup_ports;
  input Bool io_spec_ld_wakeup_0_valid;
  input Bit#(6) io_spec_ld_wakeup_0_bits;
  input Bool io_in_uop_valid;
  input MicroOp io_in_uop_bits except {ctrl_br_type, ctrl_op1_sel, ctrl_op2_sel, ctrl_imm_sel,
    ctrl_op_fcn, ctrl_fcn_dw, ctrl_csr_cmd, ctrl_is_load, ctrl_is_sta, ctrl_is_std};

  IssueSlots s <- mkIssueSlots(1, nw);
  s.reset = reset;
  s.grant = io_grant;
  s.clear = io_clear;
  s.in_valid = io_in_uop_valid;
  s.io_brupdate_b1_resolve_mask = io_brupdate_b1_resolve_mask;
  s.io_brupdate_b1_mispredict_mask = io_brupdate_b1_mispredict_mask;
  s.io_kill = io_kill;
  s.io_ldspec_miss = io_ldspec_miss;
  s.io_wakeup_ports = io_wakeup_ports;
  s.io_spec_ld_wakeup_0_valid = io_spec_ld_wakeup_0_valid;
  s.io_spec_ld_wakeup_0_bits = io_spec_ld_wakeup_0_bits;
  s.io_in_uop_bits = io_in_uop_bits;

  method Bool io_valid = s.valids;
  method Bool io_will_be_valid = s.willBeValids;
  method Bool io_request = s.requests;
  method MicroOp io_out_uop = s.outUop(0) except {ctrl_br_type, ctrl_op1_sel, ctrl_op2_sel,
    ctrl_imm_sel, ctrl_op_fcn, ctrl_fcn_dw, ctrl_csr_cmd, ctrl_is_load, ctrl_is_sta, ctrl_is_std};
  method MicroOp io_uop = s.issueUop(0) except {ctrl_br_type, ctrl_op1_sel, ctrl_op2_sel,
    ctrl_imm_sel, ctrl_op_fcn, ctrl_fcn_dw, ctrl_csr_cmd, ctrl_is_load, ctrl_is_sta, ctrl_is_std};
  schedule s.schedule;
endmodule

-- the FP queue's slots: no speculative wakeups
xblue module mkIssueSlot = IssueSlot mkIssueSlot(2)
  except {io_ldspec_miss, io_spec_ld_wakeup_0_valid, io_spec_ld_wakeup_0_bits,
          io_in_uop_bits_iw_p1_poisoned, io_in_uop_bits_iw_p2_poisoned,
          io_out_uop_iw_p1_poisoned, io_out_uop_iw_p2_poisoned, io_uop_iw_p1_poisoned, io_uop_iw_p2_poisoned};
-- the integer and memory queues' slots
xblue module mkIssueSlot_8 = IssueSlot mkIssueSlot(3);

end Examples.Boom.Issue
