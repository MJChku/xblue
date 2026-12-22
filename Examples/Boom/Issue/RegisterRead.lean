-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.Issue.RRDecode
open XBlue

/-
  `mkRegisterRead#(lanes, kinds, w, nOps, nb)`: BOOM's register-read stage
  (`register-read.scala`): issue → read → execute. Lane i decodes with
  `mkRRDecodes` table `kinds` digit i and reads its operands from
  register-file ports i·nOps … (the file answers the next cycle); the decoded
  micro-op waits a cycle beside them, then the operands are latched for
  execution, replaced by a bypassed result where one of the `nb` bypass ports
  writes the integer register being read (x0 reads 0). A misspeculated branch
  or a pipeline kill drops the micro-op.
-/

xblue typedef struct { Bit#(6) addr; } RRReadAddr;
xblue typedef struct { Bit#(w) data; } RRReadData#(numeric type w);
xblue typedef struct {
  Bit#(64) bits_data; Bit#(2) bits_uop_dst_rtype; Bit#(6) bits_uop_pdst; Bool valid;
} RRBypass;
-- packed as the registers that hold it: operands rs3 … rs1 above the micro-op, valid lowest
xblue typedef struct {
  Bit#(w) bits_rs3_data; Bit#(w) bits_rs2_data; Bit#(w) bits_rs1_data; MicroOp bits_uop; Bool valid;
} ExeReq#(numeric type w);
xblue typedef struct {
  Vector#(lanes, ExeReq#(w)) exe_reqs; Vector#(ports, RRReadAddr) rf_read_ports;
} RegisterReadOut#(numeric type lanes, numeric type ports, numeric type w);

namespace Examples.Boom.Issue
set_option maxHeartbeats 0
set_option maxRecDepth 100000

xblue module mkRegisterRead#(Integer lanes, Integer kinds, numeric type w, Integer nOps, Integer nb);
  input Bool reset;
  input Vector#(lanes, Bool) io_iss_valids;
  input Vector#(lanes, MicroOp) io_iss_uops;
  input Vector#(TMul#(lanes, nOps), RRReadData#(w)) io_rf_read_ports;
  input Vector#(nb, RRBypass) io_bypass;
  input Bool io_kill;
  input Bit#(8) io_brupdate_b1_resolve_mask;
  input Bit#(8) io_brupdate_b1_mispredict_mask;

  RRDecodes dec <- mkRRDecodes(lanes, kinds);
  dec.io_iss_uops = io_iss_uops;

  -- register read: the decoded micro-op waits for the register file
  Reg#(Bit#(lanes)) rrd_valids <- mkRegU;
  Reg#(Vector#(lanes, MicroOp)) rrd_uops <- mkRegU;
  Reg#(Vector#(lanes, Bit#(3))) rrd_x0 <- mkRegU;   -- operand k reads p0
  -- execute
  Reg#(Bit#(lanes)) exe_valids <- mkReg(0);
  Reg#(Vector#(lanes, MicroOp)) exe_uops <- mkRegU;
  Reg#(Vector#(lanes, Vector#(3, Bit#(w)))) exe_data <- mkRegU;   -- rs1, rs2, rs3

  -- bit i of x (the SV printer cannot select bit 0 of a 1-bit signal, so no `x[i]`)
  function Bool bitAt(Bit#(lanes) x, Integer i) = ((x >> i) & 1) != 0;
  function Bool issValid(Integer l) = bitAt(io_iss_valids, l);
  function Bool killedBy(MicroOp u) = (io_brupdate_b1_mispredict_mask & u.br_mask) != 0;
  function Bit#(8) brMaskOf(MicroOp u) = u.br_mask;
  function MicroOp resolved(MicroOp u) =
    (u & ~MicroOp { br_mask: 8'hff }) | MicroOp { br_mask: u.br_mask & ~io_brupdate_b1_resolve_mask };
  function Bit#(6) prs(MicroOp u, Integer k) = k == 0 ? u.prs1 : k == 1 ? u.prs2 : u.prs3;
  function Bit#(2) lrsType(MicroOp u, Integer k) = k == 0 ? u.lrs1_rtype : u.lrs2_rtype;

  -- the outputs: lane l's request (an ExeReq, valid lowest) and the read addresses
  function Bit#(TMul#(TMul#(lanes, nOps), 6)) addrsFrom(Integer l, Integer k) = l < lanes
    ? (k < nOps ? (zeroExtend(prs(io_iss_uops[l], k)) << (6 * (l * nOps + k))) | addrsFrom(l, k + 1)
                : addrsFrom(l + 1, 0))
    : 0;
  function Bit#(TMul#(lanes, TAdd#(TMul#(3, w), 390))) reqsFrom(Integer l) = l < lanes
    ? (zeroExtend({exe_data[l], exe_uops[l], bitAt(exe_valids, l)}) << (l * (3 * w + 390))) | reqsFrom(l + 1)
    : 0;
  method RegisterReadOut#(lanes, TMul#(lanes, nOps), w) io = {reqsFrom(0), addrsFrom(0, 0)};

  -- bypass port b writes the integer register operand k of `u` reads
  function Bool bypassHit(RRBypass b, MicroOp u, Integer k) =
    b.valid && b.bits_uop_pdst == prs(u, k) && b.bits_uop_dst_rtype == 0 && lrsType(u, k) == 0
    && prs(u, k) != 0;
  function Bit#(64) bypassData(RRBypass b) = b.bits_data;
  function Bit#(w) rfData(RRReadData#(w) d) = d.data;
  function Bit#(w) operand(Integer l, Integer k, Integer b) = b < nb
    ? (bypassHit(io_bypass[b], rrd_uops[l], k) ? zeroExtend(bypassData(io_bypass[b])) : operand(l, k, b + 1))
    : (x0At(rrd_x0[l], k) ? 0 : rfData(io_rf_read_ports[l * nOps + k]));
  function Bool x0At(Bit#(3) x, Integer k) = x[k];
  function Bit#(w) operandIf(Integer l, Integer k) = k < nOps ? operand(l, k, 0) : 0;
  function Bool rrdKill(Integer l) = io_kill || killedBy(rrd_uops[l]);

  rule advance;
    for (Integer l = 0; l < lanes; l = l + 1) begin
      rrd_valids[l] <= issValid(l) && !killedBy(dec.rrdUop(l));
      rrd_uops[l] <= resolved(dec.rrdUop(l) & ~MicroOp { iw_p1_poisoned: 1, iw_p2_poisoned: 1 });
      rrd_x0[l] <= { prs(io_iss_uops[l], 2) == 0, prs(io_iss_uops[l], 1) == 0, prs(io_iss_uops[l], 0) == 0 };
      exe_valids[l] <= !rrdKill(l) && bitAt(rrd_valids, l);
      -- a dropped micro-op leaves NullMicroOp (its branch mask still resolves)
      exe_uops[l] <= resolved(rrdKill(l) ? MicroOp { br_mask: brMaskOf(rrd_uops[l]), dst_rtype: 2 } : rrd_uops[l]);
      exe_data[l] <= vec(operandIf(l, 0), operandIf(l, 1), operandIf(l, 2));
    end
  endrule
  rule reset_valids (reset);
    exe_valids <= 0;
  endrule
  schedule advance ≫ reset_valids;
endmodule

-- the FP unit: one lane, three operands, no bypasses
xblue module mkRegisterRead = RegisterRead mkRegisterRead(1, 0, 65, 3, 1) except {
  io_iss_uops_0_ctrl_br_type, io_iss_uops_0_ctrl_op1_sel, io_iss_uops_0_ctrl_op2_sel,
  io_iss_uops_0_ctrl_imm_sel, io_iss_uops_0_ctrl_op_fcn, io_iss_uops_0_ctrl_fcn_dw,
  io_iss_uops_0_ctrl_csr_cmd, io_iss_uops_0_ctrl_is_load, io_iss_uops_0_ctrl_is_sta,
  io_iss_uops_0_ctrl_is_std, io_iss_uops_0_iw_p1_poisoned, io_iss_uops_0_iw_p2_poisoned,
  io_bypass_0_valid, io_bypass_0_bits_uop_pdst, io_bypass_0_bits_uop_dst_rtype,
  io_bypass_0_bits_data};
-- the integer side: the memory lane and the integer lane, two operands, three bypasses
xblue module mkRegisterRead_1 = RegisterRead mkRegisterRead(2, 0x21, 64, 2, 3) except {
  io_iss_uops_0_ctrl_br_type, io_iss_uops_0_ctrl_op1_sel, io_iss_uops_0_ctrl_op2_sel,
  io_iss_uops_0_ctrl_imm_sel, io_iss_uops_0_ctrl_op_fcn, io_iss_uops_0_ctrl_fcn_dw,
  io_iss_uops_0_ctrl_csr_cmd, io_iss_uops_0_ctrl_is_load, io_iss_uops_0_ctrl_is_sta,
  io_iss_uops_0_ctrl_is_std, io_iss_uops_0_iw_p1_poisoned, io_iss_uops_0_iw_p2_poisoned,
  io_iss_uops_1_ctrl_br_type, io_iss_uops_1_ctrl_op1_sel, io_iss_uops_1_ctrl_op2_sel,
  io_iss_uops_1_ctrl_imm_sel, io_iss_uops_1_ctrl_op_fcn, io_iss_uops_1_ctrl_fcn_dw,
  io_iss_uops_1_ctrl_csr_cmd, io_iss_uops_1_ctrl_is_load, io_iss_uops_1_ctrl_is_sta,
  io_iss_uops_1_ctrl_is_std, io_iss_uops_1_iw_p1_poisoned, io_iss_uops_1_iw_p2_poisoned,
  io_exe_reqs_0_bits_rs3_data, io_exe_reqs_0_bits_uop_iw_p1_poisoned,
  io_exe_reqs_0_bits_uop_iw_p2_poisoned, io_exe_reqs_1_bits_rs3_data,
  io_exe_reqs_1_bits_uop_iw_p1_poisoned, io_exe_reqs_1_bits_uop_iw_p2_poisoned};

end Examples.Boom.Issue
