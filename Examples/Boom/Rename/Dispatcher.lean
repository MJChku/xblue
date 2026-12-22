-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.MicroOp
open XBlue

/-
  BOOM's `BasicDispatcher` (dispatch.scala), one wide: the renamed uop goes to
  every issue queue its `iq_type` names (queue 0 memory, 1 integer, 2
  floating point), and dispatch waits until all queues are ready.
-/
namespace Examples.Boom.Rename

xblue module mkBasicDispatcher;
  input Bool io_ren_uops_0_valid;
  input MicroOp io_ren_uops_0_bits except {
    ppred_busy, ppred, iw_p2_poisoned, iw_p1_poisoned, iw_state, ctrl_is_std, ctrl_is_sta,
    ctrl_is_load, ctrl_csr_cmd, ctrl_fcn_dw, ctrl_op_fcn, ctrl_imm_sel, ctrl_op2_sel,
    ctrl_op1_sel, ctrl_br_type};
  input Bool io_dis_uops_0_0_ready;
  input Bool io_dis_uops_1_0_ready;
  input Bool io_dis_uops_2_0_ready;

  MicroOp uop = io_ren_uops_0_bits;
  -- the uop goes to queue q when its iq_type has bit b (IQT_MEM 2, IQT_INT 1, IQT_FP 4)
  function Bool wants(Integer b) = io_ren_uops_0_valid && uop.iq_type[b];

  method Bool io_ren_uops_0_ready =
    io_dis_uops_0_0_ready && io_dis_uops_1_0_ready && io_dis_uops_2_0_ready;

  method Bool io_dis_uops_0_0_valid = wants(1);
  method MicroOp io_dis_uops_0_0_bits = uop except {
    ppred_busy, prs3_busy, ppred, iw_p2_poisoned, iw_p1_poisoned, iw_state, ctrl_is_std,
    ctrl_is_sta, ctrl_is_load, ctrl_csr_cmd, ctrl_fcn_dw, ctrl_op_fcn, ctrl_imm_sel,
    ctrl_op2_sel, ctrl_op1_sel, ctrl_br_type};
  method Bool io_dis_uops_1_0_valid = wants(0);
  method MicroOp io_dis_uops_1_0_bits = uop except {
    ppred_busy, prs3_busy, ppred, iw_p2_poisoned, iw_p1_poisoned, iw_state, ctrl_is_std,
    ctrl_is_sta, ctrl_is_load, ctrl_csr_cmd, ctrl_fcn_dw, ctrl_op_fcn, ctrl_imm_sel,
    ctrl_op2_sel, ctrl_op1_sel, ctrl_br_type};
  method Bool io_dis_uops_2_0_valid = wants(2);
  method MicroOp io_dis_uops_2_0_bits = uop except {
    ppred_busy, ppred, iw_p2_poisoned, iw_p1_poisoned, iw_state, ctrl_is_std, ctrl_is_sta,
    ctrl_is_load, ctrl_csr_cmd, ctrl_fcn_dw, ctrl_op_fcn, ctrl_imm_sel, ctrl_op2_sel,
    ctrl_op1_sel, ctrl_br_type};

  schedule interfaces;
endmodule

end Examples.Boom.Rename
