-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.BSV
open XBlue

/-
  BOOM's rename busy table (`rename-busytable.scala`), one bit per physical
  register: set when a renamed uop allocates its destination, cleared when a
  writeback of that register is seen. Reads see the table as it was at the
  start of the cycle (BOOM's `bypass = false`).

  One generic module, `mkRenameBusyTable#(numPregs, numWbPorts)`; the integer
  table has no third source operand.
-/
namespace Examples.Boom.Rename

xblue module mkRenameBusyTable#(Integer numPregs, Integer numWbPorts);
  input Bool reset;
  input Bit#(6) io_ren_uops_0_pdst;
  input Bit#(6) io_ren_uops_0_prs1;
  input Bit#(6) io_ren_uops_0_prs2;
  input Bit#(6) io_ren_uops_0_prs3;
  input Bool    io_rebusy_reqs_0;
  input Vector#(numWbPorts, Bit#(6)) io_wb_pdsts;
  input Vector#(numWbPorts, Bool)    io_wb_valids;

  Reg#(Bit#(numPregs)) busy_table <- mkReg(0);

  -- the one-hot mask of physical register p (zero when p is out of range)
  function Bit#(numPregs) oneHot(Bit#(6) p) = (1 : Bit#(numPregs)) << zeroExtend(p);
  -- registers written back this cycle
  function Bit#(numPregs) written(Integer i) =
    i < 0 ? 0 : (io_wb_valids[i] ? oneHot(io_wb_pdsts[i]) : 0) | written(i - 1);

  method Bool io_busy_resps_0_prs1_busy = busy_table[io_ren_uops_0_prs1];
  method Bool io_busy_resps_0_prs2_busy = busy_table[io_ren_uops_0_prs2];
  method Bool io_busy_resps_0_prs3_busy = busy_table[io_ren_uops_0_prs3];

  rule update;
    busy_table <= reset ? 0
      : (busy_table & ~written(numWbPorts - 1))
        | (io_rebusy_reqs_0 ? oneHot(io_ren_uops_0_pdst) : 0);
  endrule

  schedule update;
endmodule

xblue module mkRenameBusyTable = RenameBusyTable mkRenameBusyTable(52, 3)
  except {io_ren_uops_0_prs3, io_busy_resps_0_prs3_busy};
xblue module mkRenameBusyTable_1 = RenameBusyTable mkRenameBusyTable(48, 2);

end Examples.Boom.Rename
