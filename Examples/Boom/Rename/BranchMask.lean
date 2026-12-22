-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.BSV
open XBlue

/-
  BOOM's `BranchMaskGenerationLogic` (decode.scala): the mask of branch tags
  in flight. A decoded branch takes the lowest free tag; resolved branches
  free theirs, a mispredict keeps only the tags older than the branch, and a
  pipeline flush frees all. Generic in the number of tags.
-/
namespace Examples.Boom.Rename

xblue module mkBranchMaskGenerationLogic#(Integer maxBrCount);
  input Bool reset;
  input Bool io_is_branch_0;
  input Bool io_will_fire_0;
  input Bit#(maxBrCount) io_brupdate_b1_resolve_mask;
  input Bit#(maxBrCount) io_brupdate_b2_uop_br_mask;
  input Bool io_brupdate_b2_mispredict;
  input Bool io_flush_pipeline;

  Reg#(Bit#(maxBrCount)) branch_mask <- mkReg(0);

  -- the lowest free tag at or above i (0 when all are taken), and its bit
  function Bit#(TLog#(maxBrCount)) freeTag(Integer i) =
    i == maxBrCount ? 0 : (!branch_mask[i] ? i : freeTag(i + 1));
  function Bit#(maxBrCount) freeBit(Integer i) =
    i == maxBrCount ? 0 : (!branch_mask[i] ? 2 ** i : freeBit(i + 1));
  Bit#(maxBrCount) liveMask = branch_mask & ~io_brupdate_b1_resolve_mask;

  method Bit#(TLog#(maxBrCount)) io_br_tag_0 = freeTag(0);
  method Bit#(maxBrCount) io_br_mask_0 = liveMask;
  method Bool io_is_full_0 = ~branch_mask == 0 && io_is_branch_0;

  rule update;
    let allocated = ((io_will_fire_0 ? freeBit(0) : 0) | branch_mask) & ~io_brupdate_b1_resolve_mask;
    branch_mask <= reset || io_flush_pipeline ? 0
      : io_brupdate_b2_mispredict ? allocated & io_brupdate_b2_uop_br_mask : allocated;
  endrule

  schedule update;
endmodule

xblue module mkBranchMaskGenerationLogic = BranchMaskGenerationLogic mkBranchMaskGenerationLogic(8);

end Examples.Boom.Rename
