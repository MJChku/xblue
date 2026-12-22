-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.BSV
open XBlue

/-
  BOOM's rename free list (`rename-freelist.scala`), one bit per physical
  register (register 0 is never free). Each cycle the lowest free register is
  selected and held in `r_sel` until a rename request takes it. Every branch
  tag keeps the list of registers allocated since that branch was renamed;
  a mispredict returns them. Committed (or rolled-back) registers return
  through `io_dealloc_pregs`.

  One generic module, `mkRenameFreeList#(numPregs, maxBrCount)`.
-/
namespace Examples.Boom.Rename

xblue module mkRenameFreeList#(Integer numPregs, Integer maxBrCount);
  input Bool reset;
  input Bool io_reqs_0;
  input Bool io_dealloc_pregs_0_valid;
  input Bit#(6) io_dealloc_pregs_0_bits;
  input Bool io_ren_br_tags_0_valid;
  input Bit#(TLog#(maxBrCount)) io_ren_br_tags_0_bits;
  input Bit#(TLog#(maxBrCount)) io_brupdate_b2_uop_br_tag;
  input Bool io_brupdate_b2_mispredict;
  input Bool io_debug_pipeline_empty;

  Reg#(Bit#(numPregs)) free_list <- mkReg(0);
  Reg#(Vector#(maxBrCount, Bit#(numPregs))) br_alloc_lists <- mkRegU;
  Reg#(Bool)    r_valid <- mkReg(0);
  Reg#(Bit#(6)) r_sel   <- mkRegU;

  function Bit#(numPregs) oneHot(Bit#(6) p) = (1 : Bit#(numPregs)) << zeroExtend(p);
  -- the lowest free register at or above i, one-hot
  function Bit#(numPregs) lowestFree(Integer i) =
    i == numPregs - 1 ? (free_list[i] ? 2 ** i : 0)
                      : (free_list[i] ? 2 ** i : lowestFree(i + 1));
  -- the index of a one-hot vector
  function Bit#(6) index(Bit#(numPregs) oh, Integer i) =
    i == numPregs ? 0 : (oh[i] ? i : 0) | index(oh, i + 1);

  Bit#(numPregs) sel = lowestFree(0);
  Bool anyFree = free_list != 0;
  Bool selFire = (!r_valid || io_reqs_0) && anyFree;
  Bit#(numPregs) allocated = io_reqs_0 ? oneHot(r_sel) : 0;
  Bit#(numPregs) brDeallocs = io_brupdate_b2_mispredict
    ? br_alloc_lists[(zeroExtend(io_brupdate_b2_uop_br_tag) : Bit#(16)) * numPregs +: numPregs] : 0;
  Bit#(numPregs) deallocMask =
    (io_dealloc_pregs_0_valid ? oneHot(io_dealloc_pregs_0_bits) : 0) | brDeallocs;

  method Bool    io_alloc_pregs_0_valid = r_valid;
  method Bit#(6) io_alloc_pregs_0_bits  = r_sel;

  rule allocate;
    free_list <= reset ? ~1 : ((free_list & ~(selFire ? sel : 0)) | deallocMask) & ~1;
    r_valid <= !reset && ((r_valid && !io_reqs_0) || anyFree);
    if (selFire) r_sel <= index(sel, 0);
  endrule

  -- a branch starts an empty list; every live list collects this cycle's allocation
  rule branchLists;
    for (Integer b = 0; b < maxBrCount; b = b + 1)
      br_alloc_lists[numPregs * b + numPregs - 1 : numPregs * b] <=
        io_ren_br_tags_0_valid && io_ren_br_tags_0_bits == b ? 0
          : (br_alloc_lists[b] & ~brDeallocs) | allocated;
  endrule

  schedule allocate ∥ branchLists;
endmodule

xblue module mkRenameFreeList   = RenameFreeList mkRenameFreeList(52, 8);
xblue module mkRenameFreeList_1 = RenameFreeList mkRenameFreeList(48, 8);

end Examples.Boom.Rename
