-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.BSV
open XBlue

/-
  BOOM's rename map table (`rename-maptable.scala`): the physical register of
  each logical register, with a snapshot per branch tag taken when a branch is
  renamed (including that cycle's remap) and restored on a mispredict.

  One generic module, `mkRenameMapTable#(numLregs, zeroFixed, maxBrCount)`.
  With `zeroFixed = 1` (the integer table) logical register 0 is not stored
  and always maps to physical register 0; the integer table also has no third
  source operand.
-/
namespace Examples.Boom.Rename

xblue module mkRenameMapTable#(Integer numLregs, Integer zeroFixed, Integer maxBrCount);
  input Bool reset;
  input Bit#(6) io_map_reqs_0_lrs1;
  input Bit#(6) io_map_reqs_0_lrs2;
  input Bit#(6) io_map_reqs_0_lrs3;
  input Bit#(6) io_map_reqs_0_ldst;
  input Bit#(6) io_remap_reqs_0_ldst;
  input Bit#(6) io_remap_reqs_0_pdst;
  input Bool    io_remap_reqs_0_valid;
  input Bool    io_ren_br_tags_0_valid;
  input Bit#(TLog#(maxBrCount)) io_ren_br_tags_0_bits;
  input Bit#(TLog#(maxBrCount)) io_brupdate_b2_uop_br_tag;
  input Bool    io_brupdate_b2_mispredict;
  input Bool    io_rollback;

  -- entry i holds logical register i + zeroFixed
  Reg#(Vector#(TSub#(numLregs, zeroFixed), Bit#(6))) map_table <- mkReg(0);
  RegFile#(Bit#(TLog#(maxBrCount)), Vector#(TSub#(numLregs, zeroFixed), Bit#(6))) br_snapshots
    <- mkRegFileFull;

  -- every logical register, x0 reading as physical register 0 when fixed
  Bit#(TMul#(numLregs, 6)) mapping = (zeroExtend(map_table) : Bit#(TMul#(numLregs, 6))) << (6 * zeroFixed);
  function Bit#(6) lookup(Bit#(6) l) = mapping[(zeroExtend(l[4:0]) : Bit#(16)) * 6 +: 6];
  -- the table with this cycle's remap applied, entry i and up
  function Bit#(6) remapped(Integer i) =
    io_remap_reqs_0_valid && io_remap_reqs_0_ldst == i + zeroFixed ? io_remap_reqs_0_pdst : map_table[i];
  function Bit#(TMul#(TSub#(numLregs, zeroFixed), 6)) remappedFrom(Integer i) =
    i == numLregs - zeroFixed ? 0
      : ((zeroExtend(remapped(i)) : Bit#(TMul#(TSub#(numLregs, zeroFixed), 6))) << (6 * i)) | remappedFrom(i + 1);
  Vector#(TSub#(numLregs, zeroFixed), Bit#(6)) remapTable = remappedFrom(0);

  method Bit#(6) io_map_resps_0_prs1       = lookup(io_map_reqs_0_lrs1);
  method Bit#(6) io_map_resps_0_prs2       = lookup(io_map_reqs_0_lrs2);
  method Bit#(6) io_map_resps_0_prs3       = lookup(io_map_reqs_0_lrs3);
  method Bit#(6) io_map_resps_0_stale_pdst = lookup(io_map_reqs_0_ldst);

  rule remap;
    map_table <= reset ? 0
      : io_brupdate_b2_mispredict ? br_snapshots.sub(io_brupdate_b2_uop_br_tag) : remapTable;
  endrule

  rule snapshot (io_ren_br_tags_0_valid);
    br_snapshots.upd(io_ren_br_tags_0_bits, remapTable);
  endrule

  schedule remap ∥ snapshot;
endmodule

xblue module mkRenameMapTable = RenameMapTable mkRenameMapTable(32, 1, 8)
  except {io_map_reqs_0_lrs3, io_map_resps_0_prs3};
xblue module mkRenameMapTable_1 = RenameMapTable mkRenameMapTable(32, 0, 8);

end Examples.Boom.Rename
