#!/usr/bin/env bash
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
# Two sky130hd blocks whose met4 ports sit between met4 tracks (port midline
# x = 5150 on the 460 + 920 i grid), joined by one net. The via4 lower
# landing reaches 1040 DBU, past the next met4 track, so the macro exit's
# off-track via blocks the real tracks within reach on each side. It used
# to treat its own centre as a track and abort (BAD TRACK add L3 t41200).
# The net routes, the output is the same at 1 and 4 threads, and OpenROAD
# check_drc reports no marker when openroad is on PATH.
set -eu
root=$PWD
sky=${SKY130_LEF_DIR:-${ORFS_DIR:-OpenROAD-flow-scripts}/flow/platforms/sky130hd/lef}
work="$root/build/sky-tests"
mkdir -p "$work"
cd "$work"
for t in 1 4; do
  "$root/brx" --lef "$sky/sky130_fd_sc_hd.tlef" --lef "$root/tests/sky/edge.lef" --def "$root/tests/sky/offtrack.def" \
    --out offtrack.$t.def --threads $t >offtrack.$t.log 2>&1
done
grep -q '^  + ROUTED ' offtrack.1.def
cmp offtrack.1.def offtrack.4.def
PYTHONIOENCODING=utf-8 python3 -I "$root/tests/sky/enclosure.py" "$sky/sky130_fd_sc_hd.tlef" offtrack.1.def >/dev/null
if command -v openroad >/dev/null; then
  rm -f offtrack.rpt
  {
    printf 'read_lef %s\nread_lef %s\nread_def offtrack.1.def\n' "$sky/sky130_fd_sc_hd.tlef" "$root/tests/sky/edge.lef"
    printf 'set die [[ord::get_db_block] getDieArea]\n'
    printf 'drt::check_drc -box [list [$die xMin] [$die yMin] [$die xMax] [$die yMax]] -output_file offtrack.rpt\n'
  } >offtrack.tcl
  openroad -no_init -exit offtrack.tcl >offtrack.drc.log 2>&1
  "$root/tests/drc_clean.sh" offtrack.rpt || { echo "sky130 offtrack: check_drc not clean"; exit 1; }
fi
echo 'sky130 off-track macro landing routed'
