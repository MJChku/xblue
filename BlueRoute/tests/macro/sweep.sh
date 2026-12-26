#!/usr/bin/env bash
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
# Random fakeram7_64x28 placements (tests/followup/macro-sweep/gen.py seeds
# 40, 76, 118, 282) that ship4 routes clean. Each pair of off-track M4 leads
# whose exits sit one M5 column apart leaves the M4 track between them a
# window with no legal line end: within the convex-corner spacing of one
# lead's tip, and too close (EOL keepout) to the next lead's projection to
# pass it. An exit crossing that a wire may approach on that track used to
# stop local closure ("unresolved local design-rule witnesses"). Seed 40
# was the projection of a lead 48 nm away read as on-track metal.
# Each must route (1 thread, default seed), every net connected
# (connected.py), and check_drc report no marker on the whole die when
# openroad is on PATH.
set -eu
root=$PWD
asap7=${ASAP7_LEF_DIR:-${ORFS_DIR:-OpenROAD-flow-scripts}/flow/platforms/asap7/lef}
lefs="$asap7/asap7_tech_1x_201209.lef $asap7/asap7sc7p5t_28_R_1x_220121a.lef $asap7/fakeram7_64x28.lef"
work="$root/build/macro-sweep"
mkdir -p "$work"
cd "$work"
args=()
for f in $lefs; do args+=(--lef "$f"); done
for s in 40 76 118 282; do
  c=sweep_$s
  "$root/brx" "${args[@]}" --def "$root/tests/macro/$c.def" --out $c.def --threads 1 >$c.log 2>&1 ||
    { echo "macro sweep $c: brx failed: $(tail -n 1 $c.log)"; exit 1; }
  python3 -I "$root/tests/macro/connected.py" $lefs -- $c.def >$c.conn.log ||
    { echo "macro sweep $c: $(cat $c.conn.log)"; exit 1; }
  if command -v openroad >/dev/null; then
    rm -f $c.rpt
    {
      for f in $lefs; do echo "read_lef $f"; done
      printf 'read_def %s.def\nset die [[ord::get_db_block] getDieArea]\n' $c
      printf 'drt::check_drc -box [list [$die xMin] [$die yMin] [$die xMax] [$die yMax]] -output_file %s.rpt\n' $c
    } >$c.tcl
    openroad -no_init -exit $c.tcl >$c.drc.log 2>&1
    "$root/tests/drc_clean.sh" $c.rpt || { echo "macro sweep $c: check_drc not clean"; exit 1; }
  fi
done
echo 'macro sweep: seeds 40 76 118 282 routed, connected, check_drc clean'
