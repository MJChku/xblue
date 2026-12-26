#!/usr/bin/env bash
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
# Macro pin exit claims (src/io/macro_access.cpp). A macro pin's exit is
# claimed before later pins' leads exist, and a later lead is installed as
# fixed metal; a claim that lead overlaps on any interval it holds (its
# crossing, its landing, the wide landings of its provisional cut, on every
# track the lead's rectangle reaches) is moved at once. The load log counts
# the claims and, by scanning their occupancy, those other nets' metal
# overlaps. Each case must route, report exactly its claim count with 0
# overlapped at 1 and 4 threads, and give the same DEF at both.
#  ng45_east, ng45_west: crops of ORFS nangate45 swerv_wrapper (5_1_grt,
#    crop.py) at fakeram45_256x34 metal3 pin columns 0.56 um apart (east
#    _084791_ and net21475, west net19887). Leads used to cover 193 and 112
#    claims, and east left Q[30] with no way out (rc 1).
#  asap7_claims: an off-track M4 lead of n11 at y = 7200 covers n9's claim
#    on the real track y = 7164 (a centerline lookup missed it).
#  asap7_lead, asap7_open: dense fakeram7_64x28 output columns (3 and 7
#    covered claims). asap7_open (24 nets) is also the bridge budget case:
#    it must stay connected and, with openroad on PATH, check_drc clean.
#    On the asap7 cases no net may lay a wire beside its own off-track M4
#    macro lead (rectonly.py: the union is not a rectangle, OpenROAD "Rect
#    Only"); the lead's neighbouring tracks were the net's own occupancy.
#  sky130_four: n's met4 claim at x = 6900 lies under m's lead at x = 6950.
#  sky130_four_shifted: block c at x = 7520; the overlap is on a wide
#    landing track of n's provisional via4 (x = 7820), outside both
#    reservations, which the old audit read alone and so reported 0.
# (OpenROAD's check_drc aborts on the nangate45 crops in frPinAccess; the
# full design is checked instead.)
set -eu
root=$PWD
ng45=${NG45_LEF_DIR:-${ORFS_DIR:-OpenROAD-flow-scripts}/flow/platforms/nangate45/lef}
asap7=${ASAP7_LEF_DIR:-${ORFS_DIR:-OpenROAD-flow-scripts}/flow/platforms/asap7/lef}
sky=${SKY130_LEF_DIR:-${ORFS_DIR:-OpenROAD-flow-scripts}/flow/platforms/sky130hd/lef}
work="$root/build/macro-tests"
mkdir -p "$work"
cd "$work"
lefs() {
  case $1 in
  ng45_*) echo "$ng45/NangateOpenCellLibrary.tech.lef $ng45/NangateOpenCellLibrary.macro.mod.lef $ng45/fakeram45_256x34.lef" ;;
  asap7_claims) echo "$asap7/asap7_tech_1x_201209.lef $asap7/asap7sc7p5t_28_R_1x_220121a.lef $asap7/fakeram7_64x25.lef" ;;
  asap7_*) echo "$asap7/asap7_tech_1x_201209.lef $asap7/asap7sc7p5t_28_R_1x_220121a.lef $asap7/fakeram7_64x28.lef" ;;
  sky130_*) echo "$sky/sky130_fd_sc_hd.tlef $root/tests/sky/edge.lef" ;;
  esac
}
check() {
  local c=$1 ports=$2 claims=$3 args=() f
  for f in $(lefs $c); do args+=(--lef "$f"); done
  for t in 1 4; do
    "$root/brx" "${args[@]}" --def "$root/tests/macro/$c.def" --out $c.$t.def --threads $t >$c.$t.log 2>&1 ||
      { echo "macro exits $c: brx failed at $t threads: $(tail -n 1 $c.$t.log)"; exit 1; }
    local want="[macro] $ports ports, $claims exits claimed, 0 overlapped by other nets"
    [ "$(grep '^\[macro\]' $c.$t.log)" = "$want" ] ||
      { echo "macro exits $c at $t threads: $(grep '^\[macro\]' $c.$t.log), want: $want"; exit 1; }
  done
  cmp $c.1.def $c.4.def
}
check ng45_east 565 565
check ng45_west 339 339
check asap7_claims 3 3
check asap7_lead 6 6
check asap7_open 24 24
check sky130_four 4 4
check sky130_four_shifted 4 4
for c in asap7_claims asap7_lead asap7_open; do
  python3 -I "$root/tests/macro/rectonly.py" "$asap7/asap7_tech_1x_201209.lef" $c.1.def >$c.rect.log ||
    { echo "macro exits $c: $(head -n 1 $c.rect.log)"; exit 1; }
done
if command -v openroad >/dev/null; then
  rm -f asap7_open.rpt
  {
    for f in $(lefs asap7_open); do echo "read_lef $f"; done
    printf 'read_def asap7_open.1.def\nset die [[ord::get_db_block] getDieArea]\n'
    printf 'drt::check_drc -box [list [$die xMin] [$die yMin] [$die xMax] [$die yMax]] -output_file asap7_open.rpt\n'
  } >asap7_open.tcl
  openroad -no_init -exit asap7_open.tcl >asap7_open.drc.log 2>&1
  "$root/tests/drc_clean.sh" asap7_open.rpt || { echo "macro exits asap7_open: check_drc not clean"; exit 1; }
fi
echo 'macro exits: every claim clear of other nets, exact counts at 1 and 4 threads'
