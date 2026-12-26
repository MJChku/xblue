#!/usr/bin/env bash
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
# GCELLGRID in the output DEF (src/io/def_reader.cpp defaultGCellGrid).
# OpenROAD's detailed router (drt::check_drc, detailed_route) segfaults on a
# DEF without GCELLGRID, and most ASAP7 benchmark inputs have none.
#  gcd_crop.def: a 3 x 3 um crop of the ASAP7 gcd benchmark input
#    (tests/macro/crop.py, window 2000 2000 5000 5000), 46 nets, no GCELLGRID.
# 1. brx writes the grid OpenROAD would build (15 x the middle of the M2, M3,
#    M4 track spacings: M2's seven patterns average 39 -> 38, so 570; 3000 /
#    570 = 5 cells), right after the last TRACKS line, and nothing else of
#    the input changes before the first section. The output is the same at 1
#    and 4 threads.
# 2. The same input with that grid already in it (as ORFS writes it) gives a
#    byte-identical output; an input with another grid keeps its two lines
#    verbatim and gains none.
# 4. Two zero-net 3 x 3 um inputs (review of 272631c), each against the
#    grid OpenROAD 4589d89a40 builds for it: preferred M2/M3/M4 steps
#    39/36/48 with the tech LEF at DATABASE MICRONS 2000 and a 1000 DEF:
#    spacings 78/72/96 OpenDB units, tile 1170, STEP 585 (not 570); and two
#    coincident one-track M2 patterns, a measured spacing of 0: the middle
#    of 0/36/48 is 36, STEP 540 (not no grid).
# 3. With openroad on PATH, the raw output is read and a whole-die
#    drt::check_drc (no -box) exits 0 and lists no marker.
set -eu
root=$PWD
asap7=${ASAP7_LEF_DIR:-${ORFS_DIR:-OpenROAD-flow-scripts}/flow/platforms/asap7/lef}
lefs=("$asap7/asap7_tech_1x_201209.lef" "$asap7/asap7sc7p5t_28_R_1x_220121a.lef")
in="$root/tests/io/gcd_crop.def"
work="$root/build/gcell-tests"
mkdir -p "$work"
cd "$work"
route() { "$root/brx" --lef "${lefs[0]}" --lef "${lefs[1]}" --def "$1" --out "$2" --threads "$3" >"$2.log" 2>&1; }
grid=$'GCELLGRID X 0 DO 5 STEP 570 ;\nGCELLGRID Y 0 DO 5 STEP 570 ;'
for t in 1 4; do route "$in" crop.$t.def $t; done
cmp crop.1.def crop.4.def
grep -q '^  + ROUTED' crop.1.def
# Input header through the last TRACKS line, the grid, then the input's next line.
last=$(grep -n '^TRACKS ' "$in" | tail -1 | cut -d: -f1)
{ head -n "$last" "$in"; printf '%s\n' "$grid"; sed -n "$((last + 1))p" "$in"; } >expected.head
head -n "$((last + 3))" crop.1.def | cmp - expected.head || { echo "gcellgrid: missing or misplaced grid"; exit 1; }
# 2. An input that already has the grid.
{ head -n "$last" "$in"; printf '%s\n' "$grid"; tail -n "+$((last + 1))" "$in"; } >withgrid.def
route withgrid.def withgrid.out.def 4
cmp crop.1.def withgrid.out.def || { echo "gcellgrid: output differs from the input with the same grid"; exit 1; }
other=$'GCELLGRID X 12 DO 4 STEP 600 ;\nGCELLGRID Y 0 DO 6 STEP 500 ;'
{ head -n "$last" "$in"; printf '%s\n' "$other"; tail -n "+$((last + 1))" "$in"; } >othergrid.def
route othergrid.def othergrid.out.def 4
[ "$(grep '^GCELLGRID' othergrid.out.def)" = "$other" ] || { echo "gcellgrid: input grid not kept verbatim"; exit 1; }
head -n "$((last + 3))" othergrid.out.def | cmp - <(head -n "$((last + 3))" othergrid.def)
# 4. Zero-net inputs.
zero() { # NAME, then TRACKS lines
  local name=$1; shift
  { printf 'VERSION 5.8 ;\nDIVIDERCHAR "/" ;\nBUSBITCHARS "[]" ;\nDESIGN %s ;\nUNITS DISTANCE MICRONS 1000 ;\n' "$name"
    printf 'DIEAREA ( 0 0 ) ( 3000 3000 ) ;\n'; printf '%s\n' "$@"
    printf 'TRACKS X 0 DO 63 STEP 48 LAYER M5 ;\nTRACKS Y 0 DO 47 STEP 64 LAYER M6 ;\nTRACKS X 0 DO 47 STEP 64 LAYER M7 ;\n'
    printf 'COMPONENTS 0 ;\nEND COMPONENTS\nNETS 0 ;\nEND NETS\nEND DESIGN\n'; } >"$name.def"
}
zero units 'TRACKS X 0 DO 84 STEP 36 LAYER M1 ;' 'TRACKS Y 0 DO 77 STEP 39 LAYER M2 ;' \
  'TRACKS X 0 DO 84 STEP 36 LAYER M3 ;' 'TRACKS Y 0 DO 63 STEP 48 LAYER M4 ;'
sed 's/DATABASE MICRONS 1000 ;/DATABASE MICRONS 2000 ;/' "${lefs[0]}" >tech2000.lef
grep -q 'DATABASE MICRONS 2000 ;' tech2000.lef
"$root/brx" --lef tech2000.lef --lef "${lefs[1]}" --def units.def --out units.out.def --threads 1 >units.log 2>&1
[ "$(grep '^GCELLGRID' units.out.def)" = $'GCELLGRID X 0 DO 5 STEP 585 ;\nGCELLGRID Y 0 DO 5 STEP 585 ;' ] ||
  { echo "gcellgrid: mixed units: $(grep '^GCELLGRID' units.out.def | tr '\n' ' ')"; exit 1; }
zero zerospacing 'TRACKS X 0 DO 84 STEP 36 LAYER M1 ;' 'TRACKS Y 45 DO 1 STEP 39 LAYER M2 ;' \
  'TRACKS Y 45 DO 1 STEP 39 LAYER M2 ;' 'TRACKS X 0 DO 84 STEP 36 LAYER M3 ;' 'TRACKS Y 0 DO 63 STEP 48 LAYER M4 ;'
route zerospacing.def zerospacing.out.def 1
[ "$(grep '^GCELLGRID' zerospacing.out.def)" = $'GCELLGRID X 0 DO 5 STEP 540 ;\nGCELLGRID Y 0 DO 5 STEP 540 ;' ] ||
  { echo "gcellgrid: zero spacing: $(grep '^GCELLGRID' zerospacing.out.def | tr '\n' ' ')"; exit 1; }
if command -v openroad >/dev/null; then
  rm -f crop.rpt
  { for l in "${lefs[@]}"; do echo "read_lef $l"; done; echo "read_def crop.1.def"; echo "drt::check_drc -output_file crop.rpt"; } >crop.tcl
  openroad -no_init -exit crop.tcl >crop.drc.log 2>&1 || { echo "gcellgrid: openroad exited $? on the raw output"; tail -3 crop.drc.log; exit 1; }
  "$root/tests/drc_clean.sh" crop.rpt || { echo "gcellgrid: whole-die check_drc not clean"; exit 1; }
  echo 'gcellgrid: raw output read by OpenROAD, whole-die check_drc clean'
fi
echo 'gcellgrid: derived grid inserted after TRACKS (mixed units, zero spacing), an input grid passes through'
