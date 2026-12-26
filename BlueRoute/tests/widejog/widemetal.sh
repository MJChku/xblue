#!/bin/bash
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
# tools/widemetal.py on hand-made Nangate45 DEFs (2000 DBU/um):
#  - a metal2 wire (2000,1500)-(2000,2500) and three via1_4 at x = 2100,
#    y = 1760, 2000, 2240: their metal2 landings join the wire into one
#    120 x 380 nm region. The checker must find it whether the vias are
#    written at a metal1 point or a metal2 point (both are via1_4).
#  - a nominal-width row (WIDTH 0.07, the default spacings) added to the
#    metal2 table restates the default rule: a plain 0.07 um wire stays
#    narrow (the wide threshold stays 0.09 um).
set -eu
L=${NG45_LEF_DIR:?set NG45_LEF_DIR}; H=$(cd "$(dirname "$0")" && pwd); W=$H/../../tools/widemetal.py
mkdir -p "${TMPDIR:-/tmp}"; T=$(mktemp -d)
trap 'rm -f "$T"/m1.def "$T"/m2.def "$T"/plain.def "$T"/nominal.lef; rmdir "$T"' EXIT
fail=0
mkdef() { # file via-layer
  cat > "$1" <<EOF
VERSION 5.8 ;
DESIGN t ;
UNITS DISTANCE MICRONS 2000 ;
DIEAREA ( 0 0 ) ( 5000 5000 ) ;
NETS 1 ;
- n
  + ROUTED metal2 ( 2000 1500 ) ( 2000 2500 )
    NEW $2 ( 2100 1760 ) via1_4
    NEW $2 ( 2100 2000 ) via1_4
    NEW $2 ( 2100 2240 ) via1_4
 ;
END NETS
END DESIGN
EOF
}
check() { # name want lef def
  got=$(PYTHONIOENCODING=utf-8 python3 -I "$W" --lef "$3" --def "$4" | tail -1)
  case "$got" in *": wide $2 ndr 0") echo "ok   widemetal $1: $got" ;; *) echo "FAIL widemetal $1: $got (want wide $2)"; fail=1 ;; esac; }
mkdef "$T/m1.def" metal1
mkdef "$T/m2.def" metal2
check via-on-metal1 1 "$L/NangateOpenCellLibrary.tech.lef" "$T/m1.def"
check via-on-metal2 1 "$L/NangateOpenCellLibrary.tech.lef" "$T/m2.def"
awk '/^LAYER metal2/{m=1} m && /^      WIDTH 0.0000/{print; print "      WIDTH 0.0700       0.0700     0.0700     0.0700     0.0700     0.0700     0.0700"; next} /^END metal2/{m=0} {print}' \
  "$L/NangateOpenCellLibrary.tech.lef" > "$T/nominal.lef"
grep -q "WIDTH 0.0700 " "$T/nominal.lef" || { echo "FAIL widemetal: nominal row not inserted"; exit 1; }
sed '/NEW metal1/d' "$T/m1.def" > "$T/plain.def"
check nominal-row 0 "$T/nominal.lef" "$T/plain.def"
check wire-alone 0 "$L/NangateOpenCellLibrary.tech.lef" "$T/plain.def"
exit $fail
