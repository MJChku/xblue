#!/bin/bash
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
# tools/samegeom.py must expand a net whose wiring text is unchanged when
# what the text refers to changed: the width of its NONDEFAULTRULE, or the
# rectangles of a DEF via it places. Also: unequal UNITS are refused.
set -u
L=${ASAP7_LEF_DIR:?set ASAP7_LEF_DIR}; H=$(cd "$(dirname "$0")" && pwd); C=$H/../../tools/samegeom.py
mkdir -p "${TMPDIR:-/tmp}"; T=$(mktemp -d) || exit 1; trap 'rm -rf $T' EXIT; fail=0
# n1 with NONDEFAULTRULE w2 (M2 width W) and its plates as the DEF via V12d (M2 plate half-size P)
mk() { # out W P
  sed -e 's/^NETS 2 ;$/NONDEFAULTRULES 1 ;\n    - w2 + LAYER M2 WIDTH '$2' ;\nEND NONDEFAULTRULES\nVIAS 1 ;\n    - V12d + RECT M1 ( -9 -9 ) ( 9 9 ) + RECT V1 ( -9 -9 ) ( 9 9 ) + RECT M2 ( -'$3' -9 ) ( '$3' 9 ) ;\nEND VIAS\nNETS 2 ;/' \
      -e 's/^    - n1 ( u1 Y ) ( u2 A ) + USE SIGNAL$/    - n1 ( u1 Y ) ( u2 A ) + NONDEFAULTRULE w2 + USE SIGNAL/' \
      -e 's/^    NEW M1 ( 1135 1135 ) VIA12$/    NEW M1 ( 1135 1135 ) V12d/' $H/fixture.def > $1; }
run() { PYTHONIOENCODING=utf-8 python3 -I $C --lef $L/asap7_tech_1x_201209.lef --lef $L/asap7sc7p5t_28_R_1x_220121a.lef --a $1 --b $2 | tail -1; }
check() { # name want-substring got
  case "$3" in *"$2"*) echo "ok   samegeom $1";; *) echo "FAIL samegeom $1: $3 (want $2)"; fail=1;; esac; }
mk $T/a.def 18 13; mk $T/b.def 36 13; mk $T/c.def 18 40
check same  "geometry_differs=0" "$(run $T/a.def $T/a.def)"
check ndr   "geometry_differs=1" "$(run $T/a.def $T/b.def)"
check via   "geometry_differs=1" "$(run $T/a.def $T/c.def)"
sed 's/^UNITS DISTANCE MICRONS 1000 ;$/UNITS DISTANCE MICRONS 2000 ;/' $T/a.def > $T/u.def
check units "UNITS DISTANCE MICRONS differ" "$(run $T/a.def $T/u.def)"
exit $fail
