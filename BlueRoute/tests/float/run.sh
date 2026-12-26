#!/bin/bash
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
# tools/floatcheck.py on a hand-made ASAP7 fixture and four mutations of it:
# clean, a stray wire (floating), a corner-only touch (floating), an edge-sharing
# touch (connected) and a missing via (open).
set -u
L=${ASAP7_LEF_DIR:?set ASAP7_LEF_DIR}; H=$(cd "$(dirname "$0")" && pwd); C=$H/../../tools/floatcheck.py
mkdir -p "${TMPDIR:-/tmp}"; T=$(mktemp -d) || exit 1; trap 'rm -rf $T' EXIT; fail=0
check() { # name expected-summary sed-expression [floatcheck flag]
  sed "$3" $H/fixture.def > $T/$1.def
  got=$(PYTHONIOENCODING=utf-8 python3 -I $C --lef ${TECH:-$L/asap7_tech_1x_201209.lef} --lef $L/asap7sc7p5t_28_R_1x_220121a.lef --def $T/$1.def ${4:-} | tail -1)
  if [ "${got#floatcheck }" = "${4:+${4#--} }nets=2 $2" ]; then echo "ok   $1"; else echo "FAIL $1: $got (want $2)"; fail=1; fi; }
check clean  "floating=0 open_nets=0" 's/^//'
# an M4 wire touching nothing of n1
check stray  "floating=1 open_nets=0" 's/^  + ROUTED M2 ( 1135 1135 ) ( 2135 1135 )$/&\n    NEW M4 ( 300 300 ) ( 400 300 )/'
# the VIA12 M2 plate at (2135 1135) spans 2121..2149 x 1126..1144; a second M2 wire whose corner meets (2149,1144) only
check corner "floating=1 open_nets=0" 's/^  + ROUTED M2 ( 1135 1135 ) ( 2135 1135 )$/&\n    NEW M2 ( 2158 1153 ) ( 2300 1153 )/'
# the same wire moved left so it shares the edge y=1144 over 2100..2144
check edge   "floating=0 open_nets=0" 's/^  + ROUTED M2 ( 1135 1135 ) ( 2135 1135 )$/&\n    NEW M2 ( 2109 1153 ) ( 2300 1153 )/'
# without the VIA34 the DEF pin p1 is cut off (the M2/M3 wires still reach u1 A)
check open   "floating=0 open_nets=1" 's/^    NEW M3 ( 1500 1500 ) VIA34 ;$/    ;/'
# without the VIA12 on u2 A (placed FN) n1 is open; its M2 still reaches u1 Y, so nothing floats
check unpinned "floating=0 open_nets=1" 's/^    NEW M1 ( 2135 1135 ) VIA12 ;$/    ;/'
# n1's M2 wire as the same metal in a RECT patch: connected, but not without
# RECT patches (OpenROAD RCX drops them)
check rect   "floating=0 open_nets=0" 's/^  + ROUTED M2 ( 1135 1135 ) ( 2135 1135 )$/  + ROUTED M2 ( 1135 1135 ) RECT ( -9 -9 1009 9 )/'
check norect "floating=0 open_nets=1" 's/^  + ROUTED M2 ( 1135 1135 ) ( 2135 1135 )$/  + ROUTED M2 ( 1135 1135 ) RECT ( -9 -9 1009 9 )/' --no-rect
# the M2 WIDTH statement split over two lines (';' on the next): still 18 nm,
# or the wire sharing the plate's edge looks detached (floatcheck read 0 nm)
sed 's/^ WIDTH 0.018 ; # Min Width$/ WIDTH 0.018\n ; # Min Width/' $L/asap7_tech_1x_201209.lef > $T/split.lef
grep -q '^ WIDTH 0.018$' $T/split.lef || { echo "FAIL split: no split WIDTH in the LEF copy"; fail=1; }
TECH=$T/split.lef check split-width "floating=0 open_nets=0" 's/^  + ROUTED M2 ( 1135 1135 ) ( 2135 1135 )$/&\n    NEW M2 ( 2109 1153 ) ( 2300 1153 )/'
# the M2 WIDTH statement moved right after the line closing the quoted
# LEF58_CORNERSPACING property, which ends in a '#' comment: the comment ends
# at that line, WIDTH is still 18 nm (OpenROAD reads 18 DBU)
awk '/^LAYER M2/{m=1} /^END M2/{m=0} m && /^ WIDTH 0.018 ; # Min Width$/{next} {print} m && /^ " ; # CORNER to CORNER SPACING Rule$/{print " WIDTH 0.018 ;"}' \
  $L/asap7_tech_1x_201209.lef > $T/comment.lef
[ "$(awk '/^LAYER M2/{m=1} /^END M2/{m=0} m' $T/comment.lef | grep -A1 'CORNER to CORNER' | tail -1)" = " WIDTH 0.018 ;" ] ||
  { echo "FAIL comment: WIDTH not moved in the LEF copy"; fail=1; }
TECH=$T/comment.lef check quoted-comment "floating=0 open_nets=0" 's/^  + ROUTED M2 ( 1135 1135 ) ( 2135 1135 )$/&\n    NEW M2 ( 2109 1153 ) ( 2300 1153 )/'
exit $fail
