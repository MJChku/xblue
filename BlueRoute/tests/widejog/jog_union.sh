#!/bin/bash
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
# build/test_jog_union: same-net jog wires as metal (construction commit,
# slots, chains), and no jog on a layer whose width is inexact in DEF units.
set -eu
L=${NG45_LEF_DIR:?set NG45_LEF_DIR}; B=${1:-build/test_jog_union}
mkdir -p "${TMPDIR:-/tmp}"; T=$(mktemp -d)
trap 'rm -f "$T/w069.lef"; rmdir "$T"' EXIT
NG45_LEF_DIR=$L $B
# metal2 WIDTH and MINWIDTH 0.069 um, manufacturing grid 0.0005 um
awk '/^MANUFACTURINGGRID/{print "MANUFACTURINGGRID 0.0005 ;"; next}
     /^LAYER metal2/{m=1}
     m && /^  WIDTH 0.07 ;/{print "  WIDTH 0.069 ;"; print "  MINWIDTH 0.069 ;"; next}
     /^END metal2/{m=0} {print}' "$L/NangateOpenCellLibrary.tech.lef" > "$T/w069.lef"
grep -q "WIDTH 0.069" "$T/w069.lef"
$B "$T/w069.lef" inexact
$B "$L/NangateOpenCellLibrary.tech.lef" exact
echo "ok   jog-union"
