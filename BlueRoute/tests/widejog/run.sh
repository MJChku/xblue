#!/bin/bash
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
# Nangate45 gcd (ORFS placed DEF): wrong-way metal2 jogs are wires of the
# layer's width, so no routed metal2 is wide metal in the LEF's sense
# (tools/widemetal.py: a 0.09 um square fits, 0.3 um or longer; the
# FreePDK45 deck's METAL2.5 class). ship12 wrote each jog one via pad long
# (0.14 um): 130 wide regions here, 0.07 um apart where jogs met on a track.
# BRX=path runs another binary (sensitivity: the base fails).
set -u
L=${NG45_LEF_DIR:-${ORFS_DIR:-OpenROAD-flow-scripts}/flow/platforms/nangate45/lef}
H=$(cd "$(dirname "$0")" && pwd); B=${BRX:-$H/../../brx}; W=$H/../../tools/widemetal.py
mkdir -p "${TMPDIR:-/tmp}"; T=$(mktemp -d) || exit 1; trap 'rm -rf $T' EXIT
lefs=(--lef $L/NangateOpenCellLibrary.tech.lef --lef $L/NangateOpenCellLibrary.macro.mod.lef)
zcat $H/gcd.def.gz > $T/in.def
$B "${lefs[@]}" --def $T/in.def --out $T/out.def --threads 4 > $T/log 2>&1 || { echo "FAIL widejog: brx rc $?"; tail -3 $T/log; exit 1; }
got=$(PYTHONIOENCODING=utf-8 python3 -I $W "${lefs[@]}" --def $T/out.def | tail -1)
case "$got" in
  *": wide 0 ndr 0") echo "ok   widejog gcd: $got" ;;
  *) echo "FAIL widejog gcd: $got (want wide 0)"; exit 1 ;;
esac
