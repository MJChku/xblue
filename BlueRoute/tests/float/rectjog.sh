#!/bin/bash
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
# Connectivity must not depend on a RECT patch: OpenROAD's extract_parasitics
# drops every RECT of the regular wiring, which left 325 of 792 nets of this
# Nangate45 design (pe_sync_test, ORFS-style placement) open in RCX on ship12.
# 1. brx routes it; floatcheck finds 0 floating / 0 open with and without
#    the RECT patches.
# 2. BRX_RECTJOGS=1 writes jogs as RECT patches again (as ship12 did): brx's
#    own audit must stop with rc 1.
set -u
# Nangate45 LEFs: $NG45_LEF_DIR, or $FLOW_HOME/platforms/nangate45/lef (ORFS flow dir)
NG=${NG45_LEF_DIR:-${FLOW_HOME:+$FLOW_HOME/platforms/nangate45/lef}}
[ -n "$NG" ] && [ -f "$NG/NangateOpenCellLibrary.tech.lef" ] || { echo "FAIL rectjog: set NG45_LEF_DIR (or FLOW_HOME) to the Nangate45 LEF directory"; exit 1; }
H=$(cd "$(dirname "$0")" && pwd); R=$H/../..; mkdir -p "${TMPDIR:-/tmp}"; T=$(mktemp -d) || exit 1; trap 'rm -rf $T' EXIT
B=${BRX:-$R/brx}; L=(--lef $NG/NangateOpenCellLibrary.tech.lef --lef $NG/NangateOpenCellLibrary.macro.mod.lef); fail=0
zcat $H/ng45_pe.def.gz > $T/in.def
$B "${L[@]}" --def $T/in.def --out $T/out.def --threads 4 > $T/log 2>&1 || { echo "FAIL rectjog: brx rc $?"; tail -3 $T/log; exit 1; }
for f in "" --no-rect; do
  got=$(PYTHONIOENCODING=utf-8 python3 -I $R/tools/floatcheck.py "${L[@]}" --def $T/out.def $f | tail -1)
  case "$got" in *" floating=0 open_nets=0") echo "ok   rectjog floatcheck $f";; *) echo "FAIL rectjog floatcheck $f: $got"; fail=1;; esac
done
BRX_RECTJOGS=1 $B "${L[@]}" --def $T/in.def --out $T/rect.def --threads 4 > $T/rlog 2>&1; rc=$?
if [ $rc = 1 ] && grep -q "only through a RECT patch" $T/rlog; then echo "ok   rectjog audit refuses RECT jogs"
else echo "FAIL rectjog audit: rc $rc, $(tail -1 $T/rlog)"; fail=1; fi
exit $fail
