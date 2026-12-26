#!/bin/bash
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
# RCX regression for jog attachment: the jog_attach nets (a wide pin jog
# of merged pieces; two routed jogs between the same two runs; two pin
# cuts sharing one jog span) written by
# the brx writer, extracted by OpenROAD (tools/rcx_check.sh, docker) and
# checked by tools/spefconn.py: no island net. The writer before the fix
# (wire through the middle of the merged rectangle, meeting the pin cut's
# landing only along an edge) gave 1 island net of 2.
# Needs NG45_LEF_DIR (or FLOW_HOME) and docker; RCX rules from
# NG45_RCX_RULES, else $FLOW_HOME/platforms/nangate45/rcx_patterns.rules,
# else the copy in the image. JOG_ATTACH: the test binary.
set -u
here=$(cd "$(dirname "$0")/../.." && pwd)
lefdir=${NG45_LEF_DIR:-${FLOW_HOME:+$FLOW_HOME/platforms/nangate45/lef}}
if [ -z "$lefdir" ] || [ ! -f "$lefdir/NangateOpenCellLibrary.tech.lef" ]; then
  echo "FAIL jog_attach rcx: set NG45_LEF_DIR (or FLOW_HOME) to the Nangate45 platform"
  exit 1
fi
rules=${NG45_RCX_RULES:-${FLOW_HOME:+$FLOW_HOME/platforms/nangate45/rcx_patterns.rules}}
[ -n "$rules" ] && [ -f "$rules" ] || rules=/OpenROAD-flow-scripts/flow/platforms/nangate45/rcx_patterns.rules
bin=${JOG_ATTACH:-$here/build/test_jog_attach}
d=$(mktemp -d "${TMPDIR:-/tmp}/jog_rcx.XXXXXX") || exit 1
trap 'rm -rf -- "$d"' EXIT
if ! NG45_LEF_DIR=$lefdir "$bin" "$d/jog_attach.def" > "$d/log" 2>&1; then
  cat "$d/log"
  echo "FAIL jog_attach rcx: writer"
  exit 1
fi
out=$(bash "$here/tools/rcx_check.sh" "$d/jog_attach.def" "$rules" "$lefdir/NangateOpenCellLibrary.tech.lef")
r=$?
echo "$out"
case "$out" in
*"routed_nets=3 "*"nets 3 with unreached pins 0") ;;
*) r=1 ;;
esac
if [ $r = 0 ]; then echo "ok jog_attach rcx"; else echo "FAIL jog_attach rcx"; fi
exit $r
