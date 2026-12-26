#!/bin/bash
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
# rcx_check.sh DEF RULES LEF... : OpenROAD read_lef/read_def -> extract_parasitics -> write_spef
# in docker (image $RCX_IMAGE, default openroad/orfs:latest), then tools/spefconn.py (every pin
# reachable from the first CONN pin through RES; with --def, every net the DEF routes present
# once under its name after NAME_MAP, with every DEF connection in its CONN).
# RULES: an rcx_patterns.rules path on the host, or one inside the image (e.g.
# /OpenROAD-flow-scripts/flow/platforms/nangate45/rcx_patterns.rules).
# Every input is mounted read-only at its own path; outputs go to a fresh directory
# (under $RCX_TMP, default /dev/shm), removed unless RCX_KEEP=1.
# Prints one summary line. Exit status: 0 all nets connected; 1 an island net;
# 2 extraction failed, or the SPEF is missing or truncated, or a routed net is missing or
# duplicated in it, or a net's CONN lacks one of the net's DEF terminals.
set -u
[ $# -ge 3 ] || { echo "usage: rcx_check.sh DEF RULES LEF..." >&2; exit 2; }
H=$(dirname "$(readlink -f "$0")"); IMG=${RCX_IMAGE:-openroad/orfs:latest}
D=$(readlink -f "$1") || exit 2; RULES=$2; shift 2
[ -f "$D" ] || { echo "rcx_check: no DEF $D"; exit 2; }
T=$(mktemp -d "${RCX_TMP:-/dev/shm}/rcx.XXXXXX") || exit 2; chmod a+rwx "$T"
[ "${RCX_KEEP:-}" = 1 ] || trap 'rm -rf "$T"' EXIT
mounts=(-v "$T:$T"); files=("$D")
if [ -e "$RULES" ]; then RULES=$(readlink -f "$RULES"); files+=("$RULES"); fi
lefs=(); for l in "$@"; do l=$(readlink -f "$l") && [ -f "$l" ] || { echo "rcx_check: no LEF $l"; exit 2; }; lefs+=("$l"); files+=("$l"); done
for f in "${files[@]}"; do mounts+=(-v "$f:$f:ro"); done
{ for l in "${lefs[@]}"; do echo "read_lef {$l}"; done; echo "read_def {$D}"
  echo "extract_parasitics -ext_model_file {$RULES}"; echo "write_spef {$T/out.spef}"; } > "$T/rcx.tcl"
docker run --rm -u "$(id -u):$(id -g)" "${mounts[@]}" -w "$T" "$IMG" \
  /OpenROAD-flow-scripts/tools/install/OpenROAD/bin/openroad -no_init -exit "$T/rcx.tcl" > "$T/rcx.log" 2>&1; r=$?
nr=$(awk '/^NETS /{p=1} /^END NETS/{p=0} p' "$D" | grep -c ' RECT ')
# nets the DEF routes: a regular net statement with ROUTED wiring and two or more connections
routed=$(awk '/^NETS /{p=1;next} /^END NETS/{p=0} p' "$D" | python3 -I -c '
import re,sys
t=sys.stdin.read(); n=0
for s in re.split(r"(?m)^\s*-\s+", t)[1:]:
    s=s.split(";")[0]
    if "+ ROUTED" in s and len(re.findall(r"\(\s*\S+\s+\S+\s*\)", s.split("+")[0])) >= 2: n+=1
print(n)')
if [ $r != 0 ] || [ ! -s "$T/out.spef" ]; then
  echo "rcx_rc=$r rect=$nr spefconn: FAILED (no SPEF) $(grep -m1 -iE 'error|abort' "$T/rcx.log")"; exit 2; fi
x=$(python3 -I "$H/spefconn.py" "$T/out.spef" --def "$D" --min-nets "$routed"); s=$?
echo "rcx_rc=$r rect=$nr routed_nets=$routed spefconn: $(echo "$x" | tail -1)"
[ $s = 0 ] || echo "$x" | head -5 >&2
exit $s
