#!/usr/bin/env bash
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
# Two M5 pins that only an M6 wire can join (M4 and M7 blocked): the wire
# carries both V5s, and no local closure can land both flush. The router
# must fail with a clear message, not write a default VIA56 that the stock
# deck flags as V5.M6.AUX.2 and check_drc does not see.
set -euo pipefail
cd "$(dirname "$0")/../.."
lib=${ASAP7_LEF_DIR:-${ORFS_DIR:-OpenROAD-flow-scripts}/flow/platforms/asap7/lef}
out=$PWD/build/v5-unfitted
mkdir -p "$out"
rm -f "$out/routed.def"
status=0
./brx --lef "$lib/asap7_tech_1x_201209.lef" --lef "$lib/asap7sc7p5t_28_R_1x_220121a.lef" \
  --def tests/flow/v5-unfitted.def --out "$out/routed.def" --threads 1 --seed 701 >"$out/log" 2>&1 || status=$?
if [[ $status == 0 ]]; then
  echo "v5-unfitted: routed with rc 0 ($(grep -c ' VIA56' "$out/routed.def" || true) default VIA56)" >&2; exit 1
fi
[[ $status == 1 ]] || { echo "v5-unfitted: rc $status, expected 1" >&2; tail -3 "$out/log" >&2; exit 1; }
grep -q '^brx: 1 V5 landing(s) cannot land flush on an M6 wire end (V5.M6.AUX.2)' "$out/log" ||
  { echo "v5-unfitted: rc $status without the landing message" >&2; tail -3 "$out/log" >&2; exit 1; }
[[ ! -e $out/routed.def ]] || { echo "v5-unfitted: output written despite the failure" >&2; exit 1; }
echo "v5-unfitted passed (rc $status: $(grep -m1 '^\[V5 unfitted\]' "$out/log"))"
