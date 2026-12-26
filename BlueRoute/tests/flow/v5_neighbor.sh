#!/usr/bin/env bash
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
# fakeram sweep seed 20 (tests/followup/macro-sweep/gen.py 20): net n8's
# macro lead reaches a V4 at x = 3900, whose M5 can rise only to a V5 at
# (3900, 5904). On that M6 polygon the V5 must be the only one, so n8
# continues through a V6 and M7; the only M7 track that lands (x = 3728) is
# n22's. No edit of n8 alone lands the V5 flush: landing closure takes n22's
# local M6/M7 out, lands n8 through M7 x = 3728 and rejoins n22 locally.
# Shipping writes a default VIA56 here (V5.M6.AUX.2, invisible to check_drc).
# Landing closure evaluates each landing's rejoins side by side and takes
# the first in list order that joins: the output at 8 threads must be the
# output at 1.
set -euo pipefail
cd "$(dirname "$0")/../.."
lib=${ASAP7_LEF_DIR:-${ORFS_DIR:-OpenROAD-flow-scripts}/flow/platforms/asap7/lef}
out=$PWD/build/v5-neighbor
mkdir -p "$out"
rm -f "$out/routed.def"
status=0
./brx --lef "$lib/asap7_tech_1x_201209.lef" --lef "$lib/asap7sc7p5t_28_R_1x_220121a.lef" \
  --lef "$lib/fakeram7_64x28.lef" --def tests/flow/v5-neighbor.def --out "$out/routed.def" --threads 1 \
  >"$out/log" 2>&1 || status=$?
[[ $status == 0 ]] || { echo "v5-neighbor: rc $status, expected 0" >&2; tail -3 "$out/log" >&2; exit 1; }
defaults=$( (awk '/^NETS /{p=1} /^END NETS/{p=0} p' "$out/routed.def" | grep -ow VIA56 || true) | wc -l)
[[ $defaults == 0 ]] || { echo "v5-neighbor: $defaults default VIA56 written" >&2; exit 1; }
grep -q '^\[landing closure\] sweep 1 resolved 1 remaining 0' "$out/log" ||
  { echo "v5-neighbor: the landing did not close in the wide sweep" >&2; grep '^\[landing closure\]' "$out/log" >&2; exit 1; }
./brx --lef "$lib/asap7_tech_1x_201209.lef" --lef "$lib/asap7sc7p5t_28_R_1x_220121a.lef" \
  --lef "$lib/fakeram7_64x28.lef" --def tests/flow/v5-neighbor.def --out "$out/routed8.def" --threads 8 \
  >"$out/log8" 2>&1 || { echo "v5-neighbor: rc $? at 8 threads" >&2; exit 1; }
cmp -s "$out/routed.def" "$out/routed8.def" || { echo "v5-neighbor: the output at 8 threads differs from 1 thread" >&2; exit 1; }
echo "v5-neighbor passed (rc 0, 0 default VIA56: n8 lands flush after a local edit of n22; same output at 1 and 8 threads)"
