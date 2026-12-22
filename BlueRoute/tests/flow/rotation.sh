#!/usr/bin/env bash
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
set -euo pipefail
root=$PWD
lib="${ASAP7_LEF_DIR:?set ASAP7_LEF_DIR}"
out=build/flow-tests
mkdir -p "$out"
for orient in N FS FN S E W FE FW; do
  sed "s/( 1080 1080 ) N/( 1080 1080 ) $orient/" tests/flow/macro.def >"$out/macro-$orient.def"
  "$root/brx" --lef "$lib/asap7_tech_1x_201209.lef" --lef "$lib/asap7sc7p5t_28_R_1x_220121a.lef" --lef "$lib/fakeram7_256x32.lef" --def "$out/macro-$orient.def" --out "$out/routed-$orient.def" --threads 1 >"$out/rotation-$orient.log" 2>&1
  echo "macro $orient passed"
done
