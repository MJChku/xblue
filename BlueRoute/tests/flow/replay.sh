#!/usr/bin/env bash
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
set -euo pipefail
cd "$(dirname "$0")/../.."
source tools/job_slot.sh
out=build/flow-tests
mkdir -p "$out"
lib="${ASAP7_LEF_DIR:?set ASAP7_LEF_DIR}"
for test in adder complex two-pin macro interior recessed direct; do
  args=(--lef "$lib/asap7_tech_1x_201209.lef" --lef "$lib/asap7sc7p5t_28_R_1x_220121a.lef")
  if [[ $test == macro ]]; then args+=(--lef "$lib/fakeram7_256x32.lef"); fi
  if [[ $test == interior || $test == recessed || $test == direct ]]; then args+=(--lef "tests/flow/$test.lef"); fi
  ./brx "${args[@]}" --def "tests/flow/$test.def" --out "$out/$test.def" --threads 1 --seed 701 >"$out/$test.log" 2>&1
  grep -q ' + ROUTED' "$out/$test.def"
  if [[ $test == direct ]] && grep -q ' VIA12' "$out/$test.def"; then
    echo "direct M2 terminal emitted a lower cut" >&2; exit 1
  fi
  printf '%s passed\n' "$test"
done
bash tests/flow/rotation.sh
