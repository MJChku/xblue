#!/bin/bash
# Elaborate and round-trip CcNoc SV (the emitted `_xb` files in DIR, tests/ppa.py
# layout, plus the hand-optimized Opt/*.sv), then synthesize the VB emission.
#   VB/tools/ccnoc_checks.sh [DIR]
cd "$(dirname "$0")/../.." || exit 1
DIR=${1:-/tmp/xblue/ccnoc-build}
VB=.lake/build/bin/vb
for f in "$DIR"/sys/mkTop_xb.sv "$DIR"/ppa/*/*_xb.sv Examples/CcNoc/Opt/RouterOpt.sv Examples/CcNoc/Opt/CoreOpt.sv; do
  echo "== $f"
  "$VB" elab "$f" 2>&1 | tail -1
  "$VB" roundtrip --trials 10 "$f" 2>&1 | tail -1
done
for f in "$DIR"/ppa/*/*_xb.sv; do
  top=$(basename "$f" .sv)
  [ "$top" = L1Id_xb ] && continue
  timeout 3600 python3 VB/tools/synth.py --top "$top" --work /tmp/xblue/vb/synth_ccnoc "$f" 2>&1 | tail -2
done
