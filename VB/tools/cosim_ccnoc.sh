#!/bin/bash
# Co-simulate CcNoc emitted SV (the `_xb` wrappers: CLK, active-low RST_N) in
# VB against Verilator. DIR holds the emitted files (tests/ppa.py layout).
#   VB/tools/cosim_ccnoc.sh DIR [CYCLES]
cd "$(dirname "$0")/../.." || exit 1
DIR=${1:-/tmp/xblue/ccnoc-build/ppa}
CYCLES=${2:-10000}
for f in "$DIR"/*/*_xb.sv; do
  top=$(basename "$f" .sv)
  timeout 3600 python3 VB/tools/cosim.py --top "$top" --cycles "$CYCLES" --work /tmp/xblue/vb/cosim_ccnoc "$f" 2>&1 | tail -2
done
