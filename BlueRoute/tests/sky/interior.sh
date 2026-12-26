#!/usr/bin/env bash
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
# Two stock-sky130hd 2 um blocks with ordinary interior met3 pins, 1.2 by
# 0.3 um (interior.lef), on offtrack.def. The routing-layer-2 fallback used
# to descend through via2 with a wire-wide met2 plate and a met3 square
# (BRX_V3_M4_PIN): the 200 nm cut stood 30 nm outside the 140 nm met2 plate
# and 50 nm inside the met3 one, against the LEF's via2 ENCLOSURE BELOW
# 0.04 0.085 and ABOVE 0.065 0.065; check_drc reported nothing. brx now
# reads the cut layers' ENCLOSURE rules and does not write a via that
# breaks them. Either the run routes and every via of the output meets the
# LEF enclosures (enclosure.py), or it stops with a controlled access
# failure; the same at 1 and 4 threads.
set -eu
root=$PWD
sky=${SKY130_LEF_DIR:-${ORFS_DIR:-OpenROAD-flow-scripts}/flow/platforms/sky130hd/lef}
work="$root/build/sky-tests"
mkdir -p "$work"
cd "$work"
for t in 1 4; do
  rm -f interior.$t.def
  if "$root/brx" --lef "$sky/sky130_fd_sc_hd.tlef" --lef "$root/tests/sky/interior.lef" \
    --def "$root/tests/sky/offtrack.def" --out interior.$t.def --threads $t >interior.$t.log 2>&1; then
    PYTHONIOENCODING=utf-8 python3 -I "$root/tests/sky/enclosure.py" "$sky/sky130_fd_sc_hd.tlef" interior.$t.def
  else
    grep -q '^brx: no free boundary escape on ' interior.$t.log ||
      { echo "sky130 interior pins: $(tail -n 1 interior.$t.log)"; exit 1; }
    [ ! -e interior.$t.def ]
  fi
done
if [ -e interior.1.def ]; then
  cmp interior.1.def interior.4.def
else
  [ ! -e interior.4.def ]
  diff <(grep '^brx:' interior.1.log) <(grep '^brx:' interior.4.log)
fi
echo 'sky130 interior met3 pins: no via outside its LEF enclosure'
