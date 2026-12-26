#!/usr/bin/env bash
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
# Controls for connected.py (review of 684e1d5). Two 10x10 DBU M4 pins at
# (500, 995) and (1095, 995):
# - open.def routes only `M4 ( 1100 1000 ) RECT ( -5 -5 5 5 )`, a patch over
#   the second pin. The net is open and connected.py must exit nonzero (the
#   old RECT branch read the offsets as a second point and invented a wire).
# - joined.def adds a wire between the pins and must pass.
set -u
root=$PWD
d="$root/tests/macro/conncheck"
if out=$(python3 -I "$root/tests/macro/connected.py" "$d/tech.lef" -- "$d/open.def" 2>&1); then
  echo "conncheck: open.def reported connected: $out"; exit 1
fi
case $out in *'1 of 1 nets open: n'*) ;; *) echo "conncheck: open.def: unexpected output: $out"; exit 1 ;; esac
out=$(python3 -I "$root/tests/macro/connected.py" "$d/tech.lef" -- "$d/joined.def" 2>&1) ||
  { echo "conncheck: joined.def reported open: $out"; exit 1; }
echo 'conncheck: RECT-only open net reported open, joined net connected'
