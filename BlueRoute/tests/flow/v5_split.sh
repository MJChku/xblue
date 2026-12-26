#!/usr/bin/env bash
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
# Two M6 runs whose only legal V5 split is past the nearest 32 M7 columns
# (42nd and 43rd), as the through-wire split fails: M7 is blocked near the
# cut, at the die edge in the second. Both V5s must fit with no default
# VIA56, and the stock deck's V5.M6.AUX.2 must count as on the unrouted input.
set -euo pipefail
cd "$(dirname "$0")/../.."
platform=${ORFS_DIR:-OpenROAD-flow-scripts}/flow/platforms/asap7
lib=$platform/lef
deck=$platform/drc/asap7.lydrc
out=$PWD/build/v5-split
mkdir -p "$out/tmp"
chmod 700 "$out/tmp"
export QT_QPA_PLATFORM=offscreen TMPDIR="$out/tmp" XDG_RUNTIME_DIR="$out/tmp" KLAYOUT_HOME="$out/tmp" XDG_CACHE_HOME="$out/tmp"
lefs=("$lib/asap7_tech_1x_201209.lef" "$lib/asap7sc7p5t_28_R_1x_220121a.lef")
args=()
for lef in "${lefs[@]}"; do args+=(--lef "$lef"); done
rule=$(grep -m1 '"V5.M6.AUX.2"' "$deck" | sed 's/&lt;/</g; s/&gt;/>/g; s/&amp;/\&/g')
printf 'source($in_gds)\nreport("v5", $rep)\ndeep\nv5 = input(55, 0)\nm6 = input(60, 0)\n%s\n' "$rule" >"$out/v5.drc"
# A command substitution clears errexit: each step returns its own failure,
# and no report from an earlier run is left to read.
count() {
  rm -f "$out/$2.gds" "$out/$2.lyrdb"
  klayout -b -rd def_file="$1" -rd lefs="$(IFS=,; echo "${lefs[*]}")" -rd output="$out/$2.gds" -r tests/deck/v5_layers.py >"$out/$2.klog" 2>&1 || return $?
  klayout -b -rd in_gds="$out/$2.gds" -rd rep="$out/$2.lyrdb" -r "$out/v5.drc" >>"$out/$2.klog" 2>&1 || return $?
  python3 -c 'import sys,xml.etree.ElementTree as E;print(len(E.parse(sys.argv[1]).getroot().findall(".//items/item")))' "$out/$2.lyrdb"
}
for case in far-split die-edge; do
  ./brx "${args[@]}" --def tests/flow/v5-$case.def --out "$out/$case.def" --threads 1 --seed 701 >"$out/$case.log" 2>&1
  grep -q '^\[V5\] flush M6 landings 2 remaining default 0$' "$out/$case.log" ||
    { echo "v5-split $case: $(grep '^\[V5\]' "$out/$case.log" || echo 'no V5 fit')" >&2; exit 1; }
  if grep -q ' VIA56' "$out/$case.def"; then echo "v5-split $case: default VIA56 emitted" >&2; exit 1; fi
  control=$(count tests/flow/v5-$case.def $case-control)
  routed=$(count "$out/$case.def" $case-routed)
  rm -f "$out"/*.gds
  if [[ $routed != "$control" ]]; then
    echo "v5-split $case: V5.M6.AUX.2 routed $routed vs control $control" >&2; exit 1
  fi
  echo "v5-split $case passed (2 V5s fitted, V5.M6.AUX.2 routed $routed = control $control)"
done
