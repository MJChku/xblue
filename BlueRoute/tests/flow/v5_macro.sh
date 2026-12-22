#!/usr/bin/env bash
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
# riscv32i crop: one fakeram7_256x32 output pin to one AO22 input. Its route
# climbs to M6, so every V5 must pass the stock deck's V5.M6.AUX.2 expression
# (a V5 edge flush with an M6 line end). Routed and unrouted counts must match.
set -euo pipefail
cd "$(dirname "$0")/../.."
platform="$(dirname "${ASAP7_LEF_DIR:?set ASAP7_LEF_DIR}")"
command -v klayout >/dev/null || { echo "v5-macro: SKIP (klayout not found)"; exit 0; }
lib=$platform/lef
deck=$platform/drc/asap7.lydrc
out=$PWD/build/v5-macro
mkdir -p "$out/tmp"
chmod 700 "$out/tmp"
export QT_QPA_PLATFORM=offscreen TMPDIR="$out/tmp" XDG_RUNTIME_DIR="$out/tmp" KLAYOUT_HOME="$out/tmp" XDG_CACHE_HOME="$out/tmp"
lefs=("$lib/asap7_tech_1x_201209.lef" "$lib/asap7sc7p5t_28_R_1x_220121a.lef" "$lib/fakeram7_256x32.lef")
args=()
for lef in "${lefs[@]}"; do args+=(--lef "$lef"); done
./brx "${args[@]}" --def tests/flow/riscv32i-v5.def --out "$out/routed.def" --threads 1 --seed 701 >"$out/log" 2>&1
grep -q 'BRX_V5_' "$out/routed.def" || { echo 'v5-macro: route no longer uses V5' >&2; exit 1; }
if grep -q ' VIA56' "$out/routed.def"; then echo 'v5-macro: default VIA56 emitted' >&2; exit 1; fi
rule=$(grep -m1 '"V5.M6.AUX.2"' "$deck" | sed 's/&lt;/</g; s/&gt;/>/g; s/&amp;/\&/g')
printf 'source($in_gds)\nreport("v5", $rep)\ndeep\nv5 = input(55, 0)\nm6 = input(60, 0)\n%s\n' "$rule" >"$out/v5.drc"
count() {
  klayout -b -rd def_file="$1" -rd lefs="$(IFS=,; echo "${lefs[*]}")" -rd output="$out/$2.gds" -r tests/deck/v5_layers.py >"$out/$2.klog" 2>&1
  klayout -b -rd in_gds="$out/$2.gds" -rd rep="$out/$2.lyrdb" -r "$out/v5.drc" >>"$out/$2.klog" 2>&1
  python3 -c 'import sys,xml.etree.ElementTree as E;print(len(E.parse(sys.argv[1]).getroot().findall(".//items/item")))' "$out/$2.lyrdb"
}
control=$(count tests/flow/riscv32i-v5.def control)
routed=$(count "$out/routed.def" routed)
rm -f "$out"/*.gds
if [[ $routed != "$control" ]]; then
  echo "v5-macro: V5.M6.AUX.2 routed $routed vs control $control" >&2; exit 1
fi
echo "v5-macro passed (V5.M6.AUX.2 routed $routed = control $control)"
