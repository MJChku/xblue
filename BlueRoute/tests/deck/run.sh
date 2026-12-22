#!/usr/bin/env bash
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
set -euo pipefail
cd "$(dirname "$0")/../.."
source tools/job_slot.sh
root=$PWD
out=$root/build/deck-probes
mkdir -p "$out"/{tmp,home}
chmod 700 "$out/tmp"
cd "$out"
export QT_QPA_PLATFORM=offscreen XDG_RUNTIME_DIR="$out/tmp" TMPDIR="$out/tmp" KLAYOUT_HOME="$out/home" XDG_CACHE_HOME="$out/tmp" PYTHONDONTWRITEBYTECODE=1
klayout -b -rd output="$out/probes.gds" -r "$root/tests/deck/generate.py"
klayout -b -rd in_gds="$out/probes.gds" -rd report_file="$out/rules.lyrdb" -r "$(dirname "$ASAP7_LEF_DIR")"/drc/asap7.lydrc
python3 "$root/tests/deck/verify.py" "$out/rules.lyrdb" >"$out/klayout.json"
python3 "$root/tests/deck/via_def.py" >"$out/drt.json"
for fixture in opposite-ends macro-upper; do
  master=direct
  if [[ $fixture == macro-upper ]]; then master=upper_macro; fi
  klayout -b -rd output="$out/$fixture.gds" -rd def_file="$root/build/access-probes/$fixture.def" -rd cell_lef="$root/tests/flow/$master.lef" -r "$root/tests/deck/read_routed.py"
  klayout -b -rd in_gds="$out/$fixture.gds" -rd report_file="$out/$fixture.lyrdb" -r "$(dirname "$ASAP7_LEF_DIR")"/drc/asap7.lydrc
  python3 - "$fixture" <<'CHECK'
from pathlib import Path
from collections import Counter
import json, sys
import xml.etree.ElementTree as ET
fixture = Path(sys.argv[1])
counts = Counter(item.findtext("category") for item in ET.parse(fixture.with_suffix(".lyrdb")).findall(".//items/item"))
fixture.with_suffix(".json").write_text(json.dumps(counts)+"\n")
if counts:
    raise SystemExit(f"{fixture} has routing markers {counts}")
CHECK
done
