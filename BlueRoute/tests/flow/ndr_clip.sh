#!/bin/bash
# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
# NDR spacing is hard: route the 13-clock clip and check every NDR shape
# with tools/ndr_check.py. Only pin access may use the taper. Check every routing layer
# and reject shorts even at an access.
# Before the hard rule this clip kept 24 violations on M3+.
set -eu
root=$(cd "$(dirname "$0")/../.." && pwd)
bench=$(cd "$root/../.." && pwd)
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
lefs=("${ASAP7_LEF_DIR:?set ASAP7_LEF_DIR}/asap7_tech_1x_201209.lef" "$ASAP7_LEF_DIR/asap7sc7p5t_28_R_1x_220121a.lef")
"${BRX:-$root/brx}" --threads 2 --lef "${lefs[0]}" --lef "${lefs[1]}" --def "$root/tests/flow/ndr-clip.def" \
  --out "$tmp/out.def" > "$tmp/log" 2>&1 || { tail -5 "$tmp/log"; exit 1; }
PYTHONIOENCODING=utf-8 python3 -I "$root/tools/ndr_check.py" "${lefs[@]}" --def "$tmp/out.def" \
  --json "$tmp/v.json" --max-print 0 > /dev/null
PYTHONIOENCODING=utf-8 python3 -I - "$tmp/v.json" <<'PY'
import json, sys
d = json.load(open(sys.argv[1], encoding='utf-8'))
route = [v for v in d['violations'] if not v['access']]
shorts = [v for v in d['violations'] if v['type'] == 'short']
access = len(d['violations']) - len(route)
print(f"ndr clip: {d['ndr_nets']} NDR nets, route violations {len(route)}, pin-access {access}, shorts {len(shorts)}")
for v in route[:5]:
    print('  ', v['net'], v['layer'], v['other'], v['actual_um'], '<', v['required_um'])
sys.exit(1 if route or shorts or d['ndr_nets'] != 13 else 0)
PY
# Both via plates face the same M2 signal. Only VIA12 touches the pin.
python3 -I "$root/tools/ndr_check.py" "${lefs[@]}" --def "$root/tests/flow/ndr-audit.def" \
  --json "$tmp/control.json" --max-print 0 > /dev/null
python3 -I - "$tmp/control.json" <<'PY'
import json, sys
with open(sys.argv[1], encoding='utf-8') as f:
    hits = json.load(f)['violations']
assert sorted((v['layer'], v['type'], v['access']) for v in hits) == [
    ('M2', 'spacing', False), ('M2', 'spacing', True)], hits
PY
