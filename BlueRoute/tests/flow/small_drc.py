# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
"""Single-threaded DRT probes for the 6 µm by 6 µm access fixtures."""
import json
from pathlib import Path
import re
import subprocess
import sys

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import probe
import shutil
if not shutil.which(probe.OR):
    print("access-drc: SKIP (set OPENROAD to an OpenROAD binary)"); sys.exit(0)

work = root / "build" / "access-probes"
work.mkdir(parents=True, exist_ok=True)
tech = probe.LEF / "asap7_tech_1x_201209.lef"
counts = {}
for name, master in (("direct", "direct"), ("recessed", "recessed"), ("interior", "interior"),
                     ("via-name", "recessed"), ("through-pins", "direct"), ("upper-end", "direct"),
                     ("upper-through", "direct"), ("macro-landing", "interior"),
                     ("opposite-ends", "direct"), ("subtree-bridge", "direct"),
                     ("macro-upper", "upper_macro"), ("pg-lead-base", "pg-lead"),
                     ("pg-lead-pin", "pg-lead"), ("pg-lead-rect", "pg-lead"),
                     ("pg-lead-wire", "pg-lead"), ("pg-lead-far-rect", "pg-lead"),
                     ("pg-lead-far-wire", "pg-lead"), ("dual-lead", "dual-lead")):
    source = root / "tests" / "flow" / name
    lef = source.with_name(master + ".lef")
    routed = work / (name + ".def")
    with (work / (name + ".log")).open("w") as log:
        subprocess.run([str(root / "brx"), "--threads", "1", "--lef", str(tech), "--lef",
                        str(lef), "--def", str(source.with_suffix(".def")),
                        "--out", str(routed)], stdout=log, stderr=log, check=True)
    text = routed.read_text()
    if name == "via-name":
        assert "VIAS 2 ;" in text and "BRX_V3_M4_PIN_1" in text
        assert re.search(r"NEW M3 .* BRX_V3_M4_PIN_1", text)
    if name in ("upper-end", "upper-through", "opposite-ends", "macro-upper"):
        assert "BRX_V5_" in text and " VIA56" not in text
    if name in ("upper-through", "opposite-ends"):
        assert text.count(" VIA67") >= 2
    if name == "macro-landing":
        # There is no external routing tree to supply missing landing area.
        assert " VIA45" in text and re.search(r"(?:ROUTED|NEW) M5 \( .*? \) \( .*? \)", text)
    if name == "through-pins":
        for origin in (1080, 2160, 2700, 3240, 3780):
            assert f"( {origin+62} 1125 )" in text
    grid = "GCELLGRID X 0 DO 11 STEP 570 ;\nGCELLGRID Y 0 DO 11 STEP 570 ;\n"
    # pg-lead-*: a macro lead beside a wide M4 VDD pin, RECT or wire needs the
    # 72 nm PRL spacing; drt extends a special box without SHAPE by half its
    # width (review round 3, finding 1). pg-lead-far-*: the box starts 60 nm
    # further out, so only that extension separates the lead from the box.
    # These cases also check their unrouted input, so a marker on the routed
    # DEF belongs to the router.
    checks = [(name, text)]
    if name.startswith(("pg-lead", "dual-lead")):
        checks.append((name + "-unrouted", source.with_suffix(".def").read_text(encoding="utf-8")))
    for tag, body in checks:
        normalized = work / (tag + "-checked.def")
        normalized.write_text(body.replace("COMPONENTS ", grid + "COMPONENTS ", 1))
        report = work / (tag + ".rpt")
        report.unlink(missing_ok=True)
        tcl = work / (tag + ".tcl")
        tcl.write_text(f"set_thread_count 1\nread_lef {{{tech}}}\nread_lef {{{lef}}}\n"
                       f"read_def {{{normalized}}}\ndrt::check_drc -output_file {{{report}}}\n")
        with (work / (tag + "-drc.log")).open("w") as log:
            subprocess.run([probe.OR, "-no_init", "-exit", str(tcl)], stdout=log, stderr=log, check=True)
        counts[tag] = re.findall(r"^violation type: (.+)$", report.read_text(), re.M)
path = work / "drc.json"
path.write_text(json.dumps(counts, indent=2) + "\n")
print(path.read_text())
if any(counts.values()):
    sys.exit(1)
