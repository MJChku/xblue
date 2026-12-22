# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
"""Quantify asymmetric V5 landings independently with TritonRoute."""
import json, os, re, subprocess, sys
from pathlib import Path
root = Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root.parents[1]/"tools"))
os.environ.setdefault("PROBE_TILE", "3456")
import probe
out = root/"build/deck-probes"
out.mkdir(exist_ok=True)
probes=[]
for i in range(3):
    probes.append([("signal",[("V","VIA56",12,16),("W","M5",12,-180,12,16,0,0),
                              ("W","M6",0 if i!=2 else -140,16,180,16,0,0)])])
txt,_,_ =probe.build(probes)
name="brx_via56_left"
decl=f"VIAS 1 ;\n- {name} + RECT M5 ( -12 -27 ) ( 12 27 ) + RECT V5 ( -12 -16 ) ( 12 16 ) + RECT M6 ( -12 -16 ) ( 34 16 ) ;\nEND VIAS\n"
txt=txt.replace("NONDEFAULTRULES 1",decl+"NONDEFAULTRULES 1")
i=txt.index("- p1_signal")
(out/"via.def").write_text(txt[:i]+txt[i:].replace(" VIA56"," "+name))
(out/"via.tcl").write_text(f"set_thread_count 1\nread_lef {probe.LEF}/asap7_tech_1x_201209.lef\nread_lef {probe.LEF}/asap7sc7p5t_28_R_1x_220121a.lef\nread_def {out}/via.def\ndrt::check_drc -output_file {out}/via.rpt\n")
with (out/"via.log").open("w") as log:
    subprocess.run([probe.OR,"-no_init","-exit",str(out/"via.tcl")],stdout=log,stderr=subprocess.STDOUT,check=True)
data=(out/"via.rpt").read_text()
counts={f"p{i}_signal":len(re.findall(r"srcs:[^\n]*\b"+f"p{i}_signal"+r"\b",data)) for i in range(3)}
print(json.dumps(counts))
if data.strip():
    sys.exit("Unexpected DRT markers on an asymmetric M6 landing")
