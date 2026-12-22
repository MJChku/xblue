# Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
"""Replay an exposed via pair at a seam of the four-by-four acceptance check."""
import json
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import probe

def check(repaired):
    directory = root / 'runs/round2/worker-tile'
    directory.mkdir(parents=True, exist_ok=True)
    prefix = 'fixed-' if repaired else ''
    probe.TILE = 126353
    center = probe.TILE // 2
    x, upper = 31941, 57897
    lower = 57660 if repaired else 57852
    items = [('W','M3',x,lower-8,x,upper+8), ('V','VIA23',x,upper), ('V','VIA34',x,lower),
             ('W','M2',x-5,upper,x+14,upper), ('W','M4',x-11,lower,x+400,lower)]
    shapes = [tuple(value-center if index >= 2 else value for index,value in enumerate(item))
              for item in items]
    definition, _, _ = probe.build([[('victim', shapes)]])
    path = directory / (prefix+'probe.def')
    path.write_text(definition)
    lines = ['set_thread_count 4', f'read_lef {probe.LEF}/asap7_tech_1x_201209.lef',
             f'read_lef {probe.LEF}/asap7sc7p5t_28_R_1x_220121a.lef', f'read_def {path}']
    box = ' '.join(str(i*probe.TILE//4) for i in (1,1,2,2))
    for name, options in [('full',''),('tile',f'-box {{{box}}}')]:
        lines.append(f'drt::check_drc {options} -output_file {directory}/{prefix}{name}.rpt')
    script = directory / (prefix+'probe.tcl')
    script.write_text('\n'.join(lines)+'\n')
    proc = subprocess.run([probe.OR,'-no_init','-exit',str(script)], capture_output=True,text=True,check=True)
    (directory/(prefix+'probe.log')).write_text(proc.stdout+proc.stderr)
    assert 'ERROR' not in proc.stdout + proc.stderr
    results = []
    for name in ('full','tile'):
        report = (directory/(prefix+name+'.rpt')).read_text()
        expected = 4 if name=='full' and not repaired else 0
        observed = report.count('on Layer M3')
        assert report.count('violation type:') == observed == expected, (name, repaired, report)
        results.append(dict(repaired=repaired,query=name,expected=expected,markers=observed))
    return results

if __name__=='__main__':
    outcomes = check(False) + check(True)
    (root/'runs/round2/worker-tile/results.json').write_text(json.dumps(outcomes,indent=2)+'\n')
    print('4/4 full-die and tile seam assertions passed')
