#!/usr/bin/env python3
"""Writes Opt/L2Opt.sv: the hand-optimized mkCache (its test top's ports).

Starts from the lowered core (from_lowered.py: the same circuit, arrays
written out) and replaces the data0 next state of its FIFO2s (['outterReqQ', 'outterRespQ']) by a
mux with an enable (from_lowered.fifo2_patches; the state relation is
equality plus FIFO2's invariant). Everything else is the lowered design's.

    python3 gen_l2.py [LOWERED.sv] > L2Opt.sv
"""
import os, re, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import from_lowered as fl

SRC = Path(sys.argv[1] if len(sys.argv) > 1 else
           Path(os.environ.get('CCNOC_SCRATCH', '/tmp/xblue/ccnoc-build')) / 'cosim/mkCache/mkCache_xb.sv')
text = SRC.read_text()
body = re.search(r'module mkCache_rules_core.*?endmodule', text, re.S)[0]
rhs = dict(re.findall(r'^\s*assign (\w+) = (.*);$', body, re.M))
patches, extra = fl.fifo2_patches(rhs, ['outterReqQ', 'outterRespQ'])
sys.stdout.write(fl.convert(text, 'mkCache_rules_core', 'mkCache_opt_core', patches, extra))
