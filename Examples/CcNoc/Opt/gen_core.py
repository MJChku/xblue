#!/usr/bin/env python3
"""Writes Opt/CoreOpt.sv: the hand-optimized core (mkpipelinedTest's ports).

Starts from the lowered core (from_lowered.py: the same circuit, arrays
written out) and replaces a few expressions; everything else, and every
register, is the lowered design's. The changes (PLAN.md, "Core"):

1. FIFO2 data0 (f2d, d2e, e2w, retired, squashed): the lowered next state is
   `(di ? enqD : 0) | (d1 ? data1 : 0) | (hold ? data0 : 0)`, an AND-OR with
   no enable; it is `di ? enqD : (d1 ? data1 : data0)` whenever the FIFO is
   not both full and empty (`empty_reg | full_reg`, an invariant of FIFO2.v:
   the state relation is equality plus this invariant). For f2d (on the
   critical path) the enqueued value is also taken ungated: `di` implies the
   enqueue.
2. Misprediction (`ppc != nextPc`): compared against each candidate target
   in parallel, the candidate's select picking the result, instead of after
   the select.
   Each comparison of a sum with a value is carry-free (`sum_eq` below):
   a + b + cin == k iff the carries that k implies, t = a ^ b ^ k, are the
   carries a and b produce: t[0] == cin and t[i+1] == maj(a[i], b[i], t[i]).
   The same test decides isMMIO of the effective address in execute's guard.
3. Fetch's `pc + 4` after a redirect: `nextPc + 4` from the candidates
   (pc + 8, pc + (imm + 4), (rv1 + (imm + 4)) & ~1), selected like nextPc,
   instead of an adder after the redirect mux.

    python3 gen_core.py [LOWERED.sv] > CoreOpt.sv
"""
import os, re, sys
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
import from_lowered as fl

SRC = Path(sys.argv[1] if len(sys.argv) > 1 else
           Path(os.environ.get('CCNOC_SCRATCH', '/tmp/xblue/ccnoc-build')) / 'cosim/mkpipelined/mkpipelined_xb.sv')
text = SRC.read_text()
body = re.search(r'module mkpipelined_rules_core.*?endmodule', text, re.S)[0]
rhs = dict(re.findall(r'^\s*assign (\w+) = (.*);$', body, re.M))

# 1. FIFO2 data0
patches, extra = fl.fifo2_patches(rhs, ['f2d', 'd2e', 'e2w', 'retired', 'squashed'], raw=['f2d'])

# 2. misprediction, against each candidate target, with carry-free comparisons
def sum_eq(tag, a, b, k, w, cin="1'b0"):
    """a wire `eq_<tag>`: a + b + cin == k (w bits), with no carry chain"""
    extra.extend([f'  wire [{w-1}:0] t_{tag} = (({a}) ^ ({b})) ^ ({k});',
                  f'  wire [{w-1}:0] m_{tag} = (({a}) & ({b})) | ((({a}) | ({b})) & t_{tag});',
                  f'  wire eq_{tag} = (t_{tag} == {{m_{tag}[{w-2}:0], {cin}}});'])
    return f'eq_{tag}'
npc = rhs['_s477']
assert npc == '(_s445 ? _s448 : _s476)' and rhs['_s476'] == '(_s451 ? _s452 : _s475)' \
    and rhs['_s475'] == '(_s454 ? _s456 : _s474)' and rhs['_s474'] == '(_s473 ? _s452 : _s448)'
assert rhs['_s478'] == '(c_d2e_data0_reg[144:113] != _s477)'
PC, PPC, RV1, IMM = 'c_d2e_data0_reg[176:145]', 'c_d2e_data0_reg[144:113]', 'c_d2e_data0_reg[111:80]', '_s380'
extra.append(f'  wire mis448 = ~{sum_eq("pc4", PC, "32'h4", PPC, 32)};')
extra.append(f'  wire mis452 = ~{sum_eq("br", PC, IMM, PPC, 32)};')
# (rv1 + imm) & ~1 == ppc: ppc[0] is 0 and the sum's bits 31..1 are ppc's (its bit 0 has no carry-in)
extra.append(f'  wire mis456 = ~(~{PPC}[0] & {sum_eq("jr", RV1, IMM, "{" + PPC + "[31:1], " + RV1 + "[0] ^ " + IMM + "[0]}", 32)});')
patches['_s478'] = '(_s445 ? mis448 : (_s451 ? mis452 : (_s454 ? mis456 : (_s473 ? mis452 : mis448))))'
# isMMIO({ea[31:2], 2'b0}): ea[31:2] is one of three constants; the carry into bit 2 from bits 1..0
assert rhs['_s381'] == f'({RV1} + {IMM})' and rhs['_s382'] == '_s381[31:2]' and rhs['_s383'] == "{_s382, 2'h0}"
assert rhs['_s391'] == '(_s388 | _s390)' and rhs['_s388'] == '(_s385 | _s387)'
assert [rhs[x] for x in ('_s385', '_s387', '_s390')] == ["(_s383 == 32'hf000fff0)", "(_s383 == 32'hf000fff4)", "(_s383 == 32'hf000fff8)"]
extra.append(f'  wire ea_c2 = ({RV1}[1] & {IMM}[1]) | (({RV1}[1] | {IMM}[1]) & ({RV1}[0] & {IMM}[0]));')
mm = [sum_eq(f'mmio{i}', f'{RV1}[31:2]', f'{IMM}[31:2]', f"30'h{k >> 2:x}", 30, 'ea_c2')
      for i, k in enumerate((0xf000fff0, 0xf000fff4, 0xf000fff8))]
patches['_s391'] = '(' + ' | '.join(mm) + ')'

# 3. the fetched pc + 4
assert rhs['_s448'] == "(c_d2e_data0_reg[176:145] + 32'h4)"
assert rhs['_s452'] == '(c_d2e_data0_reg[176:145] + _s380)'
assert rhs['_s381'] == '(c_d2e_data0_reg[111:80] + _s380)' and rhs['_s456'] == "(_s381 & 32'hfffffffe)"
assert rhs['_t30'] == '(_t25 ? (_s331 ? (_s478 ? _s477 : _t16) : _t16) : _t16)'
assert rhs['_s862'] == "(_t30 + 32'h4)"
extra += ["  wire [31:0] imm4 = (_s380 + 32'h4);",
          "  wire [31:0] pc8 = (c_d2e_data0_reg[176:145] + 32'h8);",
          "  wire [31:0] tgt4 = (c_d2e_data0_reg[176:145] + imm4);",
          "  wire [31:0] jr4 = ((c_d2e_data0_reg[111:80] + imm4) & 32'hfffffffe);",
          "  wire [31:0] npc4 = (_s445 ? pc8 : (_s451 ? tgt4 : (_s454 ? jr4 : (_s473 ? tgt4 : pc8))));"]
patches['_s862'] = "((_t25 & _s331 & _s478) ? npc4 : (_t16 + 32'h4))"

sys.stdout.write(fl.convert(text, 'mkpipelined_rules_core', 'mkpipelined_opt_core', patches, extra))
