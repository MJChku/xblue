#!/usr/bin/env python3
"""The lowered core's SV as a starting point for hand optimization.

`convert(text, core, name, patches, extra)` takes the SV that CcNoc/Emit.lean
prints for an XBlue design (the core module `<top>_rules_core`: the verified
lowering, folded, shared subexpressions in `_s<k>` wires) and returns the
same circuit in plain Verilog, as module `name` (written for the earlier
lowering's SV format):

* `logic` becomes `wire` or `reg`, `always_ff` becomes `always`;
* each array `logic [w-1:0] memK [0:n-1]` becomes n registers `memK_e<i>`
  (no reset, as the array), each written by the array's writes in order
  (the last one of a cycle wins), and each read `memK[idx]` a binary mux tree
  on the index bits: what Yosys's `memory_map` makes of the array, written out
  (as a register file rather than one vector with shifts);
* `patches` {wire or register: new right-hand side} replaces an `assign`'s
  right-hand side or a register's next-state expression; `extra` lines are
  added before the first assign (new wires).

The register relation for the proof and the co-simulation: `memK_e<i>` is
the lowered array `memK`'s entry i (word i of the lowered
memory); every other register keeps its name.
"""
import re

def find_close(s, i, o='[', c=']'):
    """index of the bracket closing the one at s[i]"""
    d = 0
    for j in range(i, len(s)):
        if s[j] == o: d += 1
        elif s[j] == c:
            d -= 1
            if d == 0: return j
    raise ValueError('unbalanced')

def tree(entries, idx, bits, lo=0, b=None):
    """mux tree selecting entries[lo .. lo + 2^b) by idx's low b bits"""
    if b is None: b = bits
    if b == 0: return entries[lo] if lo < len(entries) else entries[0]
    half = 1 << (b - 1)
    if lo + half >= len(entries):     # the upper half is out of range
        return tree(entries, idx, bits, lo, b - 1)
    return f'({idx}[{b-1}] ? {tree(entries, idx, bits, lo + half, b - 1)} : {tree(entries, idx, bits, lo, b - 1)})'

def convert(text, core, name, patches=None, extra=None):
    patches = dict(patches or {})
    m = re.search(r'module\s+' + re.escape(core) + r'\s*\((.*?)\);(.*?)\nendmodule', text, re.S)
    ports, body = m[1], m[2]
    ports = re.sub(r'\b(input|output)\s+logic\s+', r'\1 ', ports)
    mems = {n: (int(w) + 1, int(d) + 1) for w, n, d in re.findall(r'^\s*logic \[(\d+):0\] (mem\d+) \[0:(\d+)\];', body, re.M)}
    decls = {}
    for w, n in re.findall(r'^\s*logic (?:\[(\d+):0\] )?(\w+);', body, re.M):
        decls[n] = int(w) + 1 if w else 1
    regs, memw = {}, {k: [] for k in mems}
    for blk in re.findall(r'always_ff @\(posedge clk\) begin\n(.*?)\n  end', body, re.S):
        r = re.fullmatch(r'\s*if \(rst\) (\w+) <= (.*?);\n\s*else \1 <= (.*?);', blk, re.S)
        if r: regs[r[1]] = (r[2], r[3]); continue
        for en, mem, addr, data in re.findall(r'if \((.*?)\) (mem\d+)\[(.*?)\] <= (.*?);', blk):
            memw[mem].append((en, addr, data))
    assigns = re.findall(r'^\s*assign (\w+) = (.*);$', body, re.M)
    out_ports = set(re.findall(r'output (?:\[\d+:0\] )?(\w+)', ports))
    L = [f'// From the lowered core {core} (CcNoc/Emit.lean) by Opt/from_lowered.py, then hand-optimized.',
         f'module {name}({ports});']
    for n, w in decls.items():
        kind = 'reg' if n in regs else 'wire'
        L.append(f'  {kind} ' + (f'[{w-1}:0] ' if w > 1 else '') + n + ';')
    for k, (w, d) in mems.items():
        for i in range(d):
            L.append(f'  reg [{w-1}:0] {k}_e{i};')
    L += list(extra or [])
    head, L, W = L, [], []
    rd = [0]
    def reads(e):
        # memK[idx] -> a mux tree over the entries (idx in a wire of its own)
        out, i = '', 0
        while True:
            mm = re.search(r'\b(mem\d+)\[', e[i:])
            if not mm: return out + e[i:]
            s = i + mm.start(); b = i + mm.end() - 1; c = find_close(e, b)
            k = mm[1]; w, d = mems[k]
            bits = max(1, (d - 1).bit_length())
            iw = f'{k}_idx{rd[0]}'; rd[0] += 1
            W.append(f'  wire [{bits-1}:0] {iw} = {reads(e[b+1:c])};')
            out += e[i:s] + tree([f'{k}_e{j}' for j in range(d)], iw, bits)
            i = c + 1
    for n, rhs in assigns:
        rhs = patches.pop(n, rhs)
        L.append(f'  assign {n} = {reads(rhs)};')
    # one block, `if (rst) begin <resets> end else begin <next states> end`:
    # each register's reset value (its power-on value, as in the lowered
    # module)
    L.append('  always @(posedge clk) begin')
    L.append('    if (rst) begin')
    for n, (init, nxt) in regs.items():
        L.append(f'      {n} <= {init};')
    L.append('    end else begin')
    for n, (init, nxt) in regs.items():
        nxt = patches.pop(n, nxt)
        L.append(f'      {n} <= {reads(nxt)};')
    L.append('    end')
    L.append('  end')
    for k, (w, d) in mems.items():
        bits = max(1, (d - 1).bit_length())
        L.append('  always @(posedge clk) begin')
        for i in range(d):
            for en, addr, data in memw[k]:
                L.append(f"    if (({reads(en)}) & (({reads(addr)}) == {bits}'d{i})) {k}_e{i} <= {reads(data)};")
        L.append('  end')
    if patches: raise KeyError(f'patches for unknown names: {sorted(patches)}')
    L.append('endmodule')
    return '\n'.join(head + W + L) + '\n'

def mem_map(text, core):
    """{opt register: [lowered register, lsb]} for the array entries"""
    m = re.search(r'module\s+' + re.escape(core) + r'\s*\((.*?)\);(.*?)\nendmodule', text, re.S)
    out = {}
    for w, n, d in re.findall(r'^\s*logic \[(\d+):0\] (mem\d+) \[0:(\d+)\];', m[2], re.M):
        for i in range(int(d) + 1):
            out[f'{n}_e{i}'] = [n, (int(w) + 1) * i]
    return out

# FIFO2.v's data0 next state in the lowered design (Prims.lean's mkFIFO2):
# (guard ? ((di ? enqD : 0) | (d1 ? data1 : 0) | (hold ? data0 : 0)) : data0)
FIFO2 = re.compile(r"\((\w+) \? \(\(\(\((.*?)\) \? (\w+) : \d+'h0\) \| \(\((\w+ & \w+)\) \? (c_\w+_data1_reg) : \d+'h0\)\) \| \((.*)\) \? (c_\w+_data0_reg) : \d+'h0\)\) : \7\)")

def fifo2_patches(rhs, fifos, raw=()):
    """{wire: new rhs} turning each FIFO2 `f`'s data0 AND-OR into
    `di ? enqD : (d1 ? data1 : data0)`: equal whenever the FIFO is not
    full and empty at once (`c_f_empty_reg | c_f_full_reg`, FIFO2's invariant;
    then exactly one of di, d1, hold holds). For f in `raw` the enqueued value
    is taken without the wire default's gating (`di` implies the enqueue);
    returns (patches, extra wire lines)."""
    patches, extra = {}, []
    for f in fifos:
        [(n, e)] = [(n, e) for n, e in rhs.items() if e.endswith(f': c_{f}_data0_reg)') and 'data1_reg : ' in e]
        m = FIFO2.fullmatch(e)
        assert m, f
        guard, di, enqd, d1, data1, _, data0 = m.groups()
        assert rhs[guard] == "1'h1", f
        if f in raw:
            g = re.fullmatch(r'\((\w+) \? (.*) : c_' + f + r'_enqD_init\)', rhs[enqd])
            w = re.search(r"(\d+)'h0\)", e)[1]
            extra.append(f'  wire [{int(w)-1}:0] {f}_enq_raw = {g[2]};')
            enqd = f'{f}_enq_raw'
        patches[n] = f'(({di}) ? {enqd} : (({d1}) ? {data1} : {data0}))'
    return patches, extra
