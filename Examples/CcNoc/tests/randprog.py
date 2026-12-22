#!/usr/bin/env python3
"""Random two-core RV32I programs that fight over a few cache lines.

    randprog.py SEED OUT.hex [--ops N] [--tags T] [--sets S]

Both cores run straight-line code chosen by the seed (with --private each
core has its own copy of the data, so lines are not shared): loads and stores
(word, half, byte) to T tags x S sets x 16 words of shared data (so lines
map to the same L1 set and evict each other, and alternate home nodes),
ALU operations, and now and then an MMIO print of a register. Core 0 then
spins for a while and writes the exit register; core 1 ends in a loop.
The output is in elf2hex's format (word addresses, `@` lines), like the
repo's test/build/*.hex, so the repo's scripts make mem.vmh/memlines.vmh.
"""
import argparse, random

def r_type(f7, rs2, rs1, f3, rd, op): return (f7 << 25) | (rs2 << 20) | (rs1 << 15) | (f3 << 12) | (rd << 7) | op
def i_type(imm, rs1, f3, rd, op): return ((imm & 0xfff) << 20) | (rs1 << 15) | (f3 << 12) | (rd << 7) | op
def s_type(imm, rs2, rs1, f3, op):
    imm &= 0xfff
    return ((imm >> 5) << 25) | (rs2 << 20) | (rs1 << 15) | (f3 << 12) | ((imm & 31) << 7) | op
def u_type(imm20, rd, op): return ((imm20 & 0xfffff) << 12) | (rd << 7) | op
def b_type(imm, rs2, rs1, f3):
    imm &= 0x1fff
    return (((imm >> 12) & 1) << 31) | (((imm >> 5) & 63) << 25) | (rs2 << 20) | (rs1 << 15) | (f3 << 12) | \
           (((imm >> 1) & 15) << 8) | (((imm >> 11) & 1) << 7) | 0x63
def j_type(imm, rd):
    imm &= 0x1fffff
    return (((imm >> 20) & 1) << 31) | (((imm >> 1) & 1023) << 21) | (((imm >> 11) & 1) << 20) | \
           (((imm >> 12) & 255) << 12) | (rd << 7) | 0x6f

def li(rd, v):
    v &= 0xffffffff
    hi, lo = (v + 0x800) >> 12, v & 0xfff
    lo = lo - 4096 if lo >= 2048 else lo
    return [u_type(hi, rd, 0x37), i_type(lo, rd, 0, rd, 0x13)]

DATA = 0x20000          # data region (byte address), far from the code
REGS = list(range(5, 13))   # x5..x12 hold values
BASES = [28, 29, 30, 31]    # one base register per tag
MMIO = 27                   # 0xf000fff0

def block(rng, ops, tags, sets, core, private=False):
    code = []
    base = DATA + (core * 0x1000 if private else 0)   # (other L1 and L2 sets: no L2 conflict)
    for k in range(tags):
        code += li(BASES[k], base + k * 8192)
    code += li(MMIO, 0xf000fff0)
    for r in REGS:
        code += li(r, rng.randrange(1 << 32) if rng.random() < 0.5 else rng.randrange(16) + core * 1000)
    for _ in range(ops):
        k = rng.randrange(tags); s = rng.randrange(sets); w = rng.randrange(16)
        off = s * 64 + w * 4
        rd, rs = rng.choice(REGS), rng.choice(REGS)
        x = rng.random()
        if x < 0.30:   # load: lw lh lhu lb lbu
            f3 = rng.choice([2, 2, 2, 1, 5, 0, 4])
            o = off + (rng.randrange(2) * 2 if f3 in (1, 5) else rng.randrange(4) if f3 in (0, 4) else 0)
            code.append(i_type(o, BASES[k], f3, rd, 0x03))
        elif x < 0.60:  # store: sw sh sb
            f3 = rng.choice([2, 2, 1, 0])
            o = off + (rng.randrange(2) * 2 if f3 == 1 else rng.randrange(4) if f3 == 0 else 0)
            code.append(s_type(o, rs, BASES[k], f3, 0x23))
        elif x < 0.90:  # ALU
            if rng.random() < 0.5:
                code.append(i_type(rng.randrange(-2048, 2048), rs, rng.choice([0, 4, 6, 7]), rd, 0x13))
            else:
                f3, f7 = rng.choice([(0, 0), (0, 0x20), (4, 0), (6, 0), (7, 0), (2, 0), (3, 0)])
                code.append(r_type(f7, rng.choice(REGS), rs, f3, rd, 0x33))
        elif x < 0.95:  # a short forward branch over one instruction
            code.append(b_type(8, rng.choice(REGS), rs, rng.choice([0, 1, 4, 5, 6, 7])))
            code.append(i_type(1, rd, 0, rd, 0x13))
        else:           # print an integer
            code.append(s_type(4, rs, MMIO, 2, 0x23))
    return code

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('seed', type=int); ap.add_argument('out')
    ap.add_argument('--ops', type=int, default=400)
    # Two tags 8 KiB apart share an L1 set but not an L2 line (and live on
    # different home nodes). More tags make dirty L2 evictions, which deadlock
    # the original system: the node waits for an answer to every main-memory
    # request (Node.bsv sendL2ToMem/getMemResp) and memory answers no write.
    ap.add_argument('--tags', type=int, default=2)
    ap.add_argument('--sets', type=int, default=4)
    ap.add_argument('--private', action='store_true', help='each core its own data (no sharing)')
    ap.add_argument('--spin', type=int, default=3000, help='core 0 waits this many loop iterations before exit')
    a = ap.parse_args()
    rng = random.Random(a.seed)
    b0 = block(rng, a.ops, a.tags, a.sets, 0, a.private)
    b1 = block(rng, a.ops, a.tags, a.sets, 1, a.private)
    # core 0: block, spin, exit; core 1: block, loop
    spin = li(13, a.spin) + [i_type(-1, 13, 0, 13, 0x13), b_type(-4, 0, 13, 1)]
    tail0 = spin + [s_type(8, 0, MMIO, 2, 0x23), j_type(0, 0)]
    tail1 = [j_type(0, 0)]
    head = [0xf1402573]                  # csrr a0, mhartid
    body0 = b0 + tail0
    # bnez a0, core1: skip over core 0's code
    head.append(b_type(4 * (len(body0) + 1), 0, 10, 1))
    prog = head + body0 + b1 + tail1
    with open(a.out, 'w') as f:
        f.write('@0\n')
        for w in prog: f.write(f'{w:x}\n')
        f.write('@100000000\n')       # elf2hex's trailing line (the scripts drop it)

if __name__ == '__main__':
    main()
