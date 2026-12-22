-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.BSV
open XBlue

/-
  Shared pieces of group K7 (decode, CSRs, page-table walker).

  Lean functions on rule expressions (a call to an undeclared name is a Lean
  call): `xorR(x)`, parity (`^x`), a balanced tree of XORs of the bits; and
  `fits(x, p)`, `x` against a `bitPat "01??…"` (Chisel's `BitPat`),
  which the decoders' tables are written in.

  And rocket-chip's bundles that cross the group's ports: `PTE`, `PMPConfig`,
  `PMP`, `PTWReq`/`ValidPTWReq`, `PTWResp`. Fields are Chisel's, most
  significant first; ports leave out what firtool dropped (`except`).
-/

namespace Examples.Boom.Control

variable {S : XBlue.Sig}

/-- Bit `i` of `x` as a 1-bit expression. -/
def bitAt {w : Nat} (x : XBlue.RExpr S w) (i : Nat) : XBlue.RExpr S 1 :=
  .zext (.slice x i i) 1 (by simp [XBlue.sliceWidth])

/-- XOR of bits `lo .. lo + n - 1`, split in halves. Structural in the
    fuel (`n ≤ fuel + 1` suffices), so it reduces in the kernel: the
    correspondence proofs check the lowered design with `kernel_rfl`, and a
    definition by well-founded recursion stays stuck there. -/
def xorRangeFuel {w : Nat} (x : XBlue.RExpr S w) : Nat → Nat → Nat → XBlue.RExpr S 1
  | _, _, 0 => .const 0
  | _, lo, 1 => bitAt x lo
  | 0, _, _ + 2 => .const 0
  | fuel + 1, lo, n + 2 =>
    let h := (n + 2) / 2
    .binop .xor (xorRangeFuel x fuel lo h) (xorRangeFuel x fuel (lo + h) (n + 2 - h))

/-- XOR of bits `lo .. lo + n - 1`, split in halves. -/
def xorRange {w : Nat} (x : XBlue.RExpr S w) (lo n : Nat) : XBlue.RExpr S 1 :=
  xorRangeFuel x n lo n

/-- Parity of all bits (`^x`). -/
def xorR {w : Nat} (x : XBlue.RExpr S w) : XBlue.RExpr S 1 := xorRange x 0 w

/-- A bit pattern written as Chisel's `BitPat`, most significant bit first,
    `?` for a bit that does not matter: (the bits that matter, their values).
    Folds the character list (`s.toList`, equal to `String.foldl` on `s`): the
    kernel reduces a structural `List.foldl` but not the well-founded
    `String.foldlAux`, which left every pattern constant stuck in `kernel_rfl`. -/
def bitPat (s : String) : Nat × Nat :=
  s.toList.foldl (fun (care, bits) c =>
    (2 * care + (if c == '?' then 0 else 1), 2 * bits + (if c == '1' then 1 else 0))) (0, 0)

/-- `x` fits the pattern. -/
def fits {w : Nat} (x : XBlue.RExpr S w) (p : Nat × Nat) : XBlue.RExpr S 1 :=
  .cmp .eq (.binop .and x (.const (BitVec.ofNat w p.1))) (.const (BitVec.ofNat w p.2))

-- rocket-chip's page-table entry (Sv39)
xblue typedef struct {
  Bit#(10) reserved_for_future; Bit#(44) ppn; Bit#(2) reserved_for_software;
  Bool d; Bool a; Bool g; Bool u; Bool x; Bool w; Bool r; Bool v;
} PTE;

-- physical memory protection: a pmpcfg byte, the address register and the
-- NAPOT mask the CSR file derives from it
xblue typedef struct { Bool l; Bit#(2) res; Bit#(2) a; Bool x; Bool w; Bool r; } PMPConfig;
xblue typedef struct { PMPConfig cfg; Bit#(30) addr; Bit#(32) mask; } PMP;

-- a page-table walk request from a TLB (Sv39: 27 VPN bits)
xblue typedef struct { Bit#(27) addr; Bool need_gpa; Bool vstage1; Bool stage2; } PTWReq;
xblue typedef struct { Bool valid; PTWReq bits; } ValidPTWReq;
xblue typedef struct { Bool valid; ValidPTWReq bits; } DecoupledValidPTWReq;

-- the walker's answer
xblue typedef struct {
  Bool ae_ptw; Bool ae_final; Bool pf; Bool gf; Bool hr; Bool hw; Bool hx;
  PTE pte; Bit#(2) level; Bool fragmented_superpage; Bool homogeneous;
  Bool gpa_valid; Bit#(39) gpa_bits; Bool gpa_is_pte;
} PTWResp;

end Examples.Boom.Control
