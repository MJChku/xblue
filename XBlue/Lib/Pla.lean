-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Lean
import XBlue.Core.Rule
/-
  XBlue.Pla — two-level logic for decode tables.

  A decode table is written readably: one row per opcode, `X` for a field
  the row does not care about, and a default for opcodes the table does not
  list (`Table`). `qmc` minimizes it to a PLA: for each output bit an OR of
  product terms, possibly inverted (`Pla`). `Pla.toRExpr` prints that PLA as
  an expression, so the hardware is the sum of products, as a Chisel
  `DecodeLogic` would make it, not a chain of opcode comparisons.

  The minimizer is Chisel's `QMCMinimizer` (chisel 6.7.0,
  `chisel3.util.experimental.decode`), the one Chisel's `DecodeLogic`
  uses, transcribed step by step, so a decode table minimizes to the cover the
  pinned SV was printed from. That matters beyond depth: where a table says
  `X` (a field a row does not care about, or a default of `?`), the cover
  decides the value, and co-simulation compares it with Chisel's.

  Verification does not trust the minimizer. It runs at elaboration time
  (`qmc%`), and only its result enters the design, as a literal. The command

      minimize fpCtrl := fpTable

  defines `fpCtrl : Pla` that way and proves `fpCtrl.agrees fpTable = true`
  by `decide`: on every input, every bit the table fixes (a row's cared bit,
  or the default's for an unlisted input) is the PLA's. `agrees_sound` turns
  that into a statement about the expression: `toRExpr_sound` says the
  expression `p.toRExpr n x` evaluates, bit by bit, to what the table asks
  for, wherever it asks. (It also checks `Table.wf`: rows do not overlap.)

  The check enumerates all `2 ^ inW` inputs, so it is for narrow inputs
  (a 7-bit micro-op code takes seconds); a 32-bit instruction decoder
  (`DecodeUnit`) needs a cube-based check instead.
-/

namespace XBlue.Logic

/-! ### Bit patterns and tables -/

/-- A bit pattern (Chisel's `BitPat`): an input matches when it equals
    `value` on every bit set in `mask`. -/
structure Pat where
  value : Nat
  mask : Nat
  deriving DecidableEq, Repr, Inhabited

namespace Pat

/-- Bit `i` cared about and its value. -/
def care (p : Pat) (i : Nat) : Bool := p.mask.testBit i
def bit (p : Pat) (i : Nat) : Bool := p.value.testBit i

/-- The constant `v` on `w` bits. -/
def lit (w v : Nat) : Pat := ⟨v % 2 ^ w, 2 ^ w - 1⟩

/-- Don't care. -/
def X : Pat := ⟨0, 0⟩

/-- `x` matches: equal to `value` on the cared bits. -/
def hits (p : Pat) (x : Nat) : Bool := (x ^^^ p.value) &&& p.mask == 0

/-- `a` above `b` (`b` on the low `wb` bits): concatenation, as `{a, b}`. -/
def cat (a : Pat) (b : Pat) (wb : Nat) : Pat :=
  ⟨a.value * 2 ^ wb + b.value % 2 ^ wb, a.mask * 2 ^ wb + b.mask % 2 ^ wb⟩

end Pat

/-- A decode table: `rows` map input patterns to output patterns (`X` bits
    don't care), and an input no row matches gets `default` (again with
    don't-care bits). Rows must not overlap (Chisel's requirement; `wf`). -/
structure Table where
  inW : Nat
  outW : Nat
  rows : List (Pat × Pat)
  default : Pat
  deriving Repr, Inhabited

namespace Table

/-- What the table asks of output bit `i` on input `x`: `some b`, or `none`
    when it does not care. -/
def want (t : Table) (x i : Nat) : Option Bool :=
  let o := match t.rows.find? (·.1.hits x) with
    | some (_, o) => o
    | none => t.default
  if o.care i then some (o.bit i) else none

/-- Inputs and outputs fit their widths and no two rows overlap. -/
def wf (t : Table) : Bool :=
  t.rows.all (fun (i, o) => i.value < 2 ^ t.inW && i.mask < 2 ^ t.inW && i.value &&& i.mask == i.value
                            && o.value < 2 ^ t.outW && o.mask < 2 ^ t.outW)
  && (t.rows.zipIdx.all fun ((a, _), k) => (t.rows.drop (k + 1)).all fun (b, _) =>
        (a.value ^^^ b.value) &&& a.mask &&& b.mask != 0)

/-- A table made the way Chisel's `DecodeLogic(addr, default, mapping)`
    makes one: each row's output is its fields concatenated, first field
    highest; `widths` are the field widths. Rows with the same input are
    merged (their outputs ORed), as Chisel's `TruthTable` merges them. -/
def ofFields (inW : Nat) (widths : List Nat) (default : List Pat)
    (rows : List (Nat × List Pat)) : Table :=
  let catAll (ps : List Pat) : Pat :=
    (ps.zip widths).foldl (fun acc (p, w) => acc.cat p w) Pat.X
  let ins : List Nat := rows.foldl (fun acc (k, _) => if acc.contains k then acc else acc ++ [k]) []
  let merged := ins.map fun k =>
    let outs := (rows.filter (·.1 == k)).map (catAll ·.2)
    (Pat.lit inW k, outs.foldl (fun a o => ⟨a.value ||| o.value, a.mask ||| o.mask⟩) Pat.X)
  { inW, outW := widths.foldl (· + ·) 0, rows := merged, default := catAll default }

end Table

/-! ### PLAs -/

/-- A PLA: for output bit `i` (bit 0 first), whether it is inverted and its
    product terms. -/
structure Pla where
  bits : List (Bool × List Pat)
  deriving Repr, Inhabited

namespace Pla

/-- Output bit `i` on input `x`. -/
def evalBit (p : Pla) (x i : Nat) : Bool :=
  match p.bits[i]? with
  | some (inv, ts) => inv != ts.any (·.hits x)
  | none => false

/-- The PLA gives every bit the table fixes, on every `inW`-bit input. -/
def agrees (p : Pla) (t : Table) : Bool :=
  (List.range (2 ^ t.inW)).all fun x => (List.range t.outW).all fun i =>
    match t.want x i with
    | some b => p.evalBit x i == b
    | none => true

theorem agrees_sound {p : Pla} {t : Table} (h : p.agrees t = true) {x i : Nat} {b : Bool}
    (hx : x < 2 ^ t.inW) (hi : i < t.outW) (hw : t.want x i = some b) : p.evalBit x i = b := by
  simp only [agrees, List.all_eq_true, List.mem_range] at h
  have := h x hx i hi
  rw [hw] at this
  simpa using this

/-- Every product term's mask fits in `w` input bits. -/
def masksFit (p : Pla) (w : Nat) : Bool := p.bits.all fun b => b.2.all fun c => c.mask < 2 ^ w

end Pla

/-! ### Chisel's Quine–McCluskey minimizer

Transcribed from `QMCMinimizer.scala` (chisel 6.7.0). Names follow the
Scala. An implicant's `isPrime` flag is kept as the list of implicants that
lost it (an implicant's key is its value and mask; equal implicants live in
one cell of the merge table, so the key is the object). -/

namespace QMC

def popcount : Nat → Nat
  | 0 => 0
  | n + 1 => (n + 1) % 2 + popcount ((n + 1) / 2)

/-- `a < b` in Chisel's implicant order: by value, then wider mask first. -/
def lt (a b : Pat) : Bool := a.value < b.value || (a.value == b.value && a.mask > b.mask)

/-- `n &~ b`. -/
def andNot (n b : Nat) : Nat := n ^^^ (n &&& b)

def intersects (a y : Pat) : Bool := (a.value ^^^ y.value) &&& a.mask &&& y.mask == 0

/-- `a.similar(y)`: same mask, `a` above `y` by one bit. -/
def similar (a y : Pat) : Bool :=
  let diff := a.value - y.value
  a.mask == y.mask && a.value > y.value && diff &&& (diff - 1) == 0

/-- `a.merge(y)` for similar `a`, `y`: the differing bit becomes `?`. -/
def merge (a y : Pat) : Pat :=
  let bit := a.value - y.value
  ⟨andNot a.value bit, andNot a.mask bit⟩

/-- `x.covers(y)`. -/
def covers (x y : Pat) : Bool :=
  (x.value ^^^ y.value) &&& x.mask == 0 && x.mask &&& y.mask == x.mask

def insertSet {α : Type} [BEq α] (s : List α) (a : α) : List α := if s.contains a then s else s ++ [a]

/-- Insertion into a list sorted by `lt`, without duplicates. -/
def insertSorted (a : Pat) : List Pat → List Pat
  | [] => [a]
  | b :: bs => if a == b then b :: bs else if lt a b then a :: b :: bs else b :: insertSorted a bs

def sortPats (ps : List Pat) : List Pat := ps.foldl (fun s a => insertSorted a s) []

/-- `getEssentialPrimeImplicants`: (essential, nonessential, uncovered).
    Structural in `fuel`: each step drops at least one prime, so
    `primes.length + 1` is enough (`essential`). (Not a `partial def`, so it
    also reduces in the kernel.) -/
def essentialFuel : Nat → List Pat → List Pat → List Pat × List Pat × List Pat
  | 0, primes, minterms => ([], primes, minterms)
  | fuel + 1, primes, minterms =>
    let primeCovers := primes.map fun p => minterms.filter (covers p)
    let indexed := (primeCovers.zip primes).zipIdx
    -- the first pair i < j where `pi` covers all of `pj`'s minterms and more
    let elim := indexed.findSome? fun ((icover, pi), i) =>
      (indexed.drop (i + 1)).findSome? fun ((jcover, pj), _) =>
        if icover.length > jcover.length && jcover.all (covers pi) then some pj else none
    match elim with
    | some pj => essentialFuel fuel (primes.filter (· != pj)) minterms
    | none =>
      let essentiallyCovered := minterms.filter fun t => (primes.filter (covers · t)).length == 1
      let ess := primes.filter fun p => essentiallyCovered.any (covers p)
      let noness := primes.filter fun p => !ess.contains p
      let uncovered := minterms.filter fun t => !ess.any (covers · t)
      if ess.isEmpty || uncovered.isEmpty then (ess, noness, uncovered)
      else
        let (a, b, c) := essentialFuel fuel noness uncovered
        (ess ++ a, b, c)

def essential (primes minterms : List Pat) : List Pat × List Pat × List Pat :=
  essentialFuel (primes.length + 1) primes minterms

/-- `listLess` on sorted lists. -/
def listLess : List Pat → List Pat → Bool
  | _, [] => false
  | [], _ :: _ => true
  | a :: as, b :: bs => lt a b || (a == b && listLess as bs)

def cost (c : List Pat) : Nat := (c.map fun p => popcount p.mask).foldl (· + ·) 0

def cheaper (a b : List Pat) : Bool :=
  cost a < cost b || (cost a == cost b && listLess (sortPats a) (sortPats b))

/-- `getCover` (Petrick's method): the cheapest choice of nonessential primes
    covering the uncovered minterms. Sets are sorted lists. -/
def getCover (implicants minterms : List Pat) : List Pat :=
  match minterms.map fun m => implicants.filter (covers · m) with
  | [] => []
  | c :: cs =>
    let all := cs.foldl (fun c0 c1 =>
      (c0.flatMap fun a => c1.map fun x => insertSorted x a).foldl insertSet [])
      (c.map fun x => [x])
    match all with
    | [] => []
    | a :: as => as.foldl (fun a b => if cheaper a b then a else b) a

/-- The merge table: `cells[l][j]` holds the implicants with `l` don't-care
    bits fewer than `n` cared (Scala's `mergeTable(l)`: mask popcount
    `n - l`) and `j` ones. -/
abbrev Cells := Array (Array (List Pat))

def cell (t : Cells) (l j : Nat) : List Pat := (t[l]?.bind (·[j]?)).getD []
def addCell (t : Cells) (l j : Nat) (ps : List Pat) : Cells :=
  t.modify l fun row => row.modify j fun s => ps.foldl insertSet s

/-- Output bit `i` of `minimize`: whether it is inverted, and its terms. -/
def minimizeBit (n : Nat) (rows : List (Pat × Pat)) (default : Pat) (i : Nat) : Bool × List Pat :=
  let mint := (rows.filter fun (_, t) => t.care i && t.bit i).map (·.1)
  let maxt := (rows.filter fun (_, t) => t.care i && !t.bit i).map (·.1)
  let dc := (rows.filter fun (_, t) => !t.care i).map (·.1)
  let (implicants, defaultToDc, inv) :=
    if default.care i then
      if default.bit i then (maxt ++ dc, false, true) else (mint ++ dc, false, false)
    else (mint, true, false)
  let cells0 : Cells := (Array.range (n + 1)).map fun l => (Array.range (n + 1)).map fun j =>
    (implicants.filter fun p => popcount p.mask == n - l && popcount p.value == j).foldl insertSet []
  -- state: the merge table and the implicants that are no longer prime
  let step (st : Cells × List Pat) (l : Nat) : Cells × List Pat := Id.run do
    let (cells, notPrime) := st
    let mut cells := cells
    let mut notPrime := notPrime
    for j in [0:n - l] do
      for a in cell cells l j do
        let ys := (cell cells l (j + 1)).filter (similar · a)
        unless ys.isEmpty do
          notPrime := (a :: ys).foldl insertSet notPrime
          cells := addCell cells (l + 1) j (ys.map (merge · a))
    if defaultToDc then
      for j in [0:n - l] do
        for a in (cell cells l j).filter (!notPrime.contains ·) do
          if a.mask.testBit l && !a.value.testBit l then
            let t : Pat := ⟨a.value ||| 2 ^ l, a.mask⟩
            if !maxt.any (intersects · t) then
              notPrime := insertSet notPrime a
              cells := addCell cells (l + 1) j [merge t a]
        for a in (cell cells l (j + 1)).filter (!notPrime.contains ·) do
          if a.mask.testBit l && a.value.testBit l then
            let t : Pat := ⟨andNot a.value (2 ^ l), a.mask⟩
            if !maxt.any (intersects · t) then
              notPrime := insertSet notPrime a
              cells := addCell cells (l + 1) j [merge a t]
    return (cells, notPrime)
  let (cells, notPrime) := (List.range (n + 1)).foldl step (cells0, [])
  let primes := sortPats ((cells.toList.flatMap fun row => row.toList.flatten).filter (!notPrime.contains ·))
  let (ess, noness, uncovered) := essential primes implicants
  -- Terms in Chisel's implicant order, the first highest in `{…} != 0` (as the
  -- SV prints them); the order changes nothing but what ABC makes of it.
  (inv, (sortPats (ess ++ getCover noness uncovered)).reverse)

end QMC

/-- Chisel's `QMCMinimizer.minimize`, as the PLA `decoder` prints from it. -/
def qmc (t : Table) : Pla :=
  { bits := (List.range t.outW).map (QMC.minimizeBit t.inW t.rows t.default) }

/-! ### The PLA as an expression -/

section Expr
variable {S : Sig}

/-- Product term `c` of `x`: `((x ^ ~value) | ~mask) == '1` (the form the
    old hand-copied covers used; `((x ^ value) & mask) == 0` came out one
    level deeper after ABC on RegisterReadDecode). -/
def termE {w : Nat} (x : RExpr S w) (c : Pat) : RExpr S 1 :=
  .cmp .eq (.binop .or (.binop .xor x (.const (~~~BitVec.ofNat w c.value)))
      (.const (~~~BitVec.ofNat w c.mask)))
    (.const (BitVec.allOnes w))

/-- The terms side by side, one bit each (`{…, t1, t0}`, the first lowest).
    (No zero-width constant at the end: Yosys rejects `0'h0`.) -/
def catE : (ts : List (RExpr S 1)) → RExpr S ts.length
  | [] => .const 0
  | [t] => t
  | t :: t' :: ts => .concat (catE (t' :: ts)) t

/-- One output bit: the OR of its terms (`{…} != 0`), inverted if asked. -/
def bitE {w : Nat} (x : RExpr S w) : Bool × List Pat → RExpr S 1
  | (inv, []) => .const (if inv then 1 else 0)
  | (inv, ts) =>
    let any := .cmp .ne (catE (ts.map (termE x))) (.const 0)
    if inv then .notOp any else any

/-- Bits `lo … lo + k - 1` of the PLA, bit `lo` lowest. -/
def bitsE {w : Nat} (p : Pla) (x : RExpr S w) (lo : Nat) : (k : Nat) → RExpr S k
  | 0 => .const 0
  | 1 => bitE x (p.bits.getD lo (false, []))
  | k + 2 => .concat (m := k + 1) (n := 1) (bitsE p x (lo + 1) (k + 1)) (bitE x (p.bits.getD lo (false, [])))

/-- The PLA's `n` output bits as an expression of its input `x`. -/
def Pla.toRExpr {w : Nat} (p : Pla) (n : Nat) (x : RExpr S w) : RExpr S n := bitsE p x 0 n

/-! #### Meaning -/

variable (σ : ∀ w, Src S w → BitVec w)

theorem match_iff {w : Nat} (a V M : BitVec w) :
    ((a ^^^ ~~~V) ||| ~~~M) = BitVec.allOnes w ↔ (a ^^^ V) &&& M = 0 := by
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := congrArg (·.getLsbD i) h
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_allOnes,
      BitVec.getLsbD_and, hi, decide_true, Bool.true_and] at this ⊢
    revert this
    cases a.getLsbD i <;> cases V.getLsbD i <;> cases M.getLsbD i <;> simp
  · intro h
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    have := congrArg (·.getLsbD i) h
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_not, BitVec.getLsbD_allOnes,
      BitVec.getLsbD_and, hi, decide_true, Bool.true_and] at this ⊢
    revert this
    cases a.getLsbD i <;> cases V.getLsbD i <;> cases M.getLsbD i <;> simp

theorem eval_termE {w : Nat} (x : RExpr S w) (c : Pat) :
    (termE x c).eval σ = if ((x.eval σ).toNat ^^^ c.value) &&& c.mask % 2 ^ w = 0 then 1#1 else 0#1 := by
  simp only [termE, Expr.eval]
  have hb : ∀ (a b : BitVec w), Expr.binVal .and a b = a &&& b := fun _ _ => rfl
  have hx : ∀ (a b : BitVec w), Expr.binVal .xor a b = a ^^^ b := fun _ _ => rfl
  have ho : ∀ (a b : BitVec w), Expr.binVal .or a b = a ||| b := fun _ _ => rfl
  have hc : ∀ (a b : BitVec w), Expr.cmpVal .eq a b = if a = b then 1#1 else 0#1 := by
    intro a b; simp only [Expr.cmpVal]
  rw [ho, hx, hc]
  congr 1
  apply propext
  rw [match_iff, ← BitVec.toNat_inj]
  simp only [BitVec.toNat_and, BitVec.toNat_xor, BitVec.toNat_ofNat]
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq; intro k
    have := congrArg (·.testBit k) h
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.zero_testBit] at this ⊢
    by_cases hk : k < w
    · simpa [hk] using this
    · simp [hk]
  · intro h
    apply Nat.eq_of_testBit_eq; intro k
    have := congrArg (·.testBit k) h
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_mod_two_pow, Nat.zero_testBit] at this ⊢
    by_cases hk : k < w
    · have hlt := (x.eval σ).isLt
      have hxk : (x.eval σ).toNat.testBit k = ((x.eval σ).toNat.testBit k && decide (k < w)) := by simp [hk]
      simpa [hk] using this
    · simp [hk]

theorem append_one_eq_zero {n : Nat} (a : BitVec n) (b : BitVec 1) :
    BitVec.append a b = 0 ↔ b = 0 ∧ a = 0 := by
  rw [← BitVec.toNat_inj, ← BitVec.toNat_inj (x := b), ← BitVec.toNat_inj (x := a)]
  have hb := b.isLt
  have e : (BitVec.append a b).toNat = a.toNat <<< 1 ||| b.toNat := BitVec.toNat_append a b
  rw [e, ← Nat.shiftLeft_add_eq_or_of_lt hb, Nat.shiftLeft_eq]
  have z : ∀ k, (0 : BitVec k).toNat = 0 := fun _ => rfl
  simp only [z]
  omega

theorem eval_catE_eq_zero (ts : List (RExpr S 1)) :
    (catE ts).eval σ = 0 ↔ ∀ t ∈ ts, t.eval σ = 0 := by
  induction ts with
  | nil => exact ⟨fun _ _ h => (nomatch h), fun _ => rfl⟩
  | cons t ts ih =>
    cases ts with
    | nil => simp [catE]
    | cons t' ts =>
      simp only [catE, Expr.eval, List.mem_cons, forall_eq_or_imp] at ih ⊢
      rw [append_one_eq_zero, ih]

theorem bitVec1_cases (b : BitVec 1) : b = 0#1 ∨ b = 1#1 := by
  have := b.isLt
  rcases b with ⟨⟨v, hv⟩⟩
  have : v = 0 ∨ v = 1 := by omega
  rcases this with rfl | rfl <;> simp

/-- `termE` is 1 exactly when the input hits the pattern. -/
theorem eval_termE_hits {w : Nat} (x : RExpr S w) (c : Pat) (hc : c.mask < 2 ^ w) :
    (termE x c).eval σ = if c.hits (x.eval σ).toNat then 1#1 else 0#1 := by
  rw [eval_termE, Nat.mod_eq_of_lt hc]
  simp only [Pat.hits, beq_iff_eq]

/-- The meaning of one output bit. -/
theorem eval_bitE {w : Nat} (x : RExpr S w) (inv : Bool) (ts : List Pat)
    (hts : ∀ c ∈ ts, c.mask < 2 ^ w) :
    (bitE x (inv, ts)).eval σ = if (inv != ts.any (·.hits (x.eval σ).toNat)) then 1#1 else 0#1 := by
  have hc : ∀ {k : Nat} (a b : BitVec k), Expr.cmpVal .ne a b = if a = b then 0#1 else 1#1 := by
    intro k a b; simp only [Expr.cmpVal]
  have hany : (catE (ts.map (termE x))).eval σ = 0 ↔ ts.any (·.hits (x.eval σ).toNat) = false := by
    rw [eval_catE_eq_zero]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      List.any_eq_false]
    constructor
    · intro h c hc' hh
      have := h c hc'
      rw [eval_termE_hits σ x c (hts c hc'), if_pos hh] at this
      exact absurd this (by decide)
    · intro h c hc'
      rw [eval_termE_hits σ x c (hts c hc'), if_neg (h c hc')]
      rfl
  cases ts with
  | nil => cases inv <;> rfl
  | cons c cs =>
    by_cases h0 : (catE ((c :: cs).map (termE x))).eval σ = 0
    · have h1 := hany.mp h0
      cases inv <;> simp only [bitE, Bool.false_eq_true, if_false, if_true, Expr.eval, hc, h0, h1] <;> decide
    · have h1 : (c :: cs).any (·.hits (x.eval σ).toNat) = true := by
        cases h : (c :: cs).any (·.hits (x.eval σ).toNat)
        · exact absurd (hany.mpr h) h0
        · rfl
      cases inv <;> simp only [bitE, Bool.false_eq_true, if_false, if_true, Expr.eval, hc, h0, h1] <;> decide

/-- Bit `i` of `bitsE p x lo k`: PLA bit `lo + i`, for `i < k`. -/
theorem getLsbD_bitsE {w : Nat} (p : Pla) (x : RExpr S w)
    (hp : ∀ b ∈ p.bits, ∀ c ∈ b.2, c.mask < 2 ^ w) :
    ∀ (k lo i : Nat), i < k → ((bitsE p x lo k).eval σ).getLsbD i = p.evalBit (x.eval σ).toNat (lo + i) := by
  have bit0 : ∀ lo, ((bitE x (p.bits.getD lo (false, []))).eval σ).getLsbD 0
      = p.evalBit (x.eval σ).toNat lo := by
    intro lo
    simp only [Pla.evalBit, List.getD_eq_getElem?_getD]
    cases h : p.bits[lo]? with
    | none => simp [bitE, Expr.eval]
    | some b =>
      obtain ⟨inv, ts⟩ := b
      have hts : ∀ c ∈ ts, c.mask < 2 ^ w := hp _ (List.mem_of_getElem? h)
      simp only [Option.getD_some]
      rw [eval_bitE σ x inv ts hts]
      split <;> simp_all
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro lo i hi
    match k, hi with
    | 1, hi =>
      have : i = 0 := by omega
      subst this
      simp only [bitsE, Nat.add_zero]
      exact bit0 lo
    | k + 2, hi =>
      have happ : ∀ {m n : Nat} (a : BitVec m) (b : BitVec n), BitVec.append a b = a ++ b :=
        fun _ _ => rfl
      simp only [bitsE, Expr.eval, happ, BitVec.getLsbD_append]
      by_cases h0 : i < 1
      · have : i = 0 := by omega
        subst this
        simp only [h0, Nat.add_zero]
        exact bit0 lo
      · simp only [h0]
        rw [ih (k + 1) (by omega) (lo + 1) (i - 1) (by omega), show lo + 1 + (i - 1) = lo + i by omega, if_neg (by simp)]

/-- The PLA expression, bit by bit: output bit `i < n` is PLA bit `i`. -/
theorem getLsbD_toRExpr {w : Nat} (p : Pla) (n : Nat) (x : RExpr S w)
    (hp : ∀ b ∈ p.bits, ∀ c ∈ b.2, c.mask < 2 ^ w) {i : Nat} (hi : i < n) :
    ((p.toRExpr n x).eval σ).getLsbD i = p.evalBit (x.eval σ).toNat i := by
  rw [Pla.toRExpr, getLsbD_bitsE σ p x hp n 0 i hi, Nat.zero_add]

/-- **Soundness.** If `p` agrees with table `t` on `w`-bit inputs (`t.inW = w`,
    checked by `decide` in `minimize`) and its masks fit, then on every
    input the expression `p.toRExpr n x` has, at each bit the table fixes,
    the table's value. -/
theorem toRExpr_sound {w : Nat} {p : Pla} {t : Table} (h : p.agrees t = true) (hw : t.inW = w)
    (hp : p.masksFit w = true) (n : Nat) (hn : n ≤ t.outW) (x : RExpr S w) {i : Nat} {b : Bool}
    (hi : i < n) (hb : t.want (x.eval σ).toNat i = some b) :
    ((p.toRExpr n x).eval σ).getLsbD i = b := by
  have hp' : ∀ b ∈ p.bits, ∀ c ∈ b.2, c.mask < 2 ^ w := by
    simpa [Pla.masksFit] using hp
  rw [getLsbD_toRExpr σ p n x hp' hi]
  exact Pla.agrees_sound h (hw ▸ (x.eval σ).isLt) (by omega) hb

end Expr

/-! ### `minimize name := table` -/

open Lean Elab Term Meta Command in
instance : ToExpr Pat where
  toExpr p := mkApp2 (mkConst ``Pat.mk) (toExpr p.value) (toExpr p.mask)
  toTypeExpr := mkConst ``Pat

open Lean in
instance : ToExpr Pla where
  toExpr p := mkApp (mkConst ``Pla.mk) (toExpr p.bits)
  toTypeExpr := mkConst ``Pla

open Lean Elab Term Meta in
/-- `qmc% t`: the PLA `qmc t`, computed now, as a literal. -/
elab "qmc% " t:term : term => do
  let e ← elabTermEnsuringType t (mkConst ``Table)
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let tbl ← unsafe evalExpr Table (mkConst ``Table) e
  return toExpr (qmc tbl)

/-- `minimize p := t` defines the PLA `p` minimized from table `t` (a literal,
    computed at elaboration) and proves by `decide` (`p_agrees`) that the
    table is well formed, that `p` agrees with it, and that its masks fit the
    input width: the hypotheses of `toRExpr_sound`. -/
macro "minimize " n:ident " := " t:term : command => do
  let d ← `(def $n : XBlue.Logic.Pla := qmc% $t)
  let th ← `(theorem $(Lean.mkIdent (n.getId.appendAfter "_agrees")) :
      XBlue.Logic.Table.wf $t = true ∧ XBlue.Logic.Pla.agrees $n $t = true ∧
        XBlue.Logic.Pla.masksFit $n (XBlue.Logic.Table.inW $t) = true := by
    decide)
  return ⟨Lean.mkNullNode #[d, th]⟩

end XBlue.Logic
