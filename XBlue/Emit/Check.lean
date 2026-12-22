-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.

import XBlue.Emit.Correct
import VB.Proof.ExprEq

/-!
# E1, translation validation: a checker for `HoistRel`

`hoistCheck m m'` decides, by structural comparison, that `m'` is `m` with
shared subexpressions hoisted into wires, and `hoistCheck_sound` turns a
`true` into `HoistRel m m'`.
-/

namespace XBlue
namespace Emit

open VB

def eqL : LVal → LVal → Bool
  | .var x lo v, .var x' lo' v' => x == x' && lo == lo' && v == v'
  | .dyn x v o, .dyn x' v' o' => x == x' && v == v' && eqA o o'
  | .mem m a lo v, .mem m' a' lo' v' => m == m' && eqA a a' && lo == lo' && v == v'
  | _, _ => false

theorem eqL_sound {a b : LVal} (h : eqL a b = true) : a = b := by
  cases a <;> cases b <;> simp only [eqL, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  · obtain ⟨⟨h1, h2⟩, h3⟩ := h; subst h1 h2 h3; rfl
  · obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨e1, e2⟩ := eqA_sound _ _ h3
    subst h1 h2 e1; cases eq_of_heq e2; rfl
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨e1, e2⟩ := eqA_sound _ _ h2
    subst h1 h3 h4 e1; cases eq_of_heq e2; rfl

def eqS : Stmt → Stmt → Bool
  | .skip, .skip => true
  | .seq a b, .seq a' b' => eqS a a' && eqS b b'
  | .ite c t e, .ite c' t' e' => eqA c c' && eqS t t' && eqS e e'
  | .assign nb lv e, .assign nb' lv' e' => nb == nb' && eqL lv lv' && eqA e e'
  | _, _ => false

theorem eqS_sound : ∀ (a b : Stmt), eqS a b = true → a = b := by
  intro a
  induction a with
  | skip => intro b h; cases b <;> simp [eqS] at h ⊢
  | seq a b iha ihb =>
    intro c h; cases c <;> simp only [eqS, Bool.false_eq_true, Bool.and_eq_true] at h
    rw [iha _ h.1, ihb _ h.2]
  | ite c t e iht ihe =>
    intro b h; cases b <;> simp only [eqS, Bool.false_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨_, e2⟩ := eqA_sound _ _ h1
    rw [eq_of_heq e2, iht _ h2, ihe _ h3]
  | assign nb lv e =>
    intro b h; cases b <;> simp only [eqS, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨e1, e2⟩ := eqA_sound _ _ h3
    subst h1 e1; rw [eqL_sound h2, eq_of_heq e2]

def eqSeq (a b : List SeqBlock) : Bool :=
  a.length == b.length && (a.zip b).all fun (x, y) => x.clock == y.clock && eqS x.body y.body

theorem eqSeq_sound {a b : List SeqBlock} (h : eqSeq a b = true) : a = b := by
  unfold eqSeq at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hl, ha⟩ := h
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons x a ih =>
    cases b with
    | nil => simp at hl
    | cons y b =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, beq_iff_eq] at ha
      obtain ⟨⟨hc, hb⟩, hr⟩ := ha
      have := ih (b := b) (by simpa using hl) hr
      have hb' := eqS_sound _ _ hb
      rw [this]
      cases x; cases y; simp only at hc hb'; subst hc hb'; rfl

/-- Put the wires' expressions back. -/
def expand (W : List Wire) : {w : Nat} → VB.Expr w → VB.Expr w
  | _, .const v => .const v
  | w, .var x _ =>
    match W.find? (·.x == x) with
    | some wr => if h : wr.w = w then h ▸ wr.c else .var x w
    | none => .var x w
  | _, .mem m w a => .mem m w (expand W a)
  | _, .un op a => .un op (expand W a)
  | _, .bin op a b => .bin op (expand W a) (expand W b)
  | _, .cmp op a b => .cmp op (expand W a) (expand W b)
  | _, .red op a => .red op (expand W a)
  | _, .shift op a b => .shift op (expand W a) (expand W b)
  | _, .mux c t e => .mux (expand W c) (expand W t) (expand W e)
  | _, .concat a b => .concat (expand W a) (expand W b)
  | _, .repl n a => .repl n (expand W a)
  | _, .zext n a => .zext n (expand W a)
  | _, .sext n a => .sext n (expand W a)
  | _, .extract lo n a => .extract lo n (expand W a)
  | _, .dynExtract n a b => .dynExtract n (expand W a) (expand W b)

theorem Rep_expand (W : List Wire) : ∀ {w : Nat} (e : VB.Expr w), Rep W (expand W e) e := by
  intro w e
  induction e with
  | const v => exact .refl _
  | var x w =>
    cases hf : W.find? (·.x == x) with
    | none => simp only [expand, hf]; exact .refl _
    | some wr =>
      have hm := List.mem_of_find?_eq_some hf
      have hx : wr.x = x := by simpa using List.find?_some hf
      subst hx
      by_cases h : wr.w = w
      · simp only [expand, hf, dif_pos h]
        exact .wire _ wr hm h (eqRec_heq h wr.c).symm
      · simp only [expand, hf, dif_neg h]; exact .refl _
  | mem m w a ih => exact .mem m _ _ ih
  | un op a ih => exact .un op _ _ ih
  | bin op a b iha ihb => exact .bin op _ _ _ _ iha ihb
  | cmp op a b iha ihb => exact .cmp op _ _ _ _ iha ihb
  | red op a ih => exact .red op _ _ ih
  | shift op a b iha ihb => exact .shift op _ _ _ _ iha ihb
  | mux c t e ihc iht ihe => exact .mux _ _ _ _ _ _ ihc iht ihe
  | concat a b iha ihb => exact .concat _ _ _ _ iha ihb
  | repl n a ih => exact .repl n _ _ ih
  | zext n a ih => exact .zext n _ _ ih
  | sext n a ih => exact .sext n _ _ ih
  | extract lo n a ih => exact .extract lo n _ _ ih
  | dynExtract n a b iha ihb => exact .dynExtract n _ _ _ _ iha ihb

def expandL (W : List Wire) : LVal → LVal
  | .var x lo v => .var x lo v
  | .dyn x v o => .dyn x v (expand W o)
  | .mem m a lo v => .mem m (expand W a) lo v

theorem LRep_expand (W : List Wire) (lv : LVal) : LRep W (expandL W lv) lv := by
  cases lv with
  | var x lo v => exact .var x lo v
  | dyn x v o => exact .dyn x v _ _ (Rep_expand W o)
  | mem m a lo v => exact .mem m _ _ lo v (Rep_expand W a)

/-- The wire definitions at the head of `out`. -/
def collect (n : Nat) : List Nat → List Wire → List CombItem → List NW × List CombItem
  | fi, W, .assign (.var x lo v) (w := w) c' :: out' =>
    if lo == 0 && v == w && x == n + fi.length && (expand W c').reads.all (· < n) then
      let wr : Wire := ⟨x, w, expand W c'⟩
      let r := collect n (fi ++ [w]) (W ++ [wr]) out'
      (⟨wr, c'⟩ :: r.1, r.2)
    else ([], .assign (.var x lo v) c' :: out')
  | _, _, out => ([], out)

theorem collect_spec (n : Nat) : ∀ (out : List CombItem) (fi : List Nat) (W : List Wire)
    (nws : List NW) (rest : List CombItem), collect n fi W out = (nws, rest) →
    NWOk n fi W nws ∧
    out = nws.map (fun nw => CombItem.assign (.var nw.wr.x 0 nw.wr.w) nw.c') ++ rest
  | [], fi, W, nws, rest, h => by
    simp only [collect, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨trivial, rfl⟩
  | .assign (.var x lo v) (w := w) c' :: out', fi, W, nws, rest, h => by
    simp only [collect] at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
      subst h1 h2
      obtain ⟨e1, e2⟩ := Prod.mk.inj h
      subst e1 e2
      obtain ⟨hok, hout⟩ := collect_spec n out' (fi ++ [_]) (W ++ [⟨x, _, expand W c'⟩]) _ _ rfl
      refine ⟨⟨h3, Rep_expand W c', h4, hok⟩, ?_⟩
      simp only [List.map_cons, List.cons_append]
      exact congrArg _ hout
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; exact ⟨trivial, rfl⟩
  | .assign (.dyn ..) _ :: out', fi, W, nws, rest, h => by
    simp only [collect, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨trivial, rfl⟩
  | .assign (.mem ..) _ :: out', fi, W, nws, rest, h => by
    simp only [collect, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨trivial, rfl⟩
  | .proc _ _ :: out', fi, W, nws, rest, h => by
    simp only [collect, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨trivial, rfl⟩
  | .instOut _ _ _ :: out', fi, W, nws, rest, h => by
    simp only [collect, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨trivial, rfl⟩

/-- Walk the items together; `some fo` (the widths of the wires made) when `out` is `src` hoisted. -/
def checkItems (n : Nat) : List Wire → List Nat → List CombItem → List CombItem → Option (List Nat)
  | _, fi, [], out => if out.isEmpty then some fi else none
  | W, fi, .assign lv (w := w) e :: rest, out =>
    match hr : collect n fi W out with
    | (nws, .assign lv' (w := w') e' :: out') =>
      if eqA e (expand (W ++ nws.map NW.wr) e') && eqL lv (expandL (W ++ nws.map NW.wr) lv') then
        checkItems n ((W ++ nws.map NW.wr).filter fun wr =>
            lv.target.toList.all fun t => !(wr.c.reads.contains t))
          (fi ++ nws.map (·.wr.w)) rest out'
      else none
    | _ => none
  | _, _, .proc _ _ :: _, _ => none
  | _, _, .instOut _ _ _ :: _, _ => none

theorem checkItems_sound (n : Nat) : ∀ (src : List CombItem) (W : List Wire) (fi : List Nat)
    (out : List CombItem) (fo : List Nat), checkItems n W fi src out = some fo →
    CombRel n W fi src out fo
  | [], W, fi, out, fo, h => by
    simp only [checkItems] at h
    split at h
    · rename_i he
      have : out = [] := by simpa using he
      subst this
      simp only [Option.some.injEq] at h; subst h; exact .nil W fi
    · simp at h
  | .assign lv (w := w) e :: rest, W, fi, out, fo, h => by
    simp only [checkItems] at h
    split at h
    · rename_i nws lv' w' e' out' hr
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        obtain ⟨hnw, hout⟩ := collect_spec n out fi W nws _ hr
        obtain ⟨hw, he⟩ := eqA_sound _ _ hc.1
        subst hw
        have hl := eqL_sound hc.2
        have hrest := checkItems_sound n rest _ _ out' fo h
        rw [hout]
        refine .assign W fi lv lv' e e' rest out' fo nws _ hnw ?_ ?_ ?_ hrest
        · have := Rep_expand (W ++ nws.map NW.wr) e'
          rw [eq_of_heq he]; exact this
        · have := LRep_expand (W ++ nws.map NW.wr) lv'
          rw [hl]; exact this
        · intro wr hwr
          simp only [List.mem_filter, List.all_eq_true] at hwr
          exact ⟨hwr.1, fun t ht => by simpa using hwr.2 t ht⟩
      · simp at h
    · simp at h
  | .proc _ _ :: _, _, _, _, _, h => by simp [checkItems] at h
  | .instOut _ _ _ :: _, _, _, _, _, h => by simp [checkItems] at h

deriving instance DecidableEq for VarDecl
deriving instance DecidableEq for MemDecl

def hrefsb (m : Module) : Bool :=
  m.comb.all (fun it => it.vars.all (· < m.vars.size)) &&
  m.seq.all (fun b => (b.body.reads ++ b.body.writes).all (· < m.vars.size)) &&
  m.inputs.all (· < m.vars.size) && m.outputs.all (· < m.vars.size)

theorem hrefsb_sound {m : Module} (h : hrefsb m = true) : HRefs m := by
  simp only [hrefsb, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem, List.all_eq_true,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨fun it hit x hx => h1 it hit x hx, fun b hb x hx => h2 b hb x hx,
    fun x hx => h3 x hx, fun x hx => h4 x hx⟩

/-- **The checker.** `m'` is `m` with shared subexpressions hoisted into wires. -/
def hoistCheck (m m' : Module) : Bool :=
  hrefsb m &&
  match checkItems m.vars.size [] [] m.comb.toList m'.comb.toList with
  | none => false
  | some fo =>
    decide (m'.vars.size = m.vars.size + fo.length) &&
    (List.range m.vars.size).all (fun y => decide (m'.vars.getD y default = m.vars.getD y default)) &&
    (List.range fo.length).all (fun j =>
      let d := m'.vars.getD (m.vars.size + j) default
      d.width == fo.getD j 0 && !d.isState && d.init.isNone) &&
    decide (m'.mems = m.mems) && decide (m'.inputs = m.inputs) && decide (m'.outputs = m.outputs) &&
    eqSeq m'.seq.toList m.seq.toList

theorem hoistCheck_sound {m m' : Module} (h : hoistCheck m m' = true) : HoistRel m m' := by
  unfold hoistCheck at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hr, h⟩ := h
  split at h
  · simp at h
  · rename_i fo hfo
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
    refine ⟨hrefsb_sound hr, fo, checkItems_sound _ _ [] [] _ _ hfo, h1, h2, ?_, h4, h5, h6,
      Array.toList_inj.1 (eqSeq_sound h7)⟩
    intro j hj
    have := h3 j hj
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at this
    obtain ⟨⟨a, b⟩, c⟩ := this
    refine ⟨by rw [a]; simp [List.getD_eq_getElem?_getD, hj], b, ?_⟩
    cases hh : (m'.vars.getD (m.vars.size + j) default).init <;> simp_all

end Emit
end XBlue
