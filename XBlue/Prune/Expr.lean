import XBlue.Core.Rule
import Mathlib.Data.Finset.Image
namespace XBlue.Prune

abbrev Bits := Finset Nat

/-- Equality restricted to a set of bit positions. Out-of-range positions are
zero in both vectors, just as they are in the rule evaluator. -/
def Agree {w : Nat} (d : Bits) (x y : BitVec w) : Prop :=
  ∀ i ∈ d, x.getLsbD i = y.getLsbD i

theorem Agree.mono {w : Nat} {d e : Bits} {x y : BitVec w}
    (h : Agree e x y) (sub : d ⊆ e) : Agree d x y := fun i hi => h i (sub hi)

theorem Agree.full {w : Nat} {x y : BitVec w}
    (h : Agree (Finset.range w) x y) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact h i (Finset.mem_range.mpr hi)

theorem Agree.refl {w : Nat} (d : Bits) (x : BitVec w) : Agree d x x := fun _ _ => rfl

abbrev Key := Nat × Nat × Nat

/-- A dependency callback can also be used for netlist variables. -/
abbrev VarDeps (V : Nat → Type) := ∀ w, V w → Bits → Finset Key

abbrev WordDeps (V : Nat → Type) := ∀ (aw dw mw : Nat), V mw → Bits → Finset Key

inductive Observation (V : Nat → Type) where
  | bits {w : Nat} (value : V w) (demand : Bits)
  | word {aw dw mw : Nat} (memory : V mw) (index : BitVec aw) (demand : Bits)

def Observation.dependencies {V : Nat → Type} (v : VarDeps V) (words : WordDeps V) :
    Observation V → Finset Key
  | .bits (w := w) x d => v w x d
  | .word (aw := aw) (dw := dw) (mw := mw) memory _ d => words aw dw mw memory d

def Observation.holds {V : Nat → Type} (σ τ : ∀ w, V w → BitVec w) : Observation V → Prop
  | .bits (w := w) x d => Agree d (σ w x) (τ w x)
  | .word (dw := dw) (mw := mw) memory index d =>
      Agree d (XBlue.Memory.readVal (dw := dw) (σ mw memory) index)
        (XBlue.Memory.readVal (dw := dw) (τ mw memory) index)

private def shifted (d : Bits) (lo width : Nat) : Bits :=
  (d.filter (· < width)).image (lo + ·)

private theorem agree_extract {w : Nat} {d : Bits} {x y : BitVec w}
    (lo width : Nat) (h : Agree (shifted d lo width) x y) :
    Agree d (x.extractLsb' lo width) (y.extractLsb' lo width) := by
  intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  by_cases valid : i < width
  · rw [h (lo+i) (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi,valid⟩,rfl⟩)]
  · simp [valid]

/-- All packed positions possibly selected by a word read. -/
def readAtBits (dw mw : Nat) (d : Bits) (index : Nat) : Bits :=
  shifted d (index*dw) dw ∩ Finset.range mw

theorem agree_read {aw dw mw : Nat} (index : BitVec aw) (d : Bits) (x y : BitVec mw)
    (h : Agree (readAtBits dw mw d index.toNat) x y) :
    Agree d (XBlue.Memory.readVal (dw := dw) x index) (XBlue.Memory.readVal (dw := dw) y index) := by
  intro i hi
  simp only [XBlue.Memory.readVal,BitVec.getLsbD_extractLsb',XBlue.Memory.offsetVal_toNat]
  by_cases valid : i < dw
  · by_cases packed : index.toNat*dw+i < mw
    · rw [h (index.toNat*dw+i) (Finset.mem_inter.mpr ⟨
        Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,valid⟩,rfl⟩,
        Finset.mem_range.mpr packed⟩)]
    · simp [BitVec.getLsbD_of_ge,Nat.le_of_not_gt packed]
  · simp [valid]

/-- Bit dependencies. Arithmetic and variable shifts conservatively demand
whole operands. Slices (including constant dynamic slices), concatenations,
bitwise operators and mux data retain their bit precision. -/
def deps {V : Nat → Type} (v : VarDeps V) (words : WordDeps V) : {w : Nat} → Expr V w → Bits → Finset Key
  | _, .const _, _ => ∅
  | w, .var x, d => v w x (d ∩ Finset.range w)
  | w, .binop op a b, d =>
      match op with
      | .and | .or | .xor => deps v words a d ∪ deps v words b d
      | _ => deps v words a (Finset.range w) ∪ deps v words b (Finset.range w)
  | _, @Expr.cmp _ w _ a b, _ => deps v words a (Finset.range w) ∪ deps v words b (Finset.range w)
  | _, @Expr.mulWide _ w a b, _ => deps v words a (Finset.range w) ∪ deps v words b (Finset.range w)
  | _, .notOp a, d => deps v words a d
  | _, .slice a hi lo, d => deps v words a (shifted d lo (XBlue.sliceWidth hi lo))
  | _, @Expr.concat _ m n a b, d =>
      deps v words a ((d.filter (fun i => n ≤ i ∧ i < m+n)).image (· - n)) ∪
      deps v words b (d.filter (· < n))
  | _, .mux c t e, d => deps v words c (Finset.range 1) ∪ deps v words t d ∪ deps v words e d
  | _, @Expr.repeat_ _ w _ a, _ => deps v words a (Finset.range w)
  | _, @Expr.sext _ w a _ _, _ => deps v words a (Finset.range w)
  | _, @Expr.zext _ w a _ _, _ => deps v words a (Finset.range w)
  | _, @Expr.dynSlice _ w s a idx width, d =>
      match idx with
      | .const k => deps v words a (shifted d k.toNat width)
      | _ => deps v words a (Finset.range w) ∪ deps v words idx (Finset.range s)
  | _, @Expr.dynUpdate _ w s lw a idx value, _ =>
      deps v words a (Finset.range w) ∪ deps v words idx (Finset.range s) ∪ deps v words value (Finset.range lw)
  | _, @Expr.aread _ aw dw mw memory idx, d =>
      words aw dw mw memory d ∪
        deps v words idx (Finset.range aw)

theorem deps_correct {V : Nat → Type} (v : VarDeps V) (words : WordDeps V)
    (σ τ : ∀ w, V w → BitVec w) {w : Nat} (e : Expr V w) (d : Bits)
    (h : ∀ o : Observation V, o.dependencies v words ⊆ deps v words e d → o.holds σ τ) :
    Agree d (e.eval σ) (e.eval τ) := by
  induction e generalizing d with
  | const x => exact Agree.refl _ _
  | @var w x =>
    intro i hi
    by_cases valid : i < w
    · exact h (.bits x (d ∩ Finset.range w)) (by rfl) i (by simp [hi,valid])
    · simp [Expr.eval, BitVec.getLsbD_of_ge, Nat.le_of_not_gt valid]
  | @binop w op a b iha ihb =>
    have left (q : Bits) (sub : deps v words a q ⊆ deps v words (.binop op a b) d) :=
      iha q (fun o hb => h o (hb.trans sub))
    have right (q : Bits) (sub : deps v words b q ⊆ deps v words (.binop op a b) d) :=
      ihb q (fun o hb => h o (hb.trans sub))
    cases op <;> simp only [deps] at left right h
    all_goals try
      have ha := (left _ Finset.subset_union_left).full
      have hb := (right _ Finset.subset_union_right).full
      simp only [Expr.eval, ha, hb]; exact Agree.refl _ _
    all_goals
      have ha := left d Finset.subset_union_left
      have hb := right d Finset.subset_union_right
      intro i hi
      simp [Expr.eval, Expr.binVal,
        BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_xor, ha i hi, hb i hi]
  | cmp op a b iha ihb | mulWide a b iha ihb =>
    have ha := (iha _ (fun o hb => h o (hb.trans Finset.subset_union_left))).full
    have hb := (ihb _ (fun o hb => h o (hb.trans Finset.subset_union_right))).full
    simp only [Expr.eval,ha,hb]; exact Agree.refl _ _
  | notOp a ih =>
    have ha := ih d h
    intro i hi
    simp [Expr.eval, BitVec.getLsbD_not, ha i hi]
  | slice a hi lo ih => exact agree_extract _ _ (ih _ h)
  | @concat m n a b iha ihb =>
    have ha := iha _ (fun o hb => h o (hb.trans Finset.subset_union_left))
    have hb := ihb _ (fun o hb => h o (hb.trans Finset.subset_union_right))
    intro i hi
    by_cases valid : i < m+n
    · by_cases low : i < n
      · simpa [Expr.eval, BitVec.getLsbD_append, low] using hb i (Finset.mem_filter.mpr ⟨hi,low⟩)
      · have high := ha (i-n) (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi,by omega⟩,rfl⟩)
        simpa [Expr.eval, BitVec.getLsbD_append, low] using high
    · simp [Expr.eval, BitVec.getLsbD_of_ge, Nat.le_of_not_gt valid]
  | mux c t e ihc iht ihe =>
    have hc := (ihc _ (fun o hb => h o
      (hb.trans (Finset.subset_union_left.trans Finset.subset_union_left)))).full
    have ht := iht _ (fun o hb => h o
      (hb.trans (Finset.subset_union_right.trans Finset.subset_union_left)))
    have he := ihe _ (fun o hb => h o (hb.trans Finset.subset_union_right))
    simp only [Expr.eval,hc]; split <;> assumption
  | repeat_ n a ih | sext a n _ ih | zext a n _ ih =>
    have ha := (ih _ h).full
    simp only [Expr.eval,ha]; exact Agree.refl _ _
  | dynSlice a idx width iha ihi =>
    cases idx with
    | const k => exact agree_extract _ _ (iha _ h)
    | _ =>
      have ha := (iha _ (fun o hb => h o (hb.trans Finset.subset_union_left))).full
      have hi := (ihi _ (fun o hb => h o (hb.trans Finset.subset_union_right))).full
      change Agree d ((a.eval σ).extractLsb' _ width) ((a.eval τ).extractLsb' _ width)
      rw [ha,hi]
      exact Agree.refl _ _
  | dynUpdate a idx value iha ihi ihv =>
    have ha := (iha _ (fun o hb => h o
      (hb.trans (Finset.subset_union_left.trans Finset.subset_union_left)))).full
    have hi := (ihi _ (fun o hb => h o
      (hb.trans (Finset.subset_union_right.trans Finset.subset_union_left)))).full
    have hv := (ihv _ (fun o hb => h o (hb.trans Finset.subset_union_right))).full
    simp only [Expr.eval,ha,hi,hv]; exact Agree.refl _ _
  | @aread aw dw mw memory idx ih =>
    have hi := (ih _ (fun o hb => h o (hb.trans Finset.subset_union_right))).full
    have hm := h (.word (dw := dw) memory (idx.eval τ) d) Finset.subset_union_left
    simp only [Expr.eval,hi]
    exact hm

end XBlue.Prune
