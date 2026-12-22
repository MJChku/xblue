import VB.Proof.FlatWF

/-!
# Shape of the inlined module (P7)

Sizes, declarations and items of `inlineMod m cfs`, in terms of the blocks of
the children.
-/

namespace VB

theorem append_cat_getD {α : Type} (A : Array α) (f : Nat → List α) (K k x : Nat) (d : α)
    (hk : k < K) (hx : x < (f k).length) :
    (A ++ (cat f K).toArray).getD (A.size + off f k + x) d = (f k)[x] := by
  rw [Array.getD_eq_getD_getElem?]
  have h1 : A.size ≤ A.size + off f k + x := by omega
  rw [Array.getElem?_append_right h1]
  have : A.size + off f k + x - A.size = off f k + x := by omega
  rw [this, List.getElem?_toArray, cat_getElem? f K k hk x hx, List.getElem?_eq_getElem hx]
  rfl

theorem append_getD_left {α : Type} (A B : Array α) (x : Nat) (d : α) (hx : x < A.size) :
    (A ++ B).getD x d = A.getD x d := by
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_append_left hx]

theorem flatVarsBlk_length (m : Module) (cfs : Array Module) (k : Nat) :
    (flatVarsBlk m cfs k).length = (cfs[k]!).vars.size := by simp [flatVarsBlk]

theorem flatMemsBlk_length (m : Module) (cfs : Array Module) (k : Nat) :
    (flatMemsBlk m cfs k).length = (cfs[k]!).mems.size := by simp [flatMemsBlk]

theorem flatOffV_eq (m : Module) (cfs : Array Module) (k : Nat) :
    flatOffV m cfs k = m.vars.size + off (flatVarsBlk m cfs) k := by
  simp [flatOffV, off, flatVarsBlk_length]

theorem flatOffM_eq (m : Module) (cfs : Array Module) (k : Nat) :
    flatOffM m cfs k = m.mems.size + off (flatMemsBlk m cfs) k := by
  simp [flatOffM, off, flatMemsBlk_length]

section
variable (m : Module) (cfs : Array Module)

theorem inlineMod_vars_size :
    (inlineMod m cfs).vars.size = m.vars.size + off (flatVarsBlk m cfs) m.insts.size := by
  show (m.vars ++ (cat (flatVarsBlk m cfs) m.insts.size).toArray).size = _
  simp only [Array.size_append, List.size_toArray, cat_length]

theorem inlineMod_mems_size :
    (inlineMod m cfs).mems.size = m.mems.size + off (flatMemsBlk m cfs) m.insts.size := by
  show (m.mems ++ (cat (flatMemsBlk m cfs) m.insts.size).toArray).size = _
  simp only [Array.size_append, List.size_toArray, cat_length]

theorem inlineMod_vars_parent (x : Nat) (hx : x < m.vars.size) :
    (inlineMod m cfs).vars.getD x default = m.vars.getD x default :=
  append_getD_left _ _ x _ hx

theorem inlineMod_mems_parent (x : Nat) (hx : x < m.mems.size) :
    (inlineMod m cfs).mems.getD x default = m.mems.getD x default :=
  append_getD_left _ _ x _ hx

theorem inlineMod_vars_blk (k x : Nat) (hk : k < m.insts.size) (hx : x < (cfs[k]!).vars.size) :
    ∃ nm, (inlineMod m cfs).vars.getD (flatOffV m cfs k + x) default =
      { (cfs[k]!).vars.getD x default with name := nm } := by
  have hl : x < (flatVarsBlk m cfs k).length := by rw [flatVarsBlk_length]; exact hx
  have := append_cat_getD m.vars (flatVarsBlk m cfs) m.insts.size k x default hk hl
  rw [← flatOffV_eq] at this
  refine ⟨(m.insts[k]!).name ++ "__" ++ ((cfs[k]!).vars.getD x default).name, ?_⟩
  show (m.vars ++ (cat (flatVarsBlk m cfs) m.insts.size).toArray).getD _ default = _
  rw [this]
  simp only [flatVarsBlk, List.getElem_map, Array.getElem_toList]
  rw [Array.getD_of_lt' _ _ _ hx]

theorem inlineMod_mems_blk (k x : Nat) (hk : k < m.insts.size) (hx : x < (cfs[k]!).mems.size) :
    ∃ nm, (inlineMod m cfs).mems.getD (flatOffM m cfs k + x) default =
      { (cfs[k]!).mems.getD x default with name := nm } := by
  have hl : x < (flatMemsBlk m cfs k).length := by rw [flatMemsBlk_length]; exact hx
  have := append_cat_getD m.mems (flatMemsBlk m cfs) m.insts.size k x default hk hl
  rw [← flatOffM_eq] at this
  refine ⟨(m.insts[k]!).name ++ "__" ++ ((cfs[k]!).mems.getD x default).name, ?_⟩
  show (m.mems ++ (cat (flatMemsBlk m cfs) m.insts.size).toArray).getD _ default = _
  rw [this]
  simp only [flatMemsBlk, List.getElem_map, Array.getElem_toList]
  rw [Array.getD_of_lt' _ _ _ hx]

theorem flatOffV_add_le (k : Nat) (hk : k < m.insts.size) :
    flatOffV m cfs k + (cfs[k]!).vars.size ≤ (inlineMod m cfs).vars.size := by
  rw [flatOffV_eq, inlineMod_vars_size]
  have := off_add_le (flatVarsBlk m cfs) hk
  rw [flatVarsBlk_length] at this
  omega

theorem flatOffM_add_le (k : Nat) (hk : k < m.insts.size) :
    flatOffM m cfs k + (cfs[k]!).mems.size ≤ (inlineMod m cfs).mems.size := by
  rw [flatOffM_eq, inlineMod_mems_size]
  have := off_add_le (flatMemsBlk m cfs) hk
  rw [flatMemsBlk_length] at this
  omega

theorem flatOffV_ge (k : Nat) : m.vars.size ≤ flatOffV m cfs k := by
  rw [flatOffV_eq]; omega

theorem flatOffM_ge (k : Nat) : m.mems.size ≤ flatOffM m cfs k := by
  rw [flatOffM_eq]; omega

theorem flatOffV_disjoint {k k' : Nat} (h : k < k') :
    flatOffV m cfs k + (cfs[k]!).vars.size ≤ flatOffV m cfs k' := by
  rw [flatOffV_eq, flatOffV_eq]
  have := off_block_disjoint (flatVarsBlk m cfs) h
  rw [flatVarsBlk_length] at this
  omega

theorem flatOffM_disjoint {k k' : Nat} (h : k < k') :
    flatOffM m cfs k + (cfs[k]!).mems.size ≤ flatOffM m cfs k' := by
  rw [flatOffM_eq, flatOffM_eq]
  have := off_block_disjoint (flatMemsBlk m cfs) h
  rw [flatMemsBlk_length] at this
  omega

theorem inlineMod_comb_toList :
    (inlineMod m cfs).comb.toList = (flatOwn m cfs).toList ++ cat (flatCombBlk m cfs) m.insts.size := by
  simp [inlineMod, cat]

theorem inlineMod_seq_toList :
    (inlineMod m cfs).seq.toList = m.seq.toList ++ cat (flatSeqBlk m cfs) m.insts.size := by
  simp [inlineMod, cat]

end

end VB
