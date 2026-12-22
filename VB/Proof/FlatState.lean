import VB.Proof.FlatSeq

/-!
# P7d: states of an inlined module

The flat state of an inlined module is the parent's state followed by the
blocks of the children's states. `parentSt`/`blkSt` read them off; `catSt`
puts them together.
-/

namespace VB

theorem Array.ext_getD' {α : Type} (a b : Array α) (d : α) (hs : a.size = b.size)
    (h : ∀ y, a.getD y d = b.getD y d) : a = b := by
  apply Array.ext hs
  intro i h1 h2
  have := h i
  rwa [Array.getD_of_lt' _ _ _ h1, Array.getD_of_lt' _ _ _ h2] at this

/-- The first `n` entries of a function, as an array. -/
def tab {α : Type} (n : Nat) (f : Nat → α) : Array α := (Array.range n).map f

theorem tab_size {α : Type} (n : Nat) (f : Nat → α) : (tab n f).size = n := by simp [tab]

theorem tab_getD {α : Type} (n : Nat) (f : Nat → α) (d : α) (x : Nat) (hx : x < n) :
    (tab n f).getD x d = f x := by
  unfold tab
  rw [Array.getD_of_lt' _ _ _ (by simpa using hx)]
  simp

theorem tab_getD_ge {α : Type} (n : Nat) (f : Nat → α) (d : α) (x : Nat) (hx : n ≤ x) :
    (tab n f).getD x d = d := by
  rw [Array.getD_of_ge _ _ _ (by rw [tab_size]; exact Nat.not_lt.mpr hx)]

theorem tab_self {α : Type} [Inhabited α] (a : Array α) :
    tab a.size (fun x => a.getD x default) = a := by
  apply Array.ext_getD' _ _ default (by rw [tab_size])
  intro y
  by_cases hy : y < a.size
  · rw [tab_getD _ _ _ _ hy]
  · rw [tab_getD_ge _ _ _ _ (by omega), Array.getD_of_ge _ _ _ (by omega)]

/-- The parent's part of a flat state. -/
def parentSt (m : Module) (s_f : FState) : FState :=
  ⟨tab m.vars.size (fun x => s_f.regs.getD x default),
   tab m.mems.size (fun a => s_f.mems.getD a #[])⟩

/-- Instance `k`'s block of a flat state. -/
def blkSt (m : Module) (cfs : Array Module) (s_f : FState) (k : Nat) : FState :=
  ⟨tab (cfs[k]!).vars.size (fun x => s_f.regs.getD (flatOffV m cfs k + x) default),
   tab (cfs[k]!).mems.size (fun a => s_f.mems.getD (flatOffM m cfs k + a) #[])⟩

theorem fcorr_split (m : Module) (cfs : Array Module) (s_f : FState) :
    FCorr m cfs s_f (parentSt m s_f) (blkSt m cfs s_f) where
  regs x hx := by unfold parentSt; simp only; rw [tab_getD _ _ _ _ hx]
  mems a ha := by unfold parentSt; simp only; rw [tab_getD _ _ _ _ ha]
  kregs k _ x hx := by unfold blkSt; simp only; rw [tab_getD _ _ _ _ hx]
  kmems k _ a ha := by unfold blkSt; simp only; rw [tab_getD _ _ _ _ ha]

/-! ### `okState` -/

def VOK (d : VarDecl) (v : Val) : Bool :=
  v.w == d.width && (d.isState || v.bv == 0#v.w) &&
      (match d.init with | some n => d.isState → v.bv.toNat == n % 2 ^ d.width | none => true)

def MOK (d : MemDecl) (a : Array Val) : Bool :=
  a.size == d.depth && a.all (·.w == d.width)

theorem okState_iff (m : Module) (s : FState) : m.okState s = true ↔
    s.regs.size = m.vars.size ∧
    (∀ i, i < m.vars.size → VOK (m.vars.getD i default) (s.regs.getD i default) = true) ∧
    s.mems.size = m.mems.size ∧
    ∀ k, k < m.mems.size → MOK (m.mems.getD k default) (s.mems.getD k #[]) = true := by
  simp only [Module.okState, VOK, MOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, and_assoc]
  exact Iff.rfl

theorem VOK_name (d : VarDecl) (nm : String) (v : Val) : VOK { d with name := nm } v = VOK d v := rfl
theorem MOK_name (d : MemDecl) (nm : String) (a : Array Val) : MOK { d with name := nm } a = MOK d a := rfl

/-! ### Putting states together -/

/-- Parent state and children's states as one flat state. -/
def catSt (m : Module) (s : FState) (ks : Nat → FState) : FState :=
  ⟨s.regs ++ (cat (fun k => (ks k).regs.toList) m.insts.size).toArray,
   s.mems ++ (cat (fun k => (ks k).mems.toList) m.insts.size).toArray⟩

section
variable {m : Module} {cfs : Array Module} {g : Module} {c : Array CombItem}
  (hg : IsInline g m cfs c)

include hg in
theorem okState_split {s_f : FState} (h : g.okState s_f = true) :
    m.okState (parentSt m s_f) = true ∧
      ∀ k, k < m.insts.size → (cfs[k]!).okState (blkSt m cfs s_f k) = true := by
  obtain ⟨hr, hv, hm, hmm⟩ := (okState_iff _ _).mp h
  have hgv : g.vars.size = m.vars.size + off (flatVarsBlk m cfs) m.insts.size := by
    rw [hg.vars, inlineMod_vars_size]
  have hgm : g.mems.size = m.mems.size + off (flatMemsBlk m cfs) m.insts.size := by
    rw [hg.mems, inlineMod_mems_size]
  refine ⟨?_, fun k hk => ?_⟩
  · rw [okState_iff]
    refine ⟨tab_size _ _, fun i hi => ?_, tab_size _ _, fun i hi => ?_⟩
    · show VOK _ ((tab m.vars.size _).getD i default) = true
      rw [tab_getD _ _ _ _ hi]
      have := hv i (by omega)
      rwa [hg.vars, inlineMod_vars_parent m cfs i hi] at this
    · show MOK _ ((tab m.mems.size _).getD i #[]) = true
      rw [tab_getD _ _ _ _ hi]
      have := hmm i (by omega)
      rwa [hg.mems, inlineMod_mems_parent m cfs i hi] at this
  · rw [okState_iff]
    refine ⟨tab_size _ _, fun i hi => ?_, tab_size _ _, fun i hi => ?_⟩
    · show VOK _ ((tab _ _).getD i default) = true
      rw [tab_getD _ _ _ _ hi]
      have h1 := flatOffV_add_le m cfs k hk
      have := hv (flatOffV m cfs k + i) (by rw [hg.vars]; omega)
      obtain ⟨nm, hnm⟩ := inlineMod_vars_blk m cfs k i hk hi
      rw [hg.vars, hnm, VOK_name] at this
      exact this
    · show MOK _ ((tab _ _).getD i #[]) = true
      rw [tab_getD _ _ _ _ hi]
      have h1 := flatOffM_add_le m cfs k hk
      have := hmm (flatOffM m cfs k + i) (by rw [hg.mems]; omega)
      obtain ⟨nm, hnm⟩ := inlineMod_mems_blk m cfs k i hk hi
      rw [hg.mems, hnm, MOK_name] at this
      exact this

omit hg in
theorem locate_var (m : Module) (cfs : Array Module) (i : Nat) (hi : i < (inlineMod m cfs).vars.size)
    (hni : ¬ i < m.vars.size) :
    ∃ k, k < m.insts.size ∧ ∃ x, x < (cfs[k]!).vars.size ∧ i = flatOffV m cfs k + x := by
  have hyl : i - m.vars.size < off (flatVarsBlk m cfs) m.insts.size := by
    have := inlineMod_vars_size m cfs
    omega
  obtain ⟨k, hk, h1, h2⟩ := cat_locate (flatVarsBlk m cfs) m.insts.size (i - m.vars.size) hyl
  have hoff := flatOffV_eq m cfs k
  have hl := flatVarsBlk_length m cfs k
  exact ⟨k, hk, i - flatOffV m cfs k, by omega, by omega⟩

omit hg in
theorem locate_mem (m : Module) (cfs : Array Module) (i : Nat) (hi : i < (inlineMod m cfs).mems.size)
    (hni : ¬ i < m.mems.size) :
    ∃ k, k < m.insts.size ∧ ∃ x, x < (cfs[k]!).mems.size ∧ i = flatOffM m cfs k + x := by
  have hyl : i - m.mems.size < off (flatMemsBlk m cfs) m.insts.size := by
    have := inlineMod_mems_size m cfs
    omega
  obtain ⟨k, hk, h1, h2⟩ := cat_locate (flatMemsBlk m cfs) m.insts.size (i - m.mems.size) hyl
  have hoff := flatOffM_eq m cfs k
  have hl := flatMemsBlk_length m cfs k
  exact ⟨k, hk, i - flatOffM m cfs k, by omega, by omega⟩

end

section
variable {m : Module} {cfs : Array Module} {g : Module} {c : Array CombItem}
  (hg : IsInline g m cfs c) (s : FState) (ks : Nat → FState)
  (hs : m.okState s = true) (hks : ∀ k, k < m.insts.size → (cfs[k]!).okState (ks k) = true)

omit hg in
include hs hks in
theorem catSt_regs_blk (k x : Nat) (hk : k < m.insts.size) (hx : x < (cfs[k]!).vars.size) :
    (catSt m s ks).regs.getD (flatOffV m cfs k + x) default = (ks k).regs.getD x default := by
  have hs1 := ((okState_iff _ _).mp hs).1
  have hlen : ∀ j, j < m.insts.size →
      ((fun k => (ks k).regs.toList) j).length = (flatVarsBlk m cfs j).length := by
    intro j hj
    simp only [Array.length_toList]
    rw [flatVarsBlk_length, ((okState_iff _ _).mp (hks j hj)).1]
  have e : off (fun k => (ks k).regs.toList) k = off (flatVarsBlk m cfs) k :=
    off_congr _ _ k (fun j hj => hlen j (by omega))
  have hx' : x < ((fun k => (ks k).regs.toList) k).length := by simpa [hlen k hk, flatVarsBlk_length] using hx
  have := append_cat_getD s.regs (fun k => (ks k).regs.toList) m.insts.size k x default hk hx'
  rw [hs1, e, ← flatOffV_eq] at this
  show (s.regs ++ _).getD _ default = _
  rw [this]
  simp only [Array.getElem_toList]
  rw [Array.getD_of_lt' _ _ _ (by simpa using hx')]

omit hg in
include hs hks in
theorem catSt_mems_blk (k x : Nat) (hk : k < m.insts.size) (hx : x < (cfs[k]!).mems.size) :
    (catSt m s ks).mems.getD (flatOffM m cfs k + x) #[] = (ks k).mems.getD x #[] := by
  have hs1 := ((okState_iff _ _).mp hs).2.2.1
  have hlen : ∀ j, j < m.insts.size →
      ((fun k => (ks k).mems.toList) j).length = (flatMemsBlk m cfs j).length := by
    intro j hj
    simp only [Array.length_toList]
    rw [flatMemsBlk_length, ((okState_iff _ _).mp (hks j hj)).2.2.1]
  have e : off (fun k => (ks k).mems.toList) k = off (flatMemsBlk m cfs) k :=
    off_congr _ _ k (fun j hj => hlen j (by omega))
  have hx' : x < ((fun k => (ks k).mems.toList) k).length := by simpa [hlen k hk, flatMemsBlk_length] using hx
  have := append_cat_getD s.mems (fun k => (ks k).mems.toList) m.insts.size k x #[] hk hx'
  rw [hs1, e, ← flatOffM_eq] at this
  show (s.mems ++ _).getD _ #[] = _
  rw [this]
  simp only [Array.getElem_toList]
  rw [Array.getD_of_lt' _ _ _ (by simpa using hx')]

omit hg in
include hs hks in
theorem catSt_size (hg' : IsInline g m cfs c) :
    (catSt m s ks).regs.size = g.vars.size ∧ (catSt m s ks).mems.size = g.mems.size := by
  have hlenv : ∀ j, j < m.insts.size →
      ((fun k => (ks k).regs.toList) j).length = (flatVarsBlk m cfs j).length := by
    intro j hj
    simp only [Array.length_toList]
    rw [flatVarsBlk_length, ((okState_iff _ _).mp (hks j hj)).1]
  have hlenm : ∀ j, j < m.insts.size →
      ((fun k => (ks k).mems.toList) j).length = (flatMemsBlk m cfs j).length := by
    intro j hj
    simp only [Array.length_toList]
    rw [flatMemsBlk_length, ((okState_iff _ _).mp (hks j hj)).2.2.1]
  constructor
  · show (s.regs ++ _).size = _
    simp only [Array.size_append, List.size_toArray, cat_length]
    rw [off_congr _ _ _ hlenv, ((okState_iff _ _).mp hs).1, hg'.vars, inlineMod_vars_size]
  · show (s.mems ++ _).size = _
    simp only [Array.size_append, List.size_toArray, cat_length]
    rw [off_congr _ _ _ hlenm, ((okState_iff _ _).mp hs).2.2.1, hg'.mems, inlineMod_mems_size]

include hg hs hks in
theorem okState_cat : g.okState (catSt m s ks) = true := by
  obtain ⟨hsr, hsv, hsm, hsmm⟩ := (okState_iff _ _).mp hs
  obtain ⟨h1, h2⟩ := catSt_size s ks hs hks hg
  rw [okState_iff]
  refine ⟨h1, fun i hi => ?_, h2, fun i hi => ?_⟩
  · by_cases hip : i < m.vars.size
    · have : (catSt m s ks).regs.getD i default = s.regs.getD i default := append_getD_left _ _ _ _ (by omega)
      rw [this, hg.vars, inlineMod_vars_parent m cfs i hip]
      exact hsv i hip
    · obtain ⟨k, hk, x, hx, rfl⟩ := locate_var m cfs i (by rw [← hg.vars]; exact hi) hip
      rw [catSt_regs_blk s ks hs hks k x hk hx]
      obtain ⟨nm, hnm⟩ := inlineMod_vars_blk m cfs k x hk hx
      rw [hg.vars, hnm, VOK_name]
      have := ((okState_iff _ _).mp (hks k hk)).2.1 x hx
      exact this
  · by_cases hip : i < m.mems.size
    · have : (catSt m s ks).mems.getD i #[] = s.mems.getD i #[] := append_getD_left _ _ _ _ (by omega)
      rw [this, hg.mems, inlineMod_mems_parent m cfs i hip]
      exact hsmm i hip
    · obtain ⟨k, hk, x, hx, rfl⟩ := locate_mem m cfs i (by rw [← hg.mems]; exact hi) hip
      rw [catSt_mems_blk s ks hs hks k x hk hx]
      obtain ⟨nm, hnm⟩ := inlineMod_mems_blk m cfs k x hk hx
      rw [hg.mems, hnm, MOK_name]
      exact ((okState_iff _ _).mp (hks k hk)).2.2.2 x hx

omit hg in
include hs in
theorem parentSt_cat : parentSt m (catSt m s ks) = s := by
  obtain ⟨hsr, hsv, hsm, hsmm⟩ := (okState_iff _ _).mp hs
  have e1 : tab m.vars.size (fun x => (catSt m s ks).regs.getD x default) = s.regs := by
    apply Array.ext_getD' _ _ default (by rw [tab_size, hsr])
    intro y
    by_cases hy : y < m.vars.size
    · rw [tab_getD _ _ _ _ hy]
      exact append_getD_left _ _ _ _ (by omega)
    · rw [tab_getD_ge _ _ _ _ (by omega), Array.getD_of_ge _ _ _ (by omega)]
  have e2 : tab m.mems.size (fun a => (catSt m s ks).mems.getD a #[]) = s.mems := by
    apply Array.ext_getD' _ _ #[] (by rw [tab_size, hsm])
    intro y
    by_cases hy : y < m.mems.size
    · rw [tab_getD _ _ _ _ hy]
      exact append_getD_left _ _ _ _ (by omega)
    · rw [tab_getD_ge _ _ _ _ (by omega), Array.getD_of_ge _ _ _ (by omega)]
  unfold parentSt
  rw [e1, e2]

omit hg in
include hs hks in
theorem blkSt_cat (k : Nat) (hk : k < m.insts.size) : blkSt m cfs (catSt m s ks) k = ks k := by
  obtain ⟨hr, hv, hm, hmm⟩ := (okState_iff _ _).mp (hks k hk)
  have e1 : tab (cfs[k]!).vars.size (fun x => (catSt m s ks).regs.getD (flatOffV m cfs k + x) default) =
      (ks k).regs := by
    apply Array.ext_getD' _ _ default (by rw [tab_size, hr])
    intro y
    by_cases hy : y < (cfs[k]!).vars.size
    · rw [tab_getD _ _ _ _ hy]
      exact catSt_regs_blk s ks hs hks k y hk hy
    · rw [tab_getD_ge _ _ _ _ (by omega), Array.getD_of_ge _ _ _ (by omega)]
  have e2 : tab (cfs[k]!).mems.size (fun a => (catSt m s ks).mems.getD (flatOffM m cfs k + a) #[]) =
      (ks k).mems := by
    apply Array.ext_getD' _ _ #[] (by rw [tab_size, hm])
    intro y
    by_cases hy : y < (cfs[k]!).mems.size
    · rw [tab_getD _ _ _ _ hy]
      exact catSt_mems_blk s ks hs hks k y hk hy
    · rw [tab_getD_ge _ _ _ _ (by omega), Array.getD_of_ge _ _ _ (by omega)]
  unfold blkSt
  rw [e1, e2]

end

end VB
