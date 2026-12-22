import VB.Proof.FlatShape
import VB.Proof.SchedPerm
import VB.Proof.SchedTopo

/-!
# The inlined module is well-formed (P7)

If the parent and its (flat) children satisfy the well-formedness conditions,
so does the inlined module: items and blocks refer to existing variables and
memories, items write distinct variables, and the inputs are distinct and not
written.
-/

namespace VB

theorem Topo.congr_insts {m m' : Module} (h : m.insts = m'.insts) {kd : Nat → Nat → Array Nat}
    {c : Array CombItem} : Topo m kd c → Topo m' kd c := by
  intro H i j hi hj hij hdep
  apply H i j hi hj hij
  obtain ⟨x, hx, hx'⟩ := hdep
  refine ⟨x, ?_, hx'⟩
  have : ∀ it : CombItem, it.readsWith m kd = it.readsWith m' kd := by
    intro it; cases it <;> simp [CombItem.readsWith, h]
  rw [this]; exact hx

section
variable (m : Module) (cfs : Array Module)

theorem mem_inlineMod_comb (it : CombItem) :
    it ∈ (inlineMod m cfs).comb ↔
      (∃ it0 ∈ m.comb, flatOwnItem m cfs it0 = it) ∨
      ∃ k, k < m.insts.size ∧ it ∈ flatCombBlk m cfs k := by
  rw [← Array.mem_toList_iff, inlineMod_comb_toList, List.mem_append]
  unfold flatOwn
  rw [Array.toList_map, List.mem_map]
  unfold cat
  simp only [List.mem_flatMap, List.mem_range, Array.mem_toList_iff]

theorem mem_inlineMod_seq (b : SeqBlock) :
    b ∈ (inlineMod m cfs).seq ↔
      b ∈ m.seq ∨ ∃ k, k < m.insts.size ∧ b ∈ flatSeqBlk m cfs k := by
  rw [← Array.mem_toList_iff, inlineMod_seq_toList, List.mem_append]
  unfold cat
  simp only [List.mem_flatMap, List.mem_range, Array.mem_toList_iff]

theorem mem_flatCombBlk (k : Nat) (it : CombItem) :
    it ∈ flatCombBlk m cfs k ↔
      it ∈ flatDrivers (m.insts[k]!) (cfs[k]!) (flatOffV m cfs k) ∨
      ∃ it0 ∈ (cfs[k]!).comb, it0.rename (· + flatOffV m cfs k) (· + flatOffM m cfs k) = it := by
  unfold flatCombBlk
  rw [List.mem_append, List.mem_map]
  simp only [Array.mem_toList_iff]

theorem mem_flatSeqBlk (k : Nat) (b : SeqBlock) :
    b ∈ flatSeqBlk m cfs k ↔
      ∃ b0 ∈ (cfs[k]!).seq, b = ⟨(m.insts[k]!).name ++ "__" ++ b0.clock,
        b0.body.rename (· + flatOffV m cfs k) (· + flatOffM m cfs k)⟩ := by
  unfold flatSeqBlk
  rw [List.mem_map]
  simp only [Array.mem_toList_iff]
  constructor
  · rintro ⟨b0, h, rfl⟩; exact ⟨b0, h, rfl⟩
  · rintro ⟨b0, h, rfl⟩; exact ⟨b0, h, rfl⟩

theorem mem_flatDrivers (inst : Inst) (cf : Module) (vo : Nat) (it : CombItem) :
    it ∈ flatDrivers inst cf vo ↔ ∃ j, j < cf.inputs.size ∧
      it = .assign (.var (cf.inputs[j]! + vo) 0 ((cf.vars.getD cf.inputs[j]! default).width))
        (zextTo (inst.ins.getD j default).e ((cf.vars.getD cf.inputs[j]! default).width)) := by
  unfold flatDrivers
  rw [List.mem_map]
  simp only [List.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, hj, rfl⟩

theorem getD_ins_cases (inst : Inst) (j : Nat) :
    (inst.ins.getD j default = default) ∨ inst.ins.getD j default ∈ inst.ins := by
  by_cases h : j < inst.ins.size
  · right; rw [Array.getD_of_lt' _ _ _ h]; exact Array.getElem_mem h
  · left; rw [Array.getD_of_ge _ _ _ h]

theorem CombItem.writes_sub_vars (it : CombItem) : ∀ x ∈ it.writes, x ∈ it.vars := by
  cases it <;> simp [CombItem.writes, CombItem.vars] <;> intros <;> simp_all

theorem flatOwnItem_writes (it : CombItem) : (flatOwnItem m cfs it).writes = it.writes := by
  cases it <;> simp [flatOwnItem, CombItem.writes]

theorem flatOwnItem_WF (it : CombItem) (h : it.WF) : (flatOwnItem m cfs it).WF := by
  cases it <;> simp_all [flatOwnItem, CombItem.WF]

theorem flatOwnItem_instOut (k j : Nat) (lv : LVal) :
    flatOwnItem m cfs (.instOut k j lv) =
      .assign lv (zextTo (.var (flatOut m cfs k j).1 (flatOut m cfs k j).2) lv.width) := rfl

theorem flatOut_fst (hK : cfs.size = m.insts.size) (k j : Nat) (hk : k < m.insts.size)
    (hj : j < (cfs[k]!).outputs.size) :
    (flatOut m cfs k j).1 = (cfs[k]!).outputs[j]! + flatOffV m cfs k := by
  have hk' : k < cfs.size := by omega
  unfold flatOut
  have : (cfs[k]?).bind (·.outputs[j]?) = some ((cfs[k]!).outputs[j]!) := by
    have e1 : cfs[k]! = cfs[k] := getElem!_pos cfs k hk'
    rw [e1] at hj ⊢
    rw [Array.getElem?_eq_getElem hk']
    simp only [Option.bind_some]
    rw [Array.getElem?_eq_getElem hj, getElem!_pos _ j hj]
  rw [this]

theorem vars_le_inlineMod (x : Nat) (h : x < m.vars.size) : x < (inlineMod m cfs).vars.size := by
  rw [inlineMod_vars_size]; omega

theorem mems_le_inlineMod (x : Nat) (h : x < m.mems.size) : x < (inlineMod m cfs).mems.size := by
  rw [inlineMod_mems_size]; omega

theorem blk_var_lt (hK : cfs.size = m.insts.size) (k x : Nat) (hk : k < m.insts.size)
    (hx : x < (cfs[k]!).vars.size) : x + flatOffV m cfs k < (inlineMod m cfs).vars.size := by
  have := flatOffV_add_le m cfs k hk
  omega

theorem blk_mem_lt (hK : cfs.size = m.insts.size) (k x : Nat) (hk : k < m.insts.size)
    (hx : x < (cfs[k]!).mems.size) : x + flatOffM m cfs k < (inlineMod m cfs).mems.size := by
  have := flatOffM_add_le m cfs k hk
  omega

/-- Items of the inlined module mention only existing variables and memories. -/
theorem inlineMod_comb_refs (hK : cfs.size = m.insts.size) (hm : m.RefsOK)
    (hinst : ∀ k j lv, CombItem.instOut k j lv ∈ m.comb →
      k < m.insts.size ∧ j < (cfs[k]!).outputs.size)
    (hcf : ∀ k, k < m.insts.size → (cfs[k]!).RefsOK) :
    ∀ it ∈ (inlineMod m cfs).comb,
      (∀ x ∈ it.vars, x < (inlineMod m cfs).vars.size) ∧
      ∀ a ∈ it.memRefs, a < (inlineMod m cfs).mems.size := by
  intro it hit
  rcases (mem_inlineMod_comb m cfs it).mp hit with ⟨it0, h0, rfl⟩ | ⟨k, hk, hit⟩
  · obtain ⟨hv, hmm⟩ := hm.1 it0 h0
    cases it0 with
    | assign lv e =>
        exact ⟨fun x hx => vars_le_inlineMod m cfs x (hv x hx),
          fun a ha => mems_le_inlineMod m cfs a (hmm a ha)⟩
    | proc ws body =>
        exact ⟨fun x hx => vars_le_inlineMod m cfs x (hv x hx),
          fun a ha => mems_le_inlineMod m cfs a (hmm a ha)⟩
    | instOut k j lv =>
        obtain ⟨hk, hj⟩ := hinst k j lv h0
        rw [flatOwnItem_instOut, flatOut_fst m cfs hK k j hk hj]
        have hout : (cfs[k]!).outputs[j]! < (cfs[k]!).vars.size :=
          (hcf k hk).2.2.2.1 _ (by rw [getElem!_pos _ j hj]; exact Array.getElem_mem hj)
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [CombItem.vars, zextTo_reads, Expr.reads, List.mem_append, List.mem_singleton] at hx
          rcases hx with (hx | hx) | hx
          · exact vars_le_inlineMod m cfs x (hv x (by simp [CombItem.vars, hx]))
          · exact vars_le_inlineMod m cfs x (hv x (by simp [CombItem.vars, hx]))
          · subst hx; exact blk_var_lt m cfs hK k _ hk hout
        · intro a ha
          simp only [CombItem.memRefs, zextTo_mems, Expr.mems, List.mem_append, List.not_mem_nil, or_false] at ha
          exact mems_le_inlineMod m cfs a (hmm a (by simp [CombItem.memRefs, ha]))
  · rcases (mem_flatCombBlk m cfs k it).mp hit with hd | ⟨it0, h0, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := (mem_flatDrivers _ _ _ _).mp hd
      have hin : (cfs[k]!).inputs[j]! < (cfs[k]!).vars.size :=
        (hcf k hk).2.2.1 _ (by rw [getElem!_pos _ j hj]; exact Array.getElem_mem hj)
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [CombItem.vars, zextTo_reads, LVal.reads, LVal.target, Option.toList, List.nil_append,
          List.mem_append, List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with hx | hx
        · subst hx; exact blk_var_lt m cfs hK k _ hk hin
        · rcases getD_ins_cases (m.insts[k]!) j with h | h
          · rw [h] at hx; simp [Expr.reads, default, Inhabited.default] at hx
          · have hk' : (m.insts[k]!) ∈ m.insts := by
              rw [getElem!_pos m.insts k hk]; exact Array.getElem_mem hk
            exact vars_le_inlineMod m cfs x ((hm.2.2.2.2 _ hk' _ h).1 x hx)
      · intro a ha
        simp only [CombItem.memRefs, zextTo_mems, LVal.mems, List.nil_append] at ha
        rcases getD_ins_cases (m.insts[k]!) j with h | h
        · rw [h] at ha; simp [Expr.mems, default, Inhabited.default] at ha
        · have hk' : (m.insts[k]!) ∈ m.insts := by
            rw [getElem!_pos m.insts k hk]; exact Array.getElem_mem hk
          exact mems_le_inlineMod m cfs a ((hm.2.2.2.2 _ hk' _ h).2 a ha)
    · obtain ⟨hv, hmm⟩ := (hcf k hk).1 it0 h0
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [CombItem.vars_rename] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact blk_var_lt m cfs hK k y hk (hv y hy)
      · intro a ha
        rw [CombItem.memRefs_rename] at ha
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
        exact blk_mem_lt m cfs hK k y hk (hmm y hy)

theorem inlineMod_seq_refs (hK : cfs.size = m.insts.size) (hm : m.RefsOK)
    (hcf : ∀ k, k < m.insts.size → (cfs[k]!).RefsOK) :
    ∀ b ∈ (inlineMod m cfs).seq,
      (∀ x ∈ b.body.reads ++ b.body.writes, x < (inlineMod m cfs).vars.size) ∧
      (∀ a ∈ b.body.mems, a < (inlineMod m cfs).mems.size) ∧
      ∀ a ∈ b.body.memWrites, a < (inlineMod m cfs).mems.size := by
  intro b hb
  rcases (mem_inlineMod_seq m cfs b).mp hb with h | ⟨k, hk, h⟩
  · obtain ⟨h1, h2, h3⟩ := hm.2.1 b h
    exact ⟨fun x hx => vars_le_inlineMod m cfs x (h1 x hx),
      fun a ha => mems_le_inlineMod m cfs a (h2 a ha),
      fun a ha => mems_le_inlineMod m cfs a (h3 a ha)⟩
  · obtain ⟨b0, h0, rfl⟩ := (mem_flatSeqBlk m cfs k b).mp h
    obtain ⟨h1, h2, h3⟩ := (hcf k hk).2.1 b0 h0
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [Stmt.reads_rename, Stmt.writes_rename, ← List.map_append] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact blk_var_lt m cfs hK k y hk (h1 y hy)
    · intro a ha
      simp only [Stmt.mems_rename] at ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
      exact blk_mem_lt m cfs hK k y hk (h2 y hy)
    · intro a ha
      simp only [Stmt.memWrites_rename] at ha
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
      exact blk_mem_lt m cfs hK k y hk (h3 y hy)

theorem inlineMod_comb_WF (hmW : ∀ it ∈ m.comb, it.WF)
    (hcW : ∀ k, k < m.insts.size → ∀ it ∈ (cfs[k]!).comb, it.WF) :
    ∀ it ∈ (inlineMod m cfs).comb, it.WF := by
  intro it hit
  rcases (mem_inlineMod_comb m cfs it).mp hit with ⟨it0, h0, rfl⟩ | ⟨k, hk, hit⟩
  · exact flatOwnItem_WF m cfs it0 (hmW it0 h0)
  · rcases (mem_flatCombBlk m cfs k it).mp hit with hd | ⟨it0, h0, rfl⟩
    · obtain ⟨j, hj, rfl⟩ := (mem_flatDrivers _ _ _ _).mp hd
      trivial
    · exact CombItem.WF_rename _ _ _ (hcW k hk it0 h0)

theorem flatDrivers_writes (inst : Inst) (cf : Module) (vo : Nat) (it : CombItem)
    (h : it ∈ flatDrivers inst cf vo) : ∃ j, j < cf.inputs.size ∧ it.writes = [cf.inputs[j]! + vo] := by
  obtain ⟨j, hj, rfl⟩ := (mem_flatDrivers _ _ _ _).mp h
  exact ⟨j, hj, rfl⟩

theorem flatDrivers_SWl (inst : Inst) (cf : Module) (vo : Nat) (hnd : cf.inputs.toList.Nodup) :
    SWl (flatDrivers inst cf vo) := by
  unfold SWl
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij x hx hx'
  simp only [flatDrivers, List.length_map, List.length_range, List.getElem_map,
    List.getElem_range, CombItem.writes, LVal.target, Option.toList, List.mem_singleton] at hi hj hx hx'
  have hne := (List.pairwise_iff_getElem.mp hnd) i j (by simpa using hi) (by simpa using hj) hij
  apply hne
  have e1 : cf.inputs[i]! = cf.inputs[i] := getElem!_pos cf.inputs i hi
  have e2 : cf.inputs[j]! = cf.inputs[j] := getElem!_pos cf.inputs j hj
  rw [e1] at hx
  rw [e2] at hx'
  have := Nat.add_right_cancel (hx.symm.trans hx')
  simpa using this

theorem SWl_flatOwn (hmS : SingleWriter m.comb) : SWl (flatOwn m cfs).toList := by
  have h := (SW_iff _).mp hmS
  unfold flatOwn
  rw [Array.toList_map]
  unfold SWl at *
  rw [List.map_map]
  have : (CombItem.writes ∘ flatOwnItem m cfs) = CombItem.writes := by
    funext it; exact flatOwnItem_writes m cfs it
  rw [this]; exact h

theorem flatCombBlk_writes_rng (hK : cfs.size = m.insts.size) (hcf : ∀ k, k < m.insts.size → (cfs[k]!).RefsOK)
    (k : Nat) (hk : k < m.insts.size) :
    ∀ it ∈ flatCombBlk m cfs k, ∀ x ∈ it.writes,
      flatOffV m cfs k ≤ x ∧ x < flatOffV m cfs k + (cfs[k]!).vars.size := by
  intro it hit x hx
  rcases (mem_flatCombBlk m cfs k it).mp hit with hd | ⟨it0, h0, rfl⟩
  · obtain ⟨j, hj, hw⟩ := flatDrivers_writes _ _ _ _ hd
    rw [hw] at hx
    have hin : (cfs[k]!).inputs[j]! < (cfs[k]!).vars.size :=
      (hcf k hk).2.2.1 _ (by rw [getElem!_pos _ j hj]; exact Array.getElem_mem hj)
    simp only [List.mem_singleton] at hx
    subst hx
    exact ⟨Nat.le_add_left _ _, by rw [Nat.add_comm]; exact Nat.add_lt_add_left hin _⟩
  · rw [CombItem.writes_rename] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have := ((hcf k hk).1 it0 h0).1 y (CombItem.writes_sub_vars it0 y hy)
    exact ⟨Nat.le_add_left _ _, by rw [Nat.add_comm]; exact Nat.add_lt_add_left this _⟩

theorem inlineMod_SW (hK : cfs.size = m.insts.size) (hm : m.RefsOK) (hmS : SingleWriter m.comb)
    (hcf : ∀ k, k < m.insts.size →
      (cfs[k]!).RefsOK ∧ (cfs[k]!).InputsOK ∧ SingleWriter (cfs[k]!).comb) :
    SingleWriter (inlineMod m cfs).comb := by
  rw [SW_iff, inlineMod_comb_toList, SWl_append]
  have hcat : SWl (cat (flatCombBlk m cfs) m.insts.size) := by
    apply SWl_cat (flatCombBlk m cfs) (flatOffV m cfs) (fun k => flatOffV m cfs k + (cfs[k]!).vars.size)
    · intro k hk
      unfold flatCombBlk
      rw [SWl_append]
      refine ⟨flatDrivers_SWl _ _ _ (hcf k hk).2.1.1,
        SWl_map_rename _ _ _ (fun a b h => Nat.add_right_cancel h) ((SW_iff _).mp (hcf k hk).2.2),
        ?_⟩
      intro d hd y hy z hz hz'
      obtain ⟨j, hj, hw⟩ := flatDrivers_writes _ _ _ _ hd
      rw [hw] at hz
      obtain ⟨it0, h0, rfl⟩ := List.mem_map.mp hy
      rw [CombItem.writes_rename] at hz'
      obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hz'
      simp only [List.mem_singleton] at hz
      have hww : w = (cfs[k]!).inputs[j]! := Nat.add_right_cancel hz
      refine (hcf k hk).2.1.2 it0 (Array.mem_toList_iff.mp h0) w hw' ?_
      rw [hww, getElem!_pos _ j hj]; exact Array.getElem_mem hj
    · exact fun k hk => flatCombBlk_writes_rng m cfs hK (fun k hk => (hcf k hk).1) k hk
    · intro k k' h1 h2
      exact flatOffV_disjoint m cfs h1
  refine ⟨SWl_flatOwn m cfs hmS, hcat, ?_⟩
  intro x hx y hy z hz hz'
  have hx' : x ∈ (flatOwn m cfs).toList := hx
  unfold flatOwn at hx'
  rw [Array.toList_map] at hx'
  obtain ⟨it0, h0, rfl⟩ := List.mem_map.mp hx'
  rw [flatOwnItem_writes] at hz
  have hzlt : z < m.vars.size := (hm.1 it0 (Array.mem_toList_iff.mp h0)).1 z (CombItem.writes_sub_vars it0 z hz)
  unfold cat at hy
  obtain ⟨k, hk, hyk⟩ := List.mem_flatMap.mp hy
  obtain ⟨h1, h2⟩ := flatCombBlk_writes_rng m cfs hK (fun k hk => (hcf k hk).1) k (List.mem_range.mp hk) y hyk z hz'
  have h3 := flatOffV_ge m cfs k
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hzlt (Nat.le_trans h3 h1))

theorem inlineMod_inputsOK (hm : m.RefsOK) (hmI : m.InputsOK) :
    (inlineMod m cfs).InputsOK := by
  refine ⟨hmI.1, ?_⟩
  intro it hit x hx hxi
  rcases (mem_inlineMod_comb m cfs it).mp hit with ⟨it0, h0, rfl⟩ | ⟨k, hk, hit⟩
  · rw [flatOwnItem_writes] at hx
    exact hmI.2 it0 h0 x hx hxi
  · rcases (mem_flatCombBlk m cfs k it).mp hit with hd | ⟨it0, h0, rfl⟩
    · obtain ⟨j, hj, hw⟩ := flatDrivers_writes _ _ _ _ hd
      rw [hw] at hx
      have := flatOffV_ge m cfs k
      have hxi' : x < m.vars.size := hm.2.2.1 x hxi
      simp only [List.mem_singleton] at hx
      subst hx
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hxi' (Nat.le_trans this (Nat.le_add_left _ _)))
    · rw [CombItem.writes_rename] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      have := flatOffV_ge m cfs k
      have hxi' : y + flatOffV m cfs k < m.vars.size := hm.2.2.1 _ hxi
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hxi' (Nat.le_trans this (Nat.le_add_left _ _)))

/-- The module written back with a scheduled comb. -/
theorem inlineMod_flatOK (hK : cfs.size = m.insts.size) (hm : m.RefsOK) (hmI : m.InputsOK)
    (hmW : ∀ it ∈ m.comb, it.WF) (hmS : SingleWriter m.comb)
    (hinst : ∀ k j lv, CombItem.instOut k j lv ∈ m.comb →
      k < m.insts.size ∧ j < (cfs[k]!).outputs.size)
    (hcf : ∀ k, k < m.insts.size → (cfs[k]!).FlatOK)
    (c : Array CombItem) (hsched : schedule (inlineMod m cfs) (fun _ _ => #[]) = .ok c) :
    ({ inlineMod m cfs with comb := c } : Module).FlatOK := by
  obtain ⟨hcs, σ, hσ, hσc⟩ := schedule_perm _ _ c hsched
  have hmem : ∀ it ∈ c, it ∈ (inlineMod m cfs).comb := by
    intro it hit
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hit
    have h : c[i] = (inlineMod m cfs).comb[(σ ⟨i, hi⟩).1]'(σ ⟨i, hi⟩).2 := hσc ⟨i, hi⟩
    rw [h]
    exact Array.getElem_mem _
  have hrefs := inlineMod_comb_refs m cfs hK hm hinst (fun k hk => (hcf k hk).1)
  have hseq := inlineMod_seq_refs m cfs hK hm (fun k hk => (hcf k hk).1)
  refine ⟨⟨?_, hseq, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro it hit; exact hrefs it (hmem it hit)
  · intro x hx; exact vars_le_inlineMod m cfs x (hm.2.2.1 x hx)
  · intro x hx; exact vars_le_inlineMod m cfs x (hm.2.2.2.1 x hx)
  · intro inst hinst'; simp [inlineMod] at hinst'
  · exact ⟨(inlineMod_inputsOK m cfs hm hmI).1, fun it hit => (inlineMod_inputsOK m cfs hm hmI).2 it (hmem it hit)⟩
  · intro it hit
    exact inlineMod_comb_WF m cfs hmW (fun k hk => (hcf k hk).2.2.1) it (hmem it hit)
  · intro x i j hi hj hx hx'
    have hSW := inlineMod_SW m cfs hK hm hmS (fun k hk =>
      ⟨(hcf k hk).1, (hcf k hk).2.1, (hcf k hk).2.2.2.1⟩)
    have e1 : c[i] = (inlineMod m cfs).comb[(σ ⟨i, hi⟩).1]'(σ ⟨i, hi⟩).2 := hσc ⟨i, hi⟩
    have e2 : c[j] = (inlineMod m cfs).comb[(σ ⟨j, hj⟩).1]'(σ ⟨j, hj⟩).2 := hσc ⟨j, hj⟩
    simp only at hx hx'
    rw [e1] at hx
    rw [e2] at hx'
    have := hSW x _ _ (σ ⟨i, hi⟩).2 (σ ⟨j, hj⟩).2 hx hx'
    have := hσ.1 (Fin.ext this)
    exact Fin.mk.inj this
  · exact Topo.congr_insts (m := inlineMod m cfs) rfl (schedule_topo _ _ c hsched)

end

end VB
