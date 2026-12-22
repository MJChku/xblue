import VB.Proof.FlatSol

/-!
# P7b: clocked blocks of an inlined module

Frame and size lemmas for the pending (next-state) part of `Stmt.exec`,
and folds of statements through a renaming.
-/

namespace VB

def Loc.memTgt : Loc → List MemId
  | .var .. => []
  | .mem m .. => [m]

theorem LVal.loc_memTgt (lv : LVal) (ρ : Env) (μ : Mems) : (lv.loc ρ μ).memTgt = lv.memTarget := by
  cases lv <;> rfl

theorem Loc.write_frame_env {w : Nat} (x : BitVec w) (l : Loc) (p : Env × Mems) (y : VarId)
    (h : y ∉ l.tgt.toList) : (l.write x p).1.getD y default = p.1.getD y default := by
  obtain ⟨ρ, μ⟩ := p
  cases l with
  | var i lo v =>
      simp only [Loc.write]
      rw [modify_getD _ _ _ _ (Val.insert_default _ _)]
      have : i ≠ y := fun hh => h (by simp [Loc.tgt, hh])
      rw [if_neg this]
  | mem _ _ _ _ => rfl

theorem Loc.write_frame_mem {w : Nat} (x : BitVec w) (l : Loc) (p : Env × Mems) (a : MemId)
    (h : a ∉ l.memTgt) : (l.write x p).2.getD a #[] = p.2.getD a #[] := by
  obtain ⟨ρ, μ⟩ := p
  cases l with
  | var i lo v => rfl
  | mem m a' lo v =>
      simp only [Loc.write]
      let g : Array Val → Array Val := fun r => r.modify a' (·.insert lo (x.setWidth v))
      have hg : g #[] = #[] := by simp [g, Array.modify_of_ge]
      show (μ.modify m g).getD a #[] = _
      rw [modify_getD_mems μ m a g hg]
      have : m ≠ a := fun hh => h (by simp [Loc.memTgt, hh])
      rw [if_neg this]

theorem Loc.write_size_env {w : Nat} (x : BitVec w) (l : Loc) (p : Env × Mems) :
    (l.write x p).1.size = p.1.size := by
  obtain ⟨ρ, μ⟩ := p
  cases l <;> simp [Loc.write]

theorem Loc.write_size_mem {w : Nat} (x : BitVec w) (l : Loc) (p : Env × Mems) :
    (l.write x p).2.size = p.2.size := by
  obtain ⟨ρ, μ⟩ := p
  cases l <;> simp [Loc.write]

theorem Stmt.exec_pend_env (μ : Mems) (s : Stmt) (cur : Env) (pend : Env × Mems) (y : VarId) :
    y ∉ s.writes → (s.exec μ cur pend).2.1.getD y default = pend.1.getD y default := by
  induction s generalizing cur pend with
  | skip => intro _; rfl
  | seq a b iha ihb =>
      intro h
      simp only [Stmt.writes, List.mem_append, not_or] at h
      simp only [Stmt.exec]
      rw [ihb _ _ h.2, iha _ _ h.1]
  | ite c t e iht ihe =>
      intro h
      simp only [Stmt.writes, List.mem_append, not_or] at h
      simp only [Stmt.exec]
      split
      · exact iht _ _ h.1
      · exact ihe _ _ h.2
  | assign nb lv e =>
      intro h
      cases nb with
      | false => rfl
      | true =>
          simp only [Stmt.exec]
          apply Loc.write_frame_env
          rw [LVal.loc_tgt]
          simpa [Stmt.writes] using h

theorem Stmt.exec_pend_mem (μ : Mems) (s : Stmt) (cur : Env) (pend : Env × Mems) (a : MemId) :
    a ∉ s.memWrites → (s.exec μ cur pend).2.2.getD a #[] = pend.2.getD a #[] := by
  induction s generalizing cur pend with
  | skip => intro _; rfl
  | seq x y ihx ihy =>
      intro h
      simp only [Stmt.memWrites, List.mem_append, not_or] at h
      simp only [Stmt.exec]
      rw [ihy _ _ h.2, ihx _ _ h.1]
  | ite c t e iht ihe =>
      intro h
      simp only [Stmt.memWrites, List.mem_append, not_or] at h
      simp only [Stmt.exec]
      split
      · exact iht _ _ h.1
      · exact ihe _ _ h.2
  | assign nb lv e =>
      intro h
      cases nb with
      | false => rfl
      | true =>
          simp only [Stmt.exec]
          apply Loc.write_frame_mem
          rw [LVal.loc_memTgt]
          simpa [Stmt.memWrites] using h

theorem Stmt.exec_pend_size (μ : Mems) (s : Stmt) (cur : Env) (pend : Env × Mems) :
    (s.exec μ cur pend).2.1.size = pend.1.size ∧ (s.exec μ cur pend).2.2.size = pend.2.size := by
  induction s generalizing cur pend with
  | skip => exact ⟨rfl, rfl⟩
  | seq a b iha ihb =>
      simp only [Stmt.exec]
      exact ⟨by rw [(ihb _ _).1, (iha _ _).1], by rw [(ihb _ _).2, (iha _ _).2]⟩
  | ite c t e iht ihe =>
      simp only [Stmt.exec]
      split
      · exact iht _ _
      · exact ihe _ _
  | assign nb lv e =>
      cases nb with
      | false => exact ⟨rfl, rfl⟩
      | true => exact ⟨Loc.write_size_env _ _ _, Loc.write_size_mem _ _ _⟩

/-! ### Folds of statements -/

/-- The clocked statements, in order, from the environment `cur`. -/
def seqFold (μ : Mems) (cur : Env) (ls : List Stmt) (p : Env × Mems) : Env × Mems :=
  ls.foldl (fun p s => (s.exec μ cur p).2) p

theorem seqFold_nil (μ : Mems) (cur : Env) (p : Env × Mems) : seqFold μ cur [] p = p := rfl

theorem seqFold_cons (μ : Mems) (cur : Env) (s : Stmt) (ls : List Stmt) (p : Env × Mems) :
    seqFold μ cur (s :: ls) p = seqFold μ cur ls (s.exec μ cur p).2 := rfl

theorem seqFold_append (μ : Mems) (cur : Env) (a b : List Stmt) (p : Env × Mems) :
    seqFold μ cur (a ++ b) p = seqFold μ cur b (seqFold μ cur a p) := by
  unfold seqFold; rw [List.foldl_append]

theorem seqNext_eq (m : Module) (ρ : Env) (μ : Mems) :
    m.seqNext ρ μ = seqFold μ ρ (m.seq.toList.map (·.body)) (ρ, μ) := by
  unfold Module.seqNext seqFold
  rw [← Array.foldl_toList, List.foldl_map]

theorem seqFold_env (μ : Mems) (cur : Env) (ls : List Stmt) (p : Env × Mems) (y : VarId)
    (h : ∀ s ∈ ls, y ∉ s.writes) : (seqFold μ cur ls p).1.getD y default = p.1.getD y default := by
  induction ls generalizing p with
  | nil => rfl
  | cons s ls ih =>
      rw [seqFold_cons, ih _ (fun t ht => h t (List.mem_cons_of_mem _ ht)),
        Stmt.exec_pend_env _ _ _ _ _ (h s List.mem_cons_self)]

theorem seqFold_mem (μ : Mems) (cur : Env) (ls : List Stmt) (p : Env × Mems) (a : MemId)
    (h : ∀ s ∈ ls, a ∉ s.memWrites) : (seqFold μ cur ls p).2.getD a #[] = p.2.getD a #[] := by
  induction ls generalizing p with
  | nil => rfl
  | cons s ls ih =>
      rw [seqFold_cons, ih _ (fun t ht => h t (List.mem_cons_of_mem _ ht)),
        Stmt.exec_pend_mem _ _ _ _ _ (h s List.mem_cons_self)]

theorem seqFold_size (μ : Mems) (cur : Env) (ls : List Stmt) (p : Env × Mems) :
    (seqFold μ cur ls p).1.size = p.1.size ∧ (seqFold μ cur ls p).2.size = p.2.size := by
  induction ls generalizing p with
  | nil => exact ⟨rfl, rfl⟩
  | cons s ls ih =>
      rw [seqFold_cons]
      exact ⟨by rw [(ih _).1, (Stmt.exec_pend_size _ _ _ _).1], by rw [(ih _).2, (Stmt.exec_pend_size _ _ _ _).2]⟩

theorem seqFold_corr (fv : VarId → VarId) (fm : MemId → MemId)
    (hinjv : ∀ a b, fv a = fv b → a = b) (hinjm : ∀ a b, fm a = fm b → a = b)
    (μ μ' : Mems) (cur cur' : Env) (S : List VarId) (T : List MemId) (ls : List Stmt)
    (hS : ∀ s ∈ ls, ∀ x ∈ s.reads ++ s.writes, x ∈ S) (hT : ∀ s ∈ ls, ∀ a ∈ s.mems, a ∈ T)
    (hμ : MCorr fm μ μ' T) (hcur : VCorr fv cur cur' S) :
    ∀ (p p' : Env × Mems), VCorr fv p.1 p'.1 S → MCorr fm p.2 p'.2 T →
      VCorr fv (seqFold μ cur (ls.map (·.rename fv fm)) p).1 (seqFold μ' cur' ls p').1 S ∧
      MCorr fm (seqFold μ cur (ls.map (·.rename fv fm)) p).2 (seqFold μ' cur' ls p').2 T := by
  induction ls with
  | nil => intro p p' h1 h2; exact ⟨h1, h2⟩
  | cons s ls ih =>
      intro p p' h1 h2
      simp only [List.map_cons, seqFold_cons]
      have := Stmt.exec_rename fv fm hinjv hinjm μ μ' s cur cur' p p' S T
        (hS s List.mem_cons_self) (hT s List.mem_cons_self) hμ hcur h1 h2
      exact ih (fun t ht => hS t (List.mem_cons_of_mem _ ht)) (fun t ht => hT t (List.mem_cons_of_mem _ ht))
        _ _ this.2.1 this.2.2

/-! ### The inlined module's clocked blocks -/

/-- Instance `k`'s clocked statements, renamed into the flat module. -/
def gBlk (m : Module) (cfs : Array Module) (k : Nat) : List Stmt :=
  ((cfs[k]!).seq.toList.map (·.body)).map
    (·.rename (· + flatOffV m cfs k) (· + flatOffM m cfs k))

theorem inlineMod_bodies (m : Module) (cfs : Array Module) :
    (inlineMod m cfs).seq.toList.map (·.body) =
      m.seq.toList.map (·.body) ++ cat (gBlk m cfs) m.insts.size := by
  rw [inlineMod_seq_toList, List.map_append]
  congr 1
  unfold cat gBlk flatSeqBlk
  rw [List.map_flatMap]
  congr 1
  funext k
  simp [List.map_map, Function.comp_def]

/-- The next-state pending of the combined environment of instance `k`. -/
def Ck (m : Module) (cfs : Array Module) (kout : Nat → Array Val → Array Val) (ts : Nat → FState)
    (s : FState) (inp : Array Val) (k : Nat) : Env × Mems :=
  (cfs[k]!).seqNext (kEnv cfs ts (inpK m kout s inp) k) (ts k).mems

section
variable {m : Module} {cfs : Array Module} {kd : Nat → Nat → Array Nat}
  {kout : Nat → Array Val → Array Val} {ts : Nat → FState} {s_f s : FState}
  {g : Module} {c : Array CombItem} (R : RunOK m cfs kd kout ts s_f s g c) (inp : Array Val)

include R

/-- The parent's clocked blocks, flat versus hierarchical. -/
theorem RunOK.seq_parent :
    (∀ x, x < m.vars.size →
      (seqFold s_f.mems (embOf m cfs kout ts s inp) (m.seq.toList.map (·.body))
        (embOf m cfs kout ts s inp, s_f.mems)).1.getD x default =
      (m.seqNext (hEnvF m kout s inp) s.mems).1.getD x default) ∧
    (∀ a, a < m.mems.size →
      (seqFold s_f.mems (embOf m cfs kout ts s inp) (m.seq.toList.map (·.body))
        (embOf m cfs kout ts s inp, s_f.mems)).2.getD a #[] =
      (m.seqNext (hEnvF m kout s inp) s.mems).2.getD a #[]) ∧
    (∀ y, m.vars.size ≤ y →
      (seqFold s_f.mems (embOf m cfs kout ts s inp) (m.seq.toList.map (·.body))
        (embOf m cfs kout ts s inp, s_f.mems)).1.getD y default =
      (embOf m cfs kout ts s inp).getD y default) ∧
    (∀ a, m.mems.size ≤ a →
      (seqFold s_f.mems (embOf m cfs kout ts s inp) (m.seq.toList.map (·.body))
        (embOf m cfs kout ts s inp, s_f.mems)).2.getD a #[] = s_f.mems.getD a #[]) := by
  have hmr := R.ctx.hm
  have hbs : ∀ st ∈ m.seq.toList.map (·.body), (∀ x ∈ st.reads ++ st.writes, x < m.vars.size) ∧
      (∀ a ∈ st.mems, a < m.mems.size) ∧ ∀ a ∈ st.memWrites, a < m.mems.size := by
    intro st hst
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hst
    exact hmr.2.1 b (Array.mem_toList_iff.mp hb)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx
    have := (seqFold_corr id id (fun _ _ h => h) (fun _ _ h => h) s_f.mems s.mems
      (embOf m cfs kout ts s inp) (hEnvF m kout s inp) (List.range m.vars.size) (List.range m.mems.size)
      (m.seq.toList.map (·.body))
      (fun st hst y hy => List.mem_range.mpr ((hbs st hst).1 y hy))
      (fun st hst a ha => List.mem_range.mpr ((hbs st hst).2.1 a ha))
      (R.mcorr_parent _ (fun a ha => List.mem_range.mp ha))
      (fun y hy => R.emb_parent inp y (List.mem_range.mp hy))
      (embOf m cfs kout ts s inp, s_f.mems) (hEnvF m kout s inp, s.mems)
      (fun y hy => R.emb_parent inp y (List.mem_range.mp hy))
      (R.mcorr_parent _ (fun a ha => List.mem_range.mp ha))).1
    simp only [Stmt.rename_id, List.map_id'] at this
    rw [seqNext_eq]
    exact this x (List.mem_range.mpr hx)
  · intro a ha
    have := (seqFold_corr id id (fun _ _ h => h) (fun _ _ h => h) s_f.mems s.mems
      (embOf m cfs kout ts s inp) (hEnvF m kout s inp) (List.range m.vars.size) (List.range m.mems.size)
      (m.seq.toList.map (·.body))
      (fun st hst y hy => List.mem_range.mpr ((hbs st hst).1 y hy))
      (fun st hst a ha => List.mem_range.mpr ((hbs st hst).2.1 a ha))
      (R.mcorr_parent _ (fun a ha => List.mem_range.mp ha))
      (fun y hy => R.emb_parent inp y (List.mem_range.mp hy))
      (embOf m cfs kout ts s inp, s_f.mems) (hEnvF m kout s inp, s.mems)
      (fun y hy => R.emb_parent inp y (List.mem_range.mp hy))
      (R.mcorr_parent _ (fun a ha => List.mem_range.mp ha))).2
    simp only [Stmt.rename_id, List.map_id'] at this
    rw [seqNext_eq]
    exact this a (List.mem_range.mpr ha)
  · intro y hy
    rw [seqFold_env]
    intro st hst hyw
    exact absurd ((hbs st hst).1 y (List.mem_append_right _ hyw)) (Nat.not_lt.mpr hy)
  · intro a ha
    rw [seqFold_mem]
    intro st hst haw
    exact absurd ((hbs st hst).2.2 a haw) (Nat.not_lt.mpr ha)

omit R in
theorem gBlk_writes_out (m : Module) (cfs : Array Module) (k : Nat) (hrk : (cfs[k]!).RefsOK)
    (y : Nat) (hy : y < flatOffV m cfs k ∨ flatOffV m cfs k + (cfs[k]!).vars.size ≤ y) :
    ∀ st ∈ gBlk m cfs k, y ∉ st.writes := by
  intro st hst hyw
  unfold gBlk at hst
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hst
  obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
  rw [Stmt.writes_rename] at hyw
  obtain ⟨z, hz, hzy⟩ : ∃ z : Nat, z ∈ b0.body.writes ∧ z + flatOffV m cfs k = y := List.mem_map.mp hyw
  have h1 : z < (cfs[k]!).vars.size := (hrk.2.1 b0 (Array.mem_toList_iff.mp hb0)).1 z (List.mem_append_right _ hz)
  have h2 := hzy
  omega

omit R in
theorem gBlk_memWrites_out (m : Module) (cfs : Array Module) (k : Nat) (hrk : (cfs[k]!).RefsOK)
    (a : Nat) (ha : a < flatOffM m cfs k ∨ flatOffM m cfs k + (cfs[k]!).mems.size ≤ a) :
    ∀ st ∈ gBlk m cfs k, a ∉ st.memWrites := by
  intro st hst haw
  unfold gBlk at hst
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hst
  obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
  rw [Stmt.memWrites_rename] at haw
  obtain ⟨z, hz, hza⟩ : ∃ z : Nat, z ∈ b0.body.memWrites ∧ z + flatOffM m cfs k = a := List.mem_map.mp haw
  have h1 : z < (cfs[k]!).mems.size := (hrk.2.1 b0 (Array.mem_toList_iff.mp hb0)).2.2 z hz
  have h2 := hza
  omega

/-- The six facts about the pending state after the first `K'` instances' blocks. -/
def BlkInv (m : Module) (cfs : Array Module) (kout : Nat → Array Val → Array Val) (ts : Nat → FState)
    (s : FState) (inp : Array Val) (pA P : Env × Mems) (K' : Nat) : Prop :=
  (∀ x, x < m.vars.size → P.1.getD x default = pA.1.getD x default) ∧
  (∀ a, a < m.mems.size → P.2.getD a #[] = pA.2.getD a #[]) ∧
  (∀ k, k < K' → ∀ x, x < (cfs[k]!).vars.size →
    P.1.getD (flatOffV m cfs k + x) default = (Ck m cfs kout ts s inp k).1.getD x default) ∧
  (∀ k, k < K' → ∀ a, a < (cfs[k]!).mems.size →
    P.2.getD (flatOffM m cfs k + a) #[] = (Ck m cfs kout ts s inp k).2.getD a #[]) ∧
  (∀ k, K' ≤ k → k < m.insts.size → ∀ x, x < (cfs[k]!).vars.size →
    P.1.getD (flatOffV m cfs k + x) default = pA.1.getD (flatOffV m cfs k + x) default) ∧
  (∀ k, K' ≤ k → k < m.insts.size → ∀ a, a < (cfs[k]!).mems.size →
    P.2.getD (flatOffM m cfs k + a) #[] = pA.2.getD (flatOffM m cfs k + a) #[])

theorem RunOK.blk_step (pA P : Env × Mems)
    (hpA1 : ∀ y, m.vars.size ≤ y → pA.1.getD y default = (embOf m cfs kout ts s inp).getD y default)
    (hpA2 : ∀ a, m.mems.size ≤ a → pA.2.getD a #[] = s_f.mems.getD a #[])
    (K' : Nat) (hK' : K' < m.insts.size) (hI : BlkInv m cfs kout ts s inp pA P K') :
    BlkInv m cfs kout ts s inp pA (seqFold s_f.mems (embOf m cfs kout ts s inp) (gBlk m cfs K') P) (K' + 1) := by
  obtain ⟨I1, I2, I3, I4, I5, I6⟩ := hI
  have hf := R.ctx.hcf K' hK'
  have hrk := hf.1
  obtain ⟨P', hP'⟩ : ∃ P', P' = seqFold s_f.mems (embOf m cfs kout ts s inp) (gBlk m cfs K') P := ⟨_, rfl⟩
  rw [← hP']
  have hv0 := flatOffV_ge m cfs K'
  have hm0 := flatOffM_ge m cfs K'
  -- the correspondence of block K'
  have hbs : ∀ st ∈ (cfs[K']!).seq.toList.map (·.body),
      (∀ x ∈ st.reads ++ st.writes, x ∈ List.range (cfs[K']!).vars.size) ∧
      (∀ a ∈ st.mems, a ∈ List.range (cfs[K']!).mems.size) := by
    intro st hst
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hst
    obtain ⟨h1, h2, _⟩ := hrk.2.1 b (Array.mem_toList_iff.mp hb)
    exact ⟨fun x hx => List.mem_range.mpr (h1 x hx), fun a ha => List.mem_range.mpr (h2 a ha)⟩
  have hcorr := seqFold_corr (· + flatOffV m cfs K') (· + flatOffM m cfs K')
    (fun _ _ h => Nat.add_right_cancel h) (fun _ _ h => Nat.add_right_cancel h)
    s_f.mems (ts K').mems (embOf m cfs kout ts s inp) (kEnv cfs ts (inpK m kout s inp) K')
    (List.range (cfs[K']!).vars.size) (List.range (cfs[K']!).mems.size)
    ((cfs[K']!).seq.toList.map (·.body))
    (fun st hst => (hbs st hst).1) (fun st hst => (hbs st hst).2)
    (fun a ha => by
      have := R.hc.kmems K' hK' a (List.mem_range.mp ha)
      show s_f.mems.getD (a + flatOffM m cfs K') #[] = _
      rw [Nat.add_comm]; exact this)
    (fun x hx => by
      show (embOf m cfs kout ts s inp).getD (x + flatOffV m cfs K') default = _
      rw [Nat.add_comm]; exact R.emb_blk inp K' x hK' (List.mem_range.mp hx))
    P (kEnv cfs ts (inpK m kout s inp) K', (ts K').mems)
    (fun x hx => by
      show P.1.getD (x + flatOffV m cfs K') default = _
      have hx' := List.mem_range.mp hx
      rw [Nat.add_comm, I5 K' (Nat.le_refl _) hK' x hx', hpA1 _ (by omega)]
      exact R.emb_blk inp K' x hK' hx')
    (fun a ha => by
      show P.2.getD (a + flatOffM m cfs K') #[] = _
      have ha' := List.mem_range.mp ha
      rw [Nat.add_comm, I6 K' (Nat.le_refl _) hK' a ha', hpA2 _ (by omega)]
      exact R.hc.kmems K' hK' a ha')
  have hCk : Ck m cfs kout ts s inp K' =
      seqFold (ts K').mems (kEnv cfs ts (inpK m kout s inp) K') ((cfs[K']!).seq.toList.map (·.body))
        (kEnv cfs ts (inpK m kout s inp) K', (ts K').mems) := by
    unfold Ck; rw [seqNext_eq]
  have hgb : gBlk m cfs K' = ((cfs[K']!).seq.toList.map (·.body)).map
      (·.rename (· + flatOffV m cfs K') (· + flatOffM m cfs K')) := rfl
  rw [← hgb, ← hCk, ← hP'] at hcorr
  -- frames
  have fv : ∀ y, y < flatOffV m cfs K' ∨ flatOffV m cfs K' + (cfs[K']!).vars.size ≤ y →
      P'.1.getD y default = P.1.getD y default :=
    fun y hy => by rw [hP']; exact seqFold_env _ _ _ _ y (gBlk_writes_out m cfs K' hrk y hy)
  have fm : ∀ a, a < flatOffM m cfs K' ∨ flatOffM m cfs K' + (cfs[K']!).mems.size ≤ a →
      P'.2.getD a #[] = P.2.getD a #[] :=
    fun a ha => by rw [hP']; exact seqFold_mem _ _ _ _ a (gBlk_memWrites_out m cfs K' hrk a ha)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; rw [fv x (Or.inl (by omega))]; exact I1 x hx
  · intro a ha; rw [fm a (Or.inl (by omega))]; exact I2 a ha
  · intro k hk x hx
    by_cases hkK : k = K'
    · subst hkK
      have := hcorr.1 x (List.mem_range.mpr hx)
      rw [Nat.add_comm]; exact this
    · have hk' : k < K' := by omega
      have hd := flatOffV_disjoint m cfs hk'
      rw [fv _ (Or.inl (by omega))]; exact I3 k hk' x hx
  · intro k hk a ha
    by_cases hkK : k = K'
    · subst hkK
      have := hcorr.2 a (List.mem_range.mpr ha)
      rw [Nat.add_comm]; exact this
    · have hk' : k < K' := by omega
      have hd := flatOffM_disjoint m cfs hk'
      rw [fm _ (Or.inl (by omega))]; exact I4 k hk' a ha
  · intro k hk hkm x hx
    have hd := flatOffV_disjoint m cfs (show K' < k by omega)
    rw [fv _ (Or.inr (by omega))]; exact I5 k (by omega) hkm x hx
  · intro k hk hkm a ha
    have hd := flatOffM_disjoint m cfs (show K' < k by omega)
    rw [fm _ (Or.inr (by omega))]; exact I6 k (by omega) hkm a ha

theorem RunOK.blk_all (pA : Env × Mems)
    (hpA1 : ∀ y, m.vars.size ≤ y → pA.1.getD y default = (embOf m cfs kout ts s inp).getD y default)
    (hpA2 : ∀ a, m.mems.size ≤ a → pA.2.getD a #[] = s_f.mems.getD a #[]) :
    ∀ K', K' ≤ m.insts.size → BlkInv m cfs kout ts s inp pA
      ((List.range K').foldl (fun p k => seqFold s_f.mems (embOf m cfs kout ts s inp) (gBlk m cfs k) p) pA) K' := by
  intro K'
  induction K' with
  | zero =>
      intro _
      exact ⟨fun _ _ => rfl, fun _ _ => rfl, fun k hk => absurd hk (Nat.not_lt_zero _),
        fun k hk => absurd hk (Nat.not_lt_zero _), fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩
  | succ K' ih =>
      intro h
      rw [List.range_succ, List.foldl_append]
      exact R.blk_step inp pA _ hpA1 hpA2 K' (by omega) (ih (by omega))

/-- The whole of the inlined module's clocked blocks, read through the blocks. -/
theorem RunOK.seq_all :
    let P := (g.seqNext (embOf m cfs kout ts s inp) s_f.mems)
    (∀ x, x < m.vars.size → P.1.getD x default = (m.seqNext (hEnvF m kout s inp) s.mems).1.getD x default) ∧
    (∀ a, a < m.mems.size → P.2.getD a #[] = (m.seqNext (hEnvF m kout s inp) s.mems).2.getD a #[]) ∧
    (∀ k, k < m.insts.size → ∀ x, x < (cfs[k]!).vars.size →
      P.1.getD (flatOffV m cfs k + x) default = (Ck m cfs kout ts s inp k).1.getD x default) ∧
    (∀ k, k < m.insts.size → ∀ a, a < (cfs[k]!).mems.size →
      P.2.getD (flatOffM m cfs k + a) #[] = (Ck m cfs kout ts s inp k).2.getD a #[]) := by
  intro P
  obtain ⟨h1, h2, h3, h4⟩ := R.seq_parent inp
  have hP : P = (List.range m.insts.size).foldl
      (fun p k => seqFold s_f.mems (embOf m cfs kout ts s inp) (gBlk m cfs k) p)
      (seqFold s_f.mems (embOf m cfs kout ts s inp) (m.seq.toList.map (·.body))
        (embOf m cfs kout ts s inp, s_f.mems)) := by
    show g.seqNext _ _ = _
    rw [seqNext_eq, R.hg.seq, inlineMod_bodies, seqFold_append]
    unfold seqFold
    exact foldl_cat (gBlk m cfs) (fun p st => (st.exec s_f.mems (embOf m cfs kout ts s inp) p).2)
      m.insts.size _
  have hI := R.blk_all inp _ h3 h4 m.insts.size (Nat.le_refl _)
  rw [← hP] at hI
  obtain ⟨I1, I2, I3, I4, _, _⟩ := hI
  exact ⟨fun x hx => (I1 x hx).trans (h1 x hx), fun a ha => (I2 a ha).trans (h2 a ha), I3, I4⟩

end

end VB
