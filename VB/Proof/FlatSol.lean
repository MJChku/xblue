import VB.Proof.FlatComb

/-!
# P7c: the embedded environment solves the inlined items

For a `SingleWriter`, `Topo` inlined module, the environment that is the
parent's environment followed by the children's (`embOf`) is a solution
of the flat item list; by uniqueness it is the flat module's environment.
-/

namespace VB

theorem Loc.map_id (l : Loc) : l.map id id = l := by cases l <;> rfl

theorem rst_parent_agree (W : List VarId) (ρ0 ρ ρ0' ρ' : Env)
    (hW : ∀ w ∈ W, w < ρ.size) (hW' : ∀ w ∈ W, w < ρ'.size) (n : Nat)
    (h0 : ∀ y, y < n → ρ0.getD y default = ρ0'.getD y default)
    (h : ∀ y, y < n → ρ.getD y default = ρ'.getD y default) :
    ∀ y, y < n → (rstEnv W ρ0 ρ).getD y default = (rstEnv W ρ0' ρ').getD y default := by
  intro y hy
  rw [rstEnv_getD W ρ0 ρ hW, rstEnv_getD W ρ0' ρ' hW']
  by_cases hyW : y ∈ W
  · rw [if_pos hyW, if_pos hyW]; exact h0 y hy
  · rw [if_neg hyW, if_neg hyW]; exact h y hy

section
variable {m : Module} {cfs : Array Module} {kd : Nat → Nat → Array Nat}
  {kout : Nat → Array Val → Array Val} {ts : Nat → FState} {s_f s : FState}
  {g : Module} {c : Array CombItem} (R : RunOK m cfs kd kout ts s_f s g c) (inp : Array Val)

include R

theorem RunOK.emb_parent (y : Nat) (hy : y < m.vars.size) :
    (embOf m cfs kout ts s inp).getD y default = (hEnvF m kout s inp).getD y default :=
  embEnv_parent _ _ _ _ _ (by rw [(R.envH inp).1]; exact hy)

theorem RunOK.start_parent (y : Nat) (hy : y < m.vars.size) :
    (g.start s_f inp).getD y default = (m.start s inp).getD y default :=
  start_corr_parent R.ctx R.hg R.hc inp y hy

theorem RunOK.mcorr_parent (T : List MemId) (hT : ∀ a ∈ T, a < m.mems.size) :
    MCorr id s_f.mems s.mems T := fun a ha => R.hc.mems a (hT a ha)

/-- A parent item that is not an instance output, run in the flat module. -/
theorem RunOK.parent_step (it0 : CombItem) (h0 : it0 ∈ m.comb)
    (hni : ∀ k j lv, it0 ≠ .instOut k j lv) (E' E : Env)
    (hE : ∀ y, y < m.vars.size → E'.getD y default = E.getD y default) (x : VarId)
    (hx : x ∈ it0.writes) :
    (g.combStep s_f.mems kout0 E' (flatOwnItem m cfs it0)).getD x default =
      (m.combStep s.mems kout E it0).getD x default := by
  have hr := R.ctx.hm.1 it0 h0
  have hown : flatOwnItem m cfs it0 = it0 := by cases it0 <;> simp_all [flatOwnItem]
  have hk : m.combStep s.mems kout E it0 = m.combStep s.mems kout0 E it0 := by
    cases it0 <;> first | rfl | exact absurd rfl (hni _ _ _)
  rw [hown, hk]
  have := CombItem.step_rename id id (fun _ _ h => h) (fun _ _ h => h) g m s_f.mems s.mems it0 E' E
    it0.vars it0.memRefs (fun _ h => h) (fun _ h => h)
    (R.mcorr_parent _ hr.2) (fun y hy => hE y (hr.1 y hy))
  rw [CombItem.rename_id] at this
  exact this x (CombItem.writes_sub_vars it0 x hx)


omit R in
theorem Val.get_setWidth_of_w (v : Val) (w n : Nat) (h : v.w = w) :
    (v.get w).setWidth n = v.bv.setWidth n := by
  obtain ⟨vw, bv⟩ := v
  simp only at h
  subst h
  simp [Val.get]

omit R in
theorem flatOut_snd (hK : cfs.size = m.insts.size) (k j : Nat) (hk : k < m.insts.size)
    (hj : j < (cfs[k]!).outputs.size) :
    (flatOut m cfs k j).2 = ((cfs[k]!).vars.getD ((cfs[k]!).outputs[j]!) default).width := by
  have hk' : k < cfs.size := by omega
  unfold flatOut
  have e1 : cfs[k]! = cfs[k] := getElem!_pos cfs k hk'
  rw [e1] at hj ⊢
  rw [Array.getElem?_eq_getElem hk']
  simp only [Option.bind_some]
  rw [Array.getElem?_eq_getElem hj, getElem!_pos _ j hj]
  simp

theorem RunOK.emb_blk (k x : Nat) (hk : k < m.insts.size) (hx : x < (cfs[k]!).vars.size) :
    (embOf m cfs kout ts s inp).getD (flatOffV m cfs k + x) default =
      (kEnv cfs ts (inpK m kout s inp) k).getD x default := by
  have hke := fun k hk => R.envK inp k hk
  have hlen : ∀ j, j < m.insts.size →
      ((kEnv cfs ts (inpK m kout s inp) j).toList).length = (flatVarsBlk m cfs j).length := by
    intro j hj
    rw [Array.length_toList, flatVarsBlk_length, (hke j hj).1]
  have hxk : x < (kEnv cfs ts (inpK m kout s inp) k).size := by rw [(hke k hk).1]; exact hx
  have := embEnv_blk (hEnvF m kout s inp) cfs m.insts.size (kEnv cfs ts (inpK m kout s inp)) k x hk hxk
  have e : off (fun k => (kEnv cfs ts (inpK m kout s inp) k).toList) k = off (flatVarsBlk m cfs) k :=
    off_congr _ _ k (fun j hj => hlen j (by omega))
  rw [(R.envH inp).1, e, ← flatOffV_eq] at this
  exact this

omit R in
theorem Val.insert_full (old : Val) {w : Nat} (x : BitVec w) (h : old.w = w) :
    old.insert 0 x = ⟨w, x⟩ := by
  obtain ⟨ow, ob⟩ := old
  simp only at h
  subst h
  simp [Val.insert]

theorem RunOK.kEnv_input (k j : Nat) (hk : k < m.insts.size) (hj : j < (cfs[k]!).inputs.size) :
    (kEnv cfs ts (inpK m kout s inp) k).getD ((cfs[k]!).inputs[j]!) default =
      ⟨((cfs[k]!).vars.getD ((cfs[k]!).inputs[j]!) default).width,
        ((inpK m kout s inp k).getD j
          (Val.zero ((cfs[k]!).vars.getD ((cfs[k]!).inputs[j]!) default).width)).get
          ((cfs[k]!).vars.getD ((cfs[k]!).inputs[j]!) default).width⟩ := by
  have hf := R.ctx.hcf k hk
  have hS := R.solK inp k hk
  have hun : ∀ i (hi : i < (cfs[k]!).comb.size), (cfs[k]!).inputs[j]! ∉ ((cfs[k]!).comb[i]).writes := by
    intro i hi hw
    exact hf.2.1.2 _ (Array.getElem_mem hi) _ hw (by rw [getElem!_pos _ j hj]; exact Array.getElem_mem hj)
  rw [hS.2.1 _ hun]
  exact start_input (cfs[k]!) (ts k) _ hf.2.1.1 hf.1.2.2.1 j hj

/-- The input driver of a child input port, run in the flat module. -/
theorem RunOK.driver (k j : Nat) (hk : k < m.insts.size) (hj : j < (cfs[k]!).inputs.size)
    (E' : Env) (hE : ∀ y, y < m.vars.size → E'.getD y default = (embOf m cfs kout ts s inp).getD y default)
    (hy : E'.getD ((cfs[k]!).inputs[j]! + flatOffV m cfs k) default =
      (g.start s_f inp).getD ((cfs[k]!).inputs[j]! + flatOffV m cfs k) default) :
    (embOf m cfs kout ts s inp).getD ((cfs[k]!).inputs[j]! + flatOffV m cfs k) default =
      (g.combStep s_f.mems kout0 E'
        (.assign (.var ((cfs[k]!).inputs[j]! + flatOffV m cfs k) 0
            (((cfs[k]!).vars.getD (cfs[k]!).inputs[j]! default).width))
          (zextTo ((m.insts[k]!).ins.getD j default).e
            (((cfs[k]!).vars.getD (cfs[k]!).inputs[j]! default).width)))).getD
        ((cfs[k]!).inputs[j]! + flatOffV m cfs k) default := by
  have hf := R.ctx.hcf k hk
  have ho : (cfs[k]!).inputs[j]! < (cfs[k]!).vars.size :=
    hf.1.2.2.1 _ (by rw [getElem!_pos _ j hj]; exact Array.getElem_mem hj)
  have hkin := R.kEnv_input inp k j hk hj
  have hjins : j < (m.insts[k]!).ins.size := by rw [R.ctx.hins k hk]; exact hj
  obtain ⟨o, hodef⟩ : ∃ o : Nat, (cfs[k]!).inputs[j]! = o := ⟨_, rfl⟩
  rw [hodef] at ho hy hkin ⊢
  obtain ⟨w, hwdef⟩ : ∃ w, ((cfs[k]!).vars.getD o default).width = w := ⟨_, rfl⟩
  rw [hwdef] at hkin ⊢
  obtain ⟨a, hadef⟩ : ∃ a, (m.insts[k]!).ins[j] = a := ⟨_, rfl⟩
  have hag : (m.insts[k]!).ins.getD j default = a := by rw [← hadef]; exact Array.getD_of_lt' _ _ _ hjins
  have hamem : a ∈ (m.insts[k]!).ins := by rw [← hadef]; exact Array.getElem_mem hjins
  have hinst : (m.insts[k]!) ∈ m.insts := by
    rw [getElem!_pos _ k hk]; exact Array.getElem_mem hk
  have har := R.ctx.hm.2.2.2.2 _ hinst a hamem
  -- the written value
  have hold : (E'.getD (o + flatOffV m cfs k) default).w = w := by
    rw [hy]
    have h1 := ((envOK_iff g _).mp (g.start_envOK s_f inp)).2 (o + flatOffV m cfs k)
      (by rw [R.hg.vars]; have h3 := flatOffV_add_le m cfs k hk; have h4 := Nat.add_lt_add_left ho (flatOffV m cfs k); rw [Nat.add_comm o]; exact Nat.lt_of_lt_of_le h4 h3)
    rw [h1, R.hg.vars]
    obtain ⟨nm, hnm⟩ := inlineMod_vars_blk m cfs k o hk ho
    rw [Nat.add_comm, hnm]
    exact hwdef
  have hex : (zextTo a.e w).eval E' s_f.mems = (a.e.eval (hEnvF m kout s inp) s.mems).setWidth w := by
    rw [zextTo_eval]
    congr 1
    have := Expr.eval_rename id id a.e E' (hEnvF m kout s inp) s_f.mems s.mems
      (fun y hy' => by show E'.getD y default = _; rw [hE y (har.1 y hy'), R.emb_parent inp y (har.1 y hy')])
      (R.mcorr_parent _ har.2)
    rwa [Expr.rename_id] at this
  rw [hag]
  simp only [Module.combStep, LVal.loc]
  rw [hex]
  simp only [Loc.writeEnv]
  rw [modify_getD _ _ _ _ (Val.insert_default _ _), if_pos rfl, BitVec.setWidth_eq,
    Val.insert_full _ _ hold]
  rw [Nat.add_comm o, R.emb_blk inp k o hk ho, hkin]
  have e1 : (inpK m kout s inp k).getD j (Val.zero w) = ⟨a.w, a.e.eval (hEnvF m kout s inp) s.mems⟩ := by
    unfold inpK Module.kidIns
    have : m.insts[k]? = some (m.insts[k]!) := by
      rw [getElem!_pos _ k hk]; exact Array.getElem?_eq_getElem hk
    rw [this]
    simp only
    rw [Array.getD_of_lt' _ _ _ (by simpa using hjins)]
    simp only [Array.getElem_map]
    subst hadef
    rfl
  rw [e1, Val.get_eq_setWidth]

/-- An instance output item of the parent, run in the flat module. -/
theorem RunOK.parent_instOut (k j : Nat) (lv : LVal) (h0 : CombItem.instOut k j lv ∈ m.comb)
    (E' E : Env)
    (hE : ∀ y, y < m.vars.size → E'.getD y default = E.getD y default) (x : VarId)
    (hx : x ∈ (CombItem.instOut k j lv).writes)
    (hEi : ∀ y ∈ m.instReads kd k j, E.getD y default = (hEnvF m kout s inp).getD y default)
    (hEp : ∀ q, flatOffV m cfs k ≤ q → E'.getD q default = (embOf m cfs kout ts s inp).getD q default) :
    (g.combStep s_f.mems kout0 E' (flatOwnItem m cfs (.instOut k j lv))).getD x default =
      (m.combStep s.mems kout E (.instOut k j lv)).getD x default := by
  obtain ⟨⟨hk, hj⟩, _⟩ := R.ctx.hinst k j lv h0
  have hr := R.ctx.hm.1 _ h0
  have hlvr : ∀ y ∈ lv.reads, y < m.vars.size := fun y hy => hr.1 y (by simp [CombItem.vars, hy])
  have hlvm : ∀ a ∈ lv.mems, a < m.mems.size := fun a ha => hr.2 a (by simp [CombItem.memRefs, ha])
  have hxlt : x < m.vars.size := hr.1 x (CombItem.writes_sub_vars _ x hx)
  rw [flatOwnItem_instOut]
  simp only [Module.combStep]
  have hl : lv.loc E' s_f.mems = lv.loc E s.mems := by
    have := LVal.loc_rename id id lv E' E s_f.mems s.mems (fun y hy => hE y (hlvr y hy))
      (R.mcorr_parent _ hlvm)
    rwa [LVal.rename_id, Loc.map_id] at this
  have hval : (zextTo (.var (flatOut m cfs k j).1 (flatOut m cfs k j).2) lv.width).eval E' s_f.mems =
      ((kout k (m.kidIns E s.mems k)).getD j default).get lv.width := by
    rw [zextTo_eval]
    simp only [Expr.eval]
    have ho : (cfs[k]!).outputs[j]! < (cfs[k]!).vars.size :=
      (R.ctx.hcf k hk).1.2.2.2.1 _ (by rw [getElem!_pos _ j hj]; exact Array.getElem_mem hj)
    rw [getD_zero_get, flatOut_fst m cfs R.ctx.hK k j hk hj, flatOut_snd (m := m) (cfs := cfs) R.ctx.hK k j hk hj,
      hEp _ (by omega), Nat.add_comm, R.emb_blk inp k _ hk ho]
    have hkv : (kEnv cfs ts (inpK m kout s inp) k).getD ((cfs[k]!).outputs[j]!) default =
        (kout k (m.kidIns E s.mems k)).getD j default := by
      have h1 : (kout k (m.kidIns E s.mems k)).getD j default =
          (kout k (inpK m kout s inp k)).getD j default :=
        R.hkR k j _ _ (Module.kidIns_congr m kd E _ s.mems k j hEi)
      rw [h1, R.hout k hk]
      unfold Module.readOuts
      have hj' : j < ((cfs[k]!).outputs.map fun x =>
          ((cfs[k]!).cycleEnv kout0 (ts k) (inpK m kout s inp k)).getD x default).size := by simpa using hj
      rw [Array.getD_of_lt' _ j default hj', Array.getElem_map, ← getElem!_pos (cfs[k]!).outputs j hj]
      rfl
    rw [hkv]
    have hw := ((envOK_iff _ _).mp (R.envK inp k hk)).2 _ ho
    rw [Val.get_setWidth_of_w _ _ _ (by rw [hkv] at hw; exact hw), Val.get_eq_setWidth]
  rw [hl, hval]
  exact Loc.writeEnv_congr _ _ _ _ x (hE x hxlt)

theorem RunOK.child_step (k : Nat) (hk : k < m.insts.size) (it0 : CombItem) (h0 : it0 ∈ (cfs[k]!).comb)
    (E' E : Env) (hE : VCorr (· + flatOffV m cfs k) E' E it0.vars) (x : VarId) (hx : x ∈ it0.writes) :
    (g.combStep s_f.mems kout0 E'
        (it0.rename (· + flatOffV m cfs k) (· + flatOffM m cfs k))).getD (x + flatOffV m cfs k) default =
      ((cfs[k]!).combStep (ts k).mems kout0 E it0).getD x default := by
  have hr := (R.ctx.hcf k hk).1.1 it0 h0
  have := CombItem.step_rename (· + flatOffV m cfs k) (· + flatOffM m cfs k)
    (fun _ _ h => Nat.add_right_cancel h) (fun _ _ h => Nat.add_right_cancel h) g (cfs[k]!)
    s_f.mems (ts k).mems it0 E' E it0.vars it0.memRefs (fun _ h => h) (fun _ h => h)
    (fun a ha => by
      have := R.hc.kmems k hk a (hr.2 a ha)
      show s_f.mems.getD (a + flatOffM m cfs k) #[] = _
      rw [Nat.add_comm]; exact this)
    hE
  exact this x (CombItem.writes_sub_vars it0 x hx)

section
variable (hc1 : ∀ it ∈ c, it ∈ (inlineMod m cfs).comb)
  (hc2 : ∀ it ∈ (inlineMod m cfs).comb, it ∈ c)

include hc2 in
theorem RunOK.written_of_mem (it : CombItem) (hit : it ∈ (inlineMod m cfs).comb) (y : VarId)
    (hy : y ∈ it.writes) : ∃ i, ∃ hi : i < c.size, y ∈ (c[i]).writes := by
  obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp (hc2 it hit)
  exact ⟨i, hi, hy⟩

include hc1 hc2 in
theorem RunOK.sol_emb :
    Sol g kd0 kout0 s_f.mems c (g.start s_f inp) (embOf m cfs kout ts s inp) := by
  have hsolH := R.solH inp
  have hmr := R.ctx.hm
  have hsz : (embOf m cfs kout ts s inp).size = g.vars.size := (R.envEmb inp).1
  have hgsz : (g.start s_f inp).size = g.vars.size := start_size g s_f inp
  have hhsz : (hEnvF m kout s inp).size = m.vars.size := (R.envH inp).1
  have hmg : m.vars.size ≤ g.vars.size := by rw [R.hg.vars]; exact Nat.le_of_lt_succ (by
    rw [inlineMod_vars_size]; omega) 
  refine ⟨R.envEmb inp, ?_, ?_⟩
  · -- unwritten variables
    intro (y : Nat) hy
    by_cases hyp : y < m.vars.size
    · rw [R.emb_parent inp y hyp, R.start_parent inp y hyp]
      apply hsolH.2.1 y
      intro i0 hi0 hw
      have hit : flatOwnItem m cfs (m.comb[i0]) ∈ (inlineMod m cfs).comb :=
        (mem_inlineMod_comb m cfs _).mpr (Or.inl ⟨_, Array.getElem_mem hi0, rfl⟩)
      obtain ⟨i, hi, hh⟩ := R.written_of_mem hc2 _ hit y (by rw [flatOwnItem_writes]; exact hw)
      exact hy i hi hh
    · by_cases hyg : y < g.vars.size
      · have hyl : y - m.vars.size < off (flatVarsBlk m cfs) m.insts.size := by
          have := inlineMod_vars_size m cfs
          rw [R.hg.vars] at hyg
          omega
        obtain ⟨k, hk, h1, h2⟩ := cat_locate (flatVarsBlk m cfs) m.insts.size (y - m.vars.size) hyl
        obtain ⟨x, rfl⟩ : ∃ x, y = flatOffV m cfs k + x :=
          ⟨y - flatOffV m cfs k, by have hoff := flatOffV_eq m cfs k; omega⟩
        have hx : x < (cfs[k]!).vars.size := by
          have hoff := flatOffV_eq m cfs k
          have hl := flatVarsBlk_length m cfs k
          omega
        have hxi : x ∉ (cfs[k]!).inputs := by
          intro hxi
          obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hxi
          have hit : (.assign (.var ((cfs[k]!).inputs[j] + flatOffV m cfs k) 0
              (((cfs[k]!).vars.getD (cfs[k]!).inputs[j]! default).width))
              (zextTo ((m.insts[k]!).ins.getD j default).e
                (((cfs[k]!).vars.getD (cfs[k]!).inputs[j]! default).width)) : CombItem) ∈
              (inlineMod m cfs).comb := by
            refine (mem_inlineMod_comb m cfs _).mpr (Or.inr ⟨k, hk, (mem_flatCombBlk m cfs k _).mpr
              (Or.inl ((mem_flatDrivers _ _ _ _).mpr ⟨j, hj, ?_⟩))⟩)
            simp only [getElem!_pos (cfs[k]!).inputs j hj]
          obtain ⟨i, hi, hh⟩ := R.written_of_mem hc2 _ hit ((cfs[k]!).inputs[j] + flatOffV m cfs k) (by simp [CombItem.writes, LVal.target])
          exact hy i hi (by rw [Nat.add_comm]; exact hh)
        have hxw : ∀ i (hi : i < (cfs[k]!).comb.size), x ∉ ((cfs[k]!).comb[i]).writes := by
          intro i hi hw
          have hit : ((cfs[k]!).comb[i]).rename (· + flatOffV m cfs k) (· + flatOffM m cfs k) ∈
              (inlineMod m cfs).comb :=
            (mem_inlineMod_comb m cfs _).mpr (Or.inr ⟨k, hk, (mem_flatCombBlk m cfs k _).mpr
              (Or.inr ⟨_, Array.getElem_mem hi, rfl⟩)⟩)
          obtain ⟨i', hi', hh⟩ := R.written_of_mem hc2 _ hit (x + flatOffV m cfs k) (by
            rw [CombItem.writes_rename]; exact List.mem_map.mpr ⟨x, hw, rfl⟩)
          exact hy i' hi' (by rw [Nat.add_comm]; exact hh)
        rw [R.emb_blk inp k x hk hx, (R.solK inp k hk).2.1 x hxw]
        exact (start_corr_blk R.ctx R.hg R.hc inp _ k x hk hx hxi).symm
      · rw [Array.getD_of_ge _ _ _ (by omega), Array.getD_of_ge _ _ _ (by omega)]
  · intro i hi (x : Nat) hx
    have hit := hc1 _ (Array.getElem_mem hi)
    rcases (mem_inlineMod_comb m cfs _).mp hit with ⟨it0, h0, he⟩ | ⟨k, hk, hk'⟩
    · rw [← he] at hx ⊢
      rw [flatOwnItem_writes] at hx ⊢
      obtain ⟨i0, hi0, he0⟩ := Array.mem_iff_getElem.mp h0
      have hS := hsolH.2.2 i0 hi0 x (by rw [he0]; exact hx)
      rw [he0] at hS
      have hr := hmr.1 it0 h0
      have hxp : x < m.vars.size := hr.1 x (CombItem.writes_sub_vars it0 x hx)
      have hW : ∀ w : Nat, w ∈ it0.writes → w < m.vars.size := fun w hw => hr.1 w (CombItem.writes_sub_vars it0 w hw)
      rw [R.emb_parent inp x hxp, hS]
      have hE : ∀ y, y < m.vars.size →
          (rstEnv it0.writes (g.start s_f inp) (embOf m cfs kout ts s inp)).getD y default =
          (rstEnv it0.writes (m.start s inp) (hEnvF m kout s inp)).getD y default :=
        rst_parent_agree _ _ _ _ _ (fun w hw => by rw [hsz]; exact Nat.lt_of_lt_of_le (hW w hw) hmg)
          (fun w hw => by rw [hhsz]; exact hW w hw) _
          (fun y hy => R.start_parent inp y hy) (fun y hy => R.emb_parent inp y hy)
      by_cases hinst : ∃ k j lv, it0 = .instOut k j lv
      · obtain ⟨k, j, lv, rfl⟩ := hinst
        refine (R.parent_instOut inp k j lv h0 _ _ hE x hx ?_ ?_).symm
        · intro y hy
          obtain ⟨_, hnot⟩ := R.ctx.hinst k j lv h0
          rw [rstEnv_getD _ _ _ (fun w hw => by rw [hhsz]; exact hW w hw)]
          rw [if_neg]
          intro hyw
          exact hnot y (by simpa [CombItem.writes] using hyw) hy
        · intro q hq
          rw [rstEnv_getD _ _ _ (fun w hw => by rw [hsz]; exact Nat.lt_of_lt_of_le (hW w hw) hmg), if_neg]
          intro hyw
          have := hW q hyw
          have := flatOffV_ge m cfs k
          omega
      · have hni : ∀ k j lv, it0 ≠ .instOut k j lv := fun k j lv h => hinst ⟨k, j, lv, h⟩
        exact (R.parent_step it0 h0 hni _ _ hE x hx).symm
    · rcases (mem_flatCombBlk m cfs k _).mp hk' with hd | ⟨it0, h0, he⟩
      · obtain ⟨j, hj, hjeq⟩ := (mem_flatDrivers _ _ _ _).mp hd
        rw [hjeq] at hx ⊢
        have hxe : x = (cfs[k]!).inputs[j]! + flatOffV m cfs k := by
          simpa [CombItem.writes, LVal.target] using hx
        rw [hxe]
        have hok : (cfs[k]!).inputs[j]! < (cfs[k]!).vars.size :=
          (R.ctx.hcf k hk).1.2.2.1 _ (by rw [getElem!_pos _ j hj]; exact Array.getElem_mem hj)
        have hlt : (cfs[k]!).inputs[j]! + flatOffV m cfs k < g.vars.size := by
          have h3 := flatOffV_add_le m cfs k hk
          rw [R.hg.vars]
          have h4 := Nat.add_lt_add_left hok (flatOffV m cfs k)
          rw [Nat.add_comm (cfs[k]!).inputs[j]!]
          exact Nat.lt_of_lt_of_le h4 h3
        refine R.driver inp k j hk hj _ ?_ ?_
        · intro y hy
          rw [rstEnv_getD _ _ _ (fun w hw => by
            simp only [CombItem.writes, List.mem_singleton, LVal.target, Option.toList] at hw
            rw [hsz, hw]; exact hlt), if_neg]
          intro hyw
          simp only [CombItem.writes, List.mem_singleton, LVal.target, Option.toList] at hyw
          have := flatOffV_ge m cfs k
          omega
        · rw [rstEnv_getD _ _ _ (fun w hw => by
            simp only [CombItem.writes, List.mem_singleton, LVal.target, Option.toList] at hw
            rw [hsz, hw]; exact hlt), if_pos]
          simp [CombItem.writes, LVal.target]
      · rw [← he] at hx ⊢
        rw [CombItem.writes_rename] at hx ⊢
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
        obtain ⟨i0, hi0, he0⟩ := Array.mem_iff_getElem.mp h0
        have hS := (R.solK inp k hk).2.2 i0 hi0 z (by rw [he0]; exact hz)
        rw [he0] at hS
        have hf := R.ctx.hcf k hk
        have hr := hf.1.1 it0 h0
        have hzlt : z < (cfs[k]!).vars.size := hr.1 z (CombItem.writes_sub_vars it0 z hz)
        have hlt : ∀ w ∈ it0.writes, w < (cfs[k]!).vars.size :=
          fun w hw => hr.1 w (CombItem.writes_sub_vars it0 w hw)
        have hlt' : ∀ w ∈ it0.writes.map (· + flatOffV m cfs k), w < g.vars.size := by
          intro w hw
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
          have h3 := flatOffV_add_le m cfs k hk
          have h4 := Nat.add_lt_add_left (hlt u hu) (flatOffV m cfs k)
          rw [R.hg.vars]
          show u + flatOffV m cfs k < _
          rw [Nat.add_comm u]
          exact Nat.lt_of_lt_of_le h4 h3
        show _ = (g.combStep s_f.mems kout0 (rstEnv (it0.writes.map (· + flatOffV m cfs k)) _ _)
          (it0.rename (· + flatOffV m cfs k) (· + flatOffM m cfs k))).getD (z + flatOffV m cfs k) default
        have e1 : (embOf m cfs kout ts s inp).getD (z + flatOffV m cfs k) default =
            (kEnv cfs ts (inpK m kout s inp) k).getD z default := by
          rw [Nat.add_comm]; exact R.emb_blk inp k z hk hzlt
        rw [e1, hS]
        refine (R.child_step k hk it0 h0 _ _ ?_ z hz).symm
        intro y hy
        have hyl : y < (cfs[k]!).vars.size := hr.1 y hy
        show (rstEnv _ _ _).getD (y + flatOffV m cfs k) default = _
        rw [rstEnv_getD _ _ _ (fun w hw => by rw [hsz]; exact hlt' w hw),
          rstEnv_getD _ _ _ (fun w hw => by rw [(R.envK inp k hk).1]; exact hlt w hw)]
        by_cases hyw : y ∈ it0.writes
        · rw [if_pos (List.mem_map.mpr ⟨y, hyw, rfl⟩), if_pos hyw]
          have hni : y ∉ (cfs[k]!).inputs := fun hh => hf.2.1.2 it0 h0 y hyw hh
          rw [Nat.add_comm y]
          exact start_corr_blk R.ctx R.hg R.hc inp _ k y hk hyl hni
        · rw [if_neg (fun hh => hyw (by
            obtain ⟨u, hu, hue⟩ := List.mem_map.mp hh
            have : u = y := Nat.add_right_cancel hue
            exact this ▸ hu)), if_neg hyw, Nat.add_comm y]
          exact R.emb_blk inp k y hk hyl

include hc1 hc2 in
theorem RunOK.cycleEnv_eq (hF : g.FlatOK) :
    g.cycleEnv kout0 s_f inp = embOf m cfs kout ts s inp := by
  have hgc : g.comb = c := R.hg.comb
  have hso : SolOK g kd0 kout0 c := by
    rw [← hgc]
    refine ⟨hF.2.2.2.1, hF.2.2.2.2, hF.2.2.1, fun it hit y hy => ?_, KoutRespects.kd0⟩
    exact (hF.1.1 it hit).1 y (CombItem.writes_sub_vars it y hy)
  have h1 : Sol g kd0 kout0 s_f.mems c (g.start s_f inp) (g.cycleEnv kout0 s_f inp) := by
    unfold Module.cycleEnv Module.evalComb
    rw [hgc]
    exact sol_eval g kd0 kout0 s_f.mems c hso _ (g.start_envOK s_f inp)
  exact sol_unique g kd0 kout0 s_f.mems c hso _ _ _ (g.start_envOK s_f inp) h1
    (R.sol_emb inp hc1 hc2)

end

end

end VB
