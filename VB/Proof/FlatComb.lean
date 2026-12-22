import VB.Proof.FlatStart

/-!
# P7c: the combinational part of an inlined module

The environment the flat module computes is the parent's environment followed
by the blocks of the children's environments (`embEnv`).
-/

namespace VB

/-! ### Small facts -/

theorem Val.get_eq_setWidth (v : Val) (w : Nat) : v.get w = v.bv.setWidth w := by
  unfold Val.get
  split
  · rename_i h; subst h; simp
  · rfl

theorem zextTo_eval {v : Nat} (e : Expr v) (w : Nat) (ρ : Env) (μ : Mems) :
    (zextTo e w).eval ρ μ = (e.eval ρ μ).setWidth w := by
  unfold zextTo
  split
  · rename_i h; subst h; simp
  · rfl

theorem Expr.rename_id {w : Nat} (e : Expr w) : e.rename id id = e := by
  induction e <;> simp [Expr.rename, *]

theorem LVal.rename_id (lv : LVal) : lv.rename id id = lv := by
  cases lv <;> simp [LVal.rename, Expr.rename_id]

theorem Stmt.rename_id (s : Stmt) : s.rename id id = s := by
  induction s <;> simp [Stmt.rename, LVal.rename_id, Expr.rename_id, *]

theorem CombItem.rename_id (it : CombItem) : it.rename id id = it := by
  cases it <;> simp [CombItem.rename, LVal.rename_id, Expr.rename_id, Stmt.rename_id]

/-- A flat state read through the blocks. -/
structure FCorr (m : Module) (cfs : Array Module) (s_f s : FState) (ts : Nat → FState) : Prop where
  regs : ∀ x, x < m.vars.size → s_f.regs.getD x default = s.regs.getD x default
  mems : ∀ a, a < m.mems.size → s_f.mems.getD a #[] = s.mems.getD a #[]
  kregs : ∀ k, k < m.insts.size → ∀ x, x < (cfs[k]!).vars.size →
    s_f.regs.getD (flatOffV m cfs k + x) default = (ts k).regs.getD x default
  kmems : ∀ k, k < m.insts.size → ∀ a, a < (cfs[k]!).mems.size →
    s_f.mems.getD (flatOffM m cfs k + a) #[] = (ts k).mems.getD a #[]

/-- What the one-level statements assume of the parent and its flat children. -/
structure Ctx (m : Module) (cfs : Array Module) (kd : Nat → Nat → Array Nat) : Prop where
  hK : cfs.size = m.insts.size
  hm : m.RefsOK
  hmI : m.InputsOK
  hmW : ∀ it ∈ m.comb, it.WF
  hmS : SingleWriter m.comb
  htopo : Topo m kd m.comb
  hinst : ∀ k j lv, CombItem.instOut k j lv ∈ m.comb →
    (k < m.insts.size ∧ j < (cfs[k]!).outputs.size) ∧
      ∀ x ∈ lv.target.toList, x ∉ m.instReads kd k j
  hcf : ∀ k, k < m.insts.size → (cfs[k]!).FlatOK
  hins : ∀ k, k < m.insts.size → (m.insts[k]!).ins.size = (cfs[k]!).inputs.size

abbrev kout0 : Nat → Array Val → Array Val := fun _ _ => #[]
abbrev kd0 : Nat → Nat → Array Nat := fun _ _ => #[]

theorem KoutRespects.kd0 : KoutRespects kd0 kout0 := fun _ _ _ _ _ => rfl

/-! ### The parent's and the children's environments -/

/-- The environment of child `k`: its combinational part from the actuals. -/
def kEnv (cfs : Array Module) (ts : Nat → FState) (inpk : Nat → Array Val) (k : Nat) : Env :=
  (cfs[k]!).cycleEnv kout0 (ts k) (inpk k)

/-- The parent's environment followed by the children's. -/
def embEnv (ρ : Env) (cfs : Array Module) (K : Nat) (ke : Nat → Env) : Env :=
  ρ ++ (cat (fun k => (ke k).toList) K).toArray

theorem off_congr {α β : Type} (f : Nat → List α) (g : Nat → List β) (k : Nat)
    (h : ∀ j, j < k → (f j).length = (g j).length) : off f k = off g k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [off_succ, off_succ, ih (fun j hj => h j (by omega)), h k (by omega)]

theorem embEnv_size (ρ : Env) (cfs : Array Module) (K : Nat) (ke : Nat → Env) :
    (embEnv ρ cfs K ke).size = ρ.size + off (fun k => (ke k).toList) K := by
  unfold embEnv
  simp only [Array.size_append, List.size_toArray, cat_length]

theorem embEnv_parent (ρ : Env) (cfs : Array Module) (K : Nat) (ke : Nat → Env) (x : Nat)
    (hx : x < ρ.size) : (embEnv ρ cfs K ke).getD x default = ρ.getD x default :=
  append_getD_left _ _ x _ hx

theorem embEnv_blk (ρ : Env) (cfs : Array Module) (K : Nat) (ke : Nat → Env) (k x : Nat)
    (hk : k < K) (hx : x < (ke k).size) :
    (embEnv ρ cfs K ke).getD (ρ.size + off (fun k => (ke k).toList) k + x) default =
      (ke k).getD x default := by
  have hl : x < ((ke k).toList).length := by simpa using hx
  have := append_cat_getD ρ (fun k => (ke k).toList) K k x default hk hl
  unfold embEnv
  rw [this, Array.getD_of_lt' _ _ _ hx]
  rfl

theorem envOK_iff (m : Module) (ρ : Env) : m.envOK ρ ↔
    ρ.size = m.vars.size ∧ ∀ i, i < m.vars.size →
      (ρ.getD i default).w = (m.vars.getD i default).width := by
  unfold Module.envOK
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hi => ?_⟩
    have hi' : i < ρ.size := by omega
    rw [Array.getD_of_lt' _ _ _ hi', ← m.vars_getElem!_eq]
    exact h2 i hi'
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun i hi => ?_⟩
    have hi' : i < m.vars.size := by omega
    have := h2 i hi'
    rw [Array.getD_of_lt' _ _ _ hi, ← m.vars_getElem!_eq] at this
    exact this

/-- `g` is the inlined module of `m` and `cfs` with comb `c`. -/
structure IsInline (g m : Module) (cfs : Array Module) (c : Array CombItem) : Prop where
  vars : g.vars = (inlineMod m cfs).vars
  mems : g.mems = (inlineMod m cfs).mems
  inputs : g.inputs = m.inputs
  outputs : g.outputs = m.outputs
  insts : g.insts = #[]
  comb : g.comb = c
  seq : g.seq = (inlineMod m cfs).seq

theorem IsInline.mk' (m : Module) (cfs : Array Module) (c : Array CombItem) :
    IsInline ({ inlineMod m cfs with comb := c } : Module) m cfs c :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### The embedded environment is well-shaped -/

theorem embEnv_envOK (m : Module) (cfs : Array Module) (g : Module) (c : Array CombItem)
    (hg : IsInline g m cfs c) (ρ : Env) (ke : Nat → Env)
    (hρ : m.envOK ρ) (hke : ∀ k, k < m.insts.size → (cfs[k]!).envOK (ke k)) :
    g.envOK (embEnv ρ cfs m.insts.size ke) := by
  have hlen : ∀ j, j < m.insts.size →
      ((ke j).toList).length = (flatVarsBlk m cfs j).length := by
    intro j hj
    rw [Array.length_toList, flatVarsBlk_length, (hke j hj).1]
  have hoff := off_congr _ _ m.insts.size hlen
  have hsz : (embEnv ρ cfs m.insts.size ke).size = g.vars.size := by
    rw [embEnv_size, hoff, hg.vars, inlineMod_vars_size, hρ.1]
  rw [envOK_iff]
  refine ⟨hsz, fun y hy => ?_⟩
  rw [hg.vars] at hy ⊢
  rw [inlineMod_vars_size] at hy
  by_cases hyp : y < m.vars.size
  · rw [embEnv_parent _ _ _ _ _ (by rw [hρ.1]; exact hyp), inlineMod_vars_parent _ _ _ hyp]
    exact ((envOK_iff m ρ).mp hρ).2 y hyp
  · obtain ⟨k, hk, h1, h2⟩ := cat_locate (flatVarsBlk m cfs) m.insts.size (y - m.vars.size) (by omega)
    obtain ⟨x, rfl⟩ : ∃ x, y = m.vars.size + off (flatVarsBlk m cfs) k + x := ⟨y - m.vars.size - off (flatVarsBlk m cfs) k, by omega⟩
    have hx : x < (cfs[k]!).vars.size := by rw [flatVarsBlk_length] at h2; omega
    have hxk : x < (ke k).size := by rw [(hke k hk).1]; exact hx
    have := embEnv_blk ρ cfs m.insts.size ke k x hk hxk
    have e : off (fun k => (ke k).toList) k = off (flatVarsBlk m cfs) k :=
      off_congr _ _ k (fun j hj => hlen j (by omega))
    rw [hρ.1, e] at this
    obtain ⟨nm, hnm⟩ := inlineMod_vars_blk m cfs k x hk hx
    rw [flatOffV_eq] at hnm
    rw [this, hnm]
    exact ((envOK_iff _ _).mp (hke k hk)).2 x hx

/-! ### The data of one cycle -/

/-- The parent's environment, with instance outputs `kout`. -/
def hEnvF (m : Module) (kout : Nat → Array Val → Array Val) (s : FState) (inp : Array Val) : Env :=
  m.evalComb s.mems kout (m.start s inp)

/-- The actuals of instance `k`. -/
def inpK (m : Module) (kout : Nat → Array Val → Array Val) (s : FState) (inp : Array Val)
    (k : Nat) : Array Val := m.kidIns (hEnvF m kout s inp) s.mems k

def embOf (m : Module) (cfs : Array Module) (kout : Nat → Array Val → Array Val) (ts : Nat → FState)
    (s : FState) (inp : Array Val) : Env :=
  embEnv (hEnvF m kout s inp) cfs m.insts.size (kEnv cfs ts (inpK m kout s inp))

section
variable {m : Module} {cfs : Array Module} {kd : Nat → Nat → Array Nat} (ctx : Ctx m cfs kd)
  {g : Module} {c : Array CombItem} (hg : IsInline g m cfs c)

include ctx hg in
theorem start_corr_parent {s_f s : FState} {ts : Nat → FState} (hc : FCorr m cfs s_f s ts)
    (inp : Array Val) (x : Nat) (hx : x < m.vars.size) :
    (g.start s_f inp).getD x default = (m.start s inp).getD x default := by
  have hgx : g.vars.getD x default = m.vars.getD x default := by
    rw [hg.vars]; exact inlineMod_vars_parent m cfs x hx
  by_cases hin : x ∈ m.inputs
  · obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hin
    have hrng : ∀ y ∈ g.inputs, y < g.vars.size := by
      intro y hy; rw [hg.inputs] at hy; rw [hg.vars]
      exact vars_le_inlineMod m cfs y (ctx.hm.2.2.1 y hy)
    have hnd : g.inputs.toList.Nodup := by rw [hg.inputs]; exact ctx.hmI.1
    have hrngm : ∀ y ∈ m.inputs, y < m.vars.size := ctx.hm.2.2.1
    have e1 := start_input g s_f inp hnd hrng j (by rw [hg.inputs]; exact hj)
    have e2 := start_input m s inp ctx.hmI.1 hrngm j hj
    rw [hg.inputs] at e1
    rw [getElem!_pos m.inputs j hj] at e1 e2
    rw [e1, e2, hgx]
  · have hin' : x ∉ g.inputs := by rw [hg.inputs]; exact hin
    rw [start_nonInput _ _ _ _ hin', start_nonInput _ _ _ _ hin]
    have hxg : x < g.vars.size := by rw [hg.vars]; exact vars_le_inlineMod m cfs x hx
    rw [startBase_getD _ _ _ hxg, startBase_getD _ _ _ hx, hgx, getD_zero_get, getD_zero_get, hc.regs x hx]

include ctx hg in
theorem start_corr_blk {s_f : FState} {s : FState} {ts : Nat → FState}
    (hc : FCorr m cfs s_f s ts) (inp inpk : Array Val) (k x : Nat) (hk : k < m.insts.size)
    (hx : x < (cfs[k]!).vars.size) (hxi : x ∉ (cfs[k]!).inputs) :
    (g.start s_f inp).getD (flatOffV m cfs k + x) default =
      ((cfs[k]!).start (ts k) inpk).getD x default := by
  have hlt : flatOffV m cfs k + x < g.vars.size := by
    rw [hg.vars]; have := flatOffV_add_le m cfs k hk; omega
  have hin' : flatOffV m cfs k + x ∉ g.inputs := by
    rw [hg.inputs]; intro h
    have h1 := ctx.hm.2.2.1 _ h
    have h2 := flatOffV_ge m cfs k
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h1) h2)
  rw [start_nonInput _ _ _ _ hin', start_nonInput _ _ _ _ hxi, startBase_getD _ _ _ hlt,
    startBase_getD _ _ _ hx, getD_zero_get, getD_zero_get, hc.kregs k hk x hx]
  obtain ⟨nm, hnm⟩ := inlineMod_vars_blk m cfs k x hk hx
  rw [hg.vars, hnm]

end

/-- The hypotheses of one cycle's comparison. -/
structure RunOK (m : Module) (cfs : Array Module) (kd : Nat → Nat → Array Nat)
    (kout : Nat → Array Val → Array Val) (ts : Nat → FState) (s_f s : FState)
    (g : Module) (c : Array CombItem) : Prop where
  ctx : Ctx m cfs kd
  hg : IsInline g m cfs c
  hkR : KoutRespects kd kout
  hc : FCorr m cfs s_f s ts
  hout : ∀ k, k < m.insts.size → ∀ a,
    kout k a = (cfs[k]!).readOuts ((cfs[k]!).cycleEnv kout0 (ts k) a)

section
variable {m : Module} {cfs : Array Module} {kd : Nat → Nat → Array Nat}
  {kout : Nat → Array Val → Array Val} {ts : Nat → FState} {s_f s : FState}
  {g : Module} {c : Array CombItem} (R : RunOK m cfs kd kout ts s_f s g c) (inp : Array Val)

include R

theorem RunOK.envH : m.envOK (hEnvF m kout s inp) :=
  m.evalComb_envOK _ _ _ (m.start_envOK s inp)

theorem RunOK.solH : Sol m kd kout s.mems m.comb (m.start s inp) (hEnvF m kout s inp) := by
  apply sol_eval m kd kout s.mems m.comb _ _ (m.start_envOK s inp)
  exact ⟨R.ctx.hmS, R.ctx.htopo, R.ctx.hmW,
    fun it hit y hy => (R.ctx.hm.1 it hit).1 y (CombItem.writes_sub_vars it y hy), R.hkR⟩

theorem RunOK.solK (k : Nat) (hk : k < m.insts.size) :
    Sol (cfs[k]!) kd0 kout0 (ts k).mems (cfs[k]!).comb
      ((cfs[k]!).start (ts k) (inpK m kout s inp k)) (kEnv cfs ts (inpK m kout s inp) k) := by
  have hf := R.ctx.hcf k hk
  apply sol_eval (cfs[k]!) kd0 kout0 (ts k).mems (cfs[k]!).comb _ _ ((cfs[k]!).start_envOK _ _)
  exact ⟨hf.2.2.2.1, hf.2.2.2.2, hf.2.2.1,
    fun it hit y hy => (hf.1.1 it hit).1 y (CombItem.writes_sub_vars it y hy), KoutRespects.kd0⟩

theorem RunOK.envK (k : Nat) (hk : k < m.insts.size) :
    (cfs[k]!).envOK (kEnv cfs ts (inpK m kout s inp) k) :=
  (R.solK inp k hk).1

theorem RunOK.envEmb : g.envOK (embOf m cfs kout ts s inp) :=
  embEnv_envOK m cfs g c R.hg _ _ (R.envH inp) (fun k hk => R.envK inp k hk)

end

end VB
