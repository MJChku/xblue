import VB.Proof.FlatState

/-!
# P7e: one-level inlining is sound

For instance-free flat children `cfs[k]` whose output dependency summaries
are `kd`, the inlined module `g` (with its items scheduled) is equivalent to
the parent with its instances replaced by the children's flat machines.
The state map is functional: `s_f ↦ (parentSt s_f, blkSt s_f)`.
-/

namespace VB
open Mealy

section
variable {m : Module} {cfs : Array Module} {kd : Nat → Nat → Array Nat}
  {g : Module} {c : Array CombItem}

/-- The instance machines: the flat children. -/
def kidM (cfs : Array Module) (m : Module) : Fin m.insts.size → Machine :=
  fun k => (cfs[k.1]!).flatDen

/-- Instance output functions of the children at the blocks of `s_f`. -/
def koutS (m : Module) (cfs : Array Module) (s_f : FState) : Nat → Array Val → Array Val :=
  m.koutOf (kidM cfs m) (fun k => blkSt m cfs s_f k.1)

structure InlineOK (m : Module) (cfs : Array Module) (kd : Nat → Nat → Array Nat)
    (g : Module) (c : Array CombItem) : Prop where
  ctx : Ctx m cfs kd
  hg : IsInline g m cfs c
  hc1 : ∀ it ∈ c, it ∈ (inlineMod m cfs).comb
  hc2 : ∀ it ∈ (inlineMod m cfs).comb, it ∈ c
  hF : g.FlatOK
  hres : ∀ k, k < m.insts.size → ∀ (t : FState) (j : Nat) (a b : Array Val),
    (∀ i ∈ kd k j, a.getD i default = b.getD i default) →
    ((cfs[k]!).readOuts ((cfs[k]!).cycleEnv kout0 t a)).getD j default =
      ((cfs[k]!).readOuts ((cfs[k]!).cycleEnv kout0 t b)).getD j default

variable (I : InlineOK m cfs kd g c)

include I in
theorem InlineOK.run (s_f : FState) :
    RunOK m cfs kd (koutS m cfs s_f) (blkSt m cfs s_f) s_f (parentSt m s_f) g c where
  ctx := I.ctx
  hg := I.hg
  hkR := by
    intro k j a b h
    unfold koutS Module.koutOf
    by_cases hk : k < m.insts.size
    · simp only [hk, dite_true]
      exact I.hres k hk _ j a b h
    · simp only [hk, dite_false]
  hc := fcorr_split m cfs s_f
  hout := by
    intro k hk a
    unfold koutS Module.koutOf
    simp only [hk, dite_true]
    rfl

include I in
theorem InlineOK.out_eq (s_f : FState) (i : Array Val) :
    g.readOuts (g.cycleEnv kout0 s_f i) =
      m.readOuts (m.cycleEnv (koutS m cfs s_f) (parentSt m s_f) i) := by
  have R := I.run s_f
  rw [R.cycleEnv_eq i I.hc1 I.hc2 I.hF]
  show g.readOuts (embOf m cfs (koutS m cfs s_f) (blkSt m cfs s_f) (parentSt m s_f) i) =
    m.readOuts (hEnvF m (koutS m cfs s_f) (parentSt m s_f) i)
  unfold Module.readOuts
  rw [I.hg.outputs]
  apply Array.ext (by simp)
  intro j h1 h2
  have hj : j < m.outputs.size := by simpa using h1
  simp only [Array.getElem_map]
  have hx : m.outputs[j] < m.vars.size := I.ctx.hm.2.2.2.1 _ (Array.getElem_mem hj)
  exact R.emb_parent i _ hx

include I in
theorem InlineOK.next_parent (s_f : FState) (i : Array Val) :
    parentSt m ((g.flatDen).next s_f i) =
      m.nextF (m.cycleEnv (koutS m cfs s_f) (parentSt m s_f) i) (parentSt m s_f) := by
  have R := I.run s_f
  have hce := R.cycleEnv_eq i I.hc1 I.hc2 I.hF
  obtain ⟨S1, S2, -, -⟩ := R.seq_all i
  show parentSt m (g.nextF (g.cycleEnv kout0 s_f i) s_f) = _
  rw [hce]
  show parentSt m ⟨g.restrict (g.seqNext (embOf m cfs (koutS m cfs s_f) (blkSt m cfs s_f) (parentSt m s_f) i) s_f.mems).1,
      (g.seqNext (embOf m cfs (koutS m cfs s_f) (blkSt m cfs s_f) (parentSt m s_f) i) s_f.mems).2⟩ =
    ⟨m.restrict (m.seqNext (hEnvF m (koutS m cfs s_f) (parentSt m s_f) i) (parentSt m s_f).mems).1,
      (m.seqNext (hEnvF m (koutS m cfs s_f) (parentSt m s_f) i) (parentSt m s_f).mems).2⟩
  generalize g.seqNext (embOf m cfs (koutS m cfs s_f) (blkSt m cfs s_f) (parentSt m s_f) i) s_f.mems = P at S1 S2 ⊢
  have hsz : (m.seqNext (hEnvF m (koutS m cfs s_f) (parentSt m s_f) i) (parentSt m s_f).mems).2.size =
      m.mems.size := by
    rw [seqNext_eq]
    exact ((seqFold_size _ _ _ _).2).trans (tab_size _ _)
  generalize m.seqNext (hEnvF m (koutS m cfs s_f) (parentSt m s_f) i) (parentSt m s_f).mems = H at S1 S2 hsz ⊢
  unfold parentSt
  simp only [FState.mk.injEq]
  constructor
  · apply Array.ext_getD' _ _ default (by simp [Module.restrict, tab_size])
    intro y
    by_cases hy : y < m.vars.size
    · rw [tab_getD _ _ _ _ hy, Module.restrict_getD _ _ _ hy,
        Module.restrict_getD _ _ _ (by rw [I.hg.vars]; exact vars_le_inlineMod m cfs y hy),
        I.hg.vars, inlineMod_vars_parent m cfs y hy, getD_zero_get, getD_zero_get, S1 y hy]
    · rw [tab_getD_ge _ _ _ _ (Nat.not_lt.mp hy), Array.getD_of_ge _ _ _ (by simp [Module.restrict]; omega)]
  · apply Array.ext_getD' _ _ #[] (by rw [tab_size, hsz])
    intro y
    by_cases hy : y < m.mems.size
    · rw [tab_getD _ _ _ _ hy, S2 y hy]
    · rw [tab_getD_ge _ _ _ _ (Nat.not_lt.mp hy), Array.getD_of_ge _ _ _ (by omega)]

include I in
theorem InlineOK.next_blk (s_f : FState) (i : Array Val) (k : Nat) (hk : k < m.insts.size) :
    blkSt m cfs ((g.flatDen).next s_f i) k =
      (cfs[k]!).nextF ((cfs[k]!).cycleEnv kout0 (blkSt m cfs s_f k)
        (m.kidIns (m.cycleEnv (koutS m cfs s_f) (parentSt m s_f) i) (parentSt m s_f).mems k))
        (blkSt m cfs s_f k) := by
  have R := I.run s_f
  have hce := R.cycleEnv_eq i I.hc1 I.hc2 I.hF
  obtain ⟨-, -, S3, S4⟩ := R.seq_all i
  show blkSt m cfs (g.nextF (g.cycleEnv kout0 s_f i) s_f) k = _
  rw [hce]
  show blkSt m cfs ⟨g.restrict (g.seqNext (embOf m cfs (koutS m cfs s_f) (blkSt m cfs s_f) (parentSt m s_f) i) s_f.mems).1,
      (g.seqNext (embOf m cfs (koutS m cfs s_f) (blkSt m cfs s_f) (parentSt m s_f) i) s_f.mems).2⟩ k =
    ⟨(cfs[k]!).restrict (Ck m cfs (koutS m cfs s_f) (blkSt m cfs s_f) (parentSt m s_f) i k).1,
      (Ck m cfs (koutS m cfs s_f) (blkSt m cfs s_f) (parentSt m s_f) i k).2⟩
  generalize g.seqNext (embOf m cfs (koutS m cfs s_f) (blkSt m cfs s_f) (parentSt m s_f) i) s_f.mems = P at S3 S4 ⊢
  have hsz : (Ck m cfs (koutS m cfs s_f) (blkSt m cfs s_f) (parentSt m s_f) i k).2.size =
      (cfs[k]!).mems.size := by
    unfold Ck
    rw [seqNext_eq]
    exact ((seqFold_size _ _ _ _).2).trans (tab_size _ _)
  have hC3 := S3 k hk
  have hC4 := S4 k hk
  generalize Ck m cfs (koutS m cfs s_f) (blkSt m cfs s_f) (parentSt m s_f) i k = C at hC3 hC4 hsz ⊢
  unfold blkSt
  simp only [FState.mk.injEq]
  constructor
  · apply Array.ext_getD' _ _ default (by simp [Module.restrict, tab_size])
    intro y
    by_cases hy : y < (cfs[k]!).vars.size
    · have h1 := flatOffV_add_le m cfs k hk
      rw [tab_getD _ _ _ _ hy, Module.restrict_getD _ _ _ hy,
        Module.restrict_getD _ _ _ (by rw [I.hg.vars]; omega)]
      obtain ⟨nm, hnm⟩ := inlineMod_vars_blk m cfs k y hk hy
      rw [I.hg.vars, hnm, getD_zero_get, getD_zero_get, hC3 y hy]
    · rw [tab_getD_ge _ _ _ _ (Nat.not_lt.mp hy), Array.getD_of_ge _ _ _ (by simp [Module.restrict]; omega)]
  · apply Array.ext_getD' _ _ #[] (by rw [tab_size, hsz])
    intro y
    by_cases hy : y < (cfs[k]!).mems.size
    · rw [tab_getD _ _ _ _ hy, hC4 y hy]
    · rw [tab_getD_ge _ _ _ _ (Nat.not_lt.mp hy), Array.getD_of_ge _ _ _ (by omega)]

include I in
/-- **One-level inlining.** -/
theorem InlineOK.equiv : Equiv g.flatDen (m.den (kidM cfs m)) := by
  refine Equiv.of_map (M := g.flatDen) (N := m.den (kidM cfs m))
    (fun s_f => (parentSt m s_f, fun k => blkSt m cfs s_f k.1)) ?_ ?_ ?_ ?_
  · intro s_f i
    exact I.out_eq s_f i
  · intro s_f i
    refine Prod.ext (I.next_parent s_f i) ?_
    funext k
    exact I.next_blk s_f i k.1 k.2
  · intro s_f hs
    obtain ⟨h1, h2⟩ := okState_split I.hg hs
    exact ⟨h1, fun k => h2 k.1 k.2⟩
  · rintro ⟨t, ks⟩ ⟨ht, hks⟩
    let ks' : Nat → FState := fun k => if h : k < m.insts.size then ks ⟨k, h⟩ else default
    have hks' : ∀ k, k < m.insts.size → (cfs[k]!).okState (ks' k) = true := by
      intro k hk
      simp only [ks', hk, dite_true]
      exact hks ⟨k, hk⟩
    refine ⟨catSt m t ks', okState_cat I.hg t ks' ht hks', ?_⟩
    refine Prod.ext (parentSt_cat t ks' ht) ?_
    funext k
    show blkSt m cfs (catSt m t ks') k.1 = ks k
    rw [blkSt_cat t ks' ht hks' k.1 k.2]
    simp only [ks', k.2, dite_true]

end

end VB
