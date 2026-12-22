import VB.Proof.FlatInline

/-!
# P7f: soundness of `flatten`

Induction on the fuel. The conclusion carries, besides equivalence with the
hierarchical machine, the facts the parent needs about a flattened child:
no instances, `FlatOK`, the same ports, and the dependency summaries of the
original module still bound its outputs.
-/

namespace VB
open Mealy

theorem mapM_ok_spec {α β ε : Type} (F : α → Except ε β) :
    ∀ (l : List α) (r : List β), l.mapM F = .ok r →
      r.length = l.length ∧ ∀ i (h : i < l.length) (h' : i < r.length), F l[i] = .ok r[i] := by
  intro l
  induction l with
  | nil =>
      intro r h
      simp only [List.mapM_nil, pure, Except.pure] at h
      cases h
      exact ⟨rfl, fun i h _ => absurd h (Nat.not_lt_zero _)⟩
  | cons a l ih =>
      intro r h
      rw [List.mapM_cons] at h
      cases hb : F a with
      | error e => simp [hb, bind, Except.bind] at h
      | ok b =>
          cases hr : l.mapM F with
          | error e => simp [hb, hr, bind, Except.bind] at h
          | ok rs =>
              simp only [hb, hr, bind, Except.bind, pure, Except.pure] at h
              cases h
              obtain ⟨h1, h2⟩ := ih rs hr
              refine ⟨by simp [h1], fun i hi hi' => ?_⟩
              cases i with
              | zero => simpa using hb
              | succ i => simpa using h2 i (by simpa using hi) (by simpa using hi')

/-- What a successful flatten with instances consists of. -/
theorem flatten_succ_ok (d : Design) (n : Nat) (m f : Module) (hne : m.insts.isEmpty = false)
    (h : flatten d (n + 1) m = .ok f) :
    ∃ cfs : List Module, ∃ c : Array CombItem,
      m.insts.toList.mapM (fun inst => match d.find? inst.module with
        | some c => flatten d n c
        | x => throw (toString "flatten: unknown module " ++ toString inst.module)) = .ok cfs ∧
      schedule (inlineMod m cfs.toArray) (fun _ _ => #[]) = .ok c ∧
      f = { ({ inlineMod m cfs.toArray with comb := c } : Module) with
        outDeps := outDeps ({ inlineMod m cfs.toArray with comb := c } : Module) (fun _ _ => #[]) } := by
  unfold flatten at h
  simp only [hne, Bool.false_eq_true, ite_false] at h
  simp only [bind, Except.bind] at h
  split at h
  · rename_i e he; cases h
  · rename_i cfs hm
    split at h
    · cases h
    · rename_i c hs
      refine ⟨cfs, c, hm, hs, ?_⟩
      simp only [pure, Except.pure] at h
      cases h
      rfl

/-! ### Dependency summaries of machines -/

/-- Output `j` of `M` depends, in every state, only on the input ports `deps[j]`. -/
def MResp (M : Machine) (deps : Array (Array Nat)) : Prop :=
  ∀ (s : M.S) (a b : Array Val) (j : Nat),
    (∀ p ∈ deps.getD j #[], a.getD p default = b.getD p default) →
    (M.out s a).getD j default = (M.out s b).getD j default

theorem flat_resp (m : Module) (ht : Topo m kd0 m.comb) (hwf : ∀ it ∈ m.comb, it.WF)
    (hod : m.outDeps = outDeps m kd0) : MResp m.flatDen m.outDeps := by
  intro s a b j h
  rw [hod] at h
  exact outDeps_sound m kd0 kout0 ht KoutRespects.kd0 hwf s a b j h

theorem den_resp (m : Module) (kd : Nat → Nat → Array Nat) (kid : Fin m.insts.size → Machine)
    (ht : Topo m kd m.comb) (hwf : ∀ it ∈ m.comb, it.WF) (hod : m.outDeps = outDeps m kd)
    (hk : ∀ (k : Fin m.insts.size) (t : (kid k).S) (j : Nat) (a b : Array Val),
      (∀ i ∈ kd k.1 j, a.getD i default = b.getD i default) →
      ((kid k).out t a).getD j default = ((kid k).out t b).getD j default) :
    MResp (m.den kid) m.outDeps := by
  intro s a b j h
  rw [hod] at h
  refine outDeps_sound m kd (m.koutOf kid s.2) ht ?_ hwf s.1 a b j h
  intro k j' a' b' h'
  unfold Module.koutOf
  by_cases hk' : k < m.insts.size
  · simp only [hk', dite_true]
    exact hk ⟨k, hk'⟩ _ j' a' b' h'
  · simp only [hk', dite_false]

/-- What flattening `m` (a module of `d`, to depth `n`) into `f` guarantees. -/
def FlatPost (d : Design) (n : Nat) (m f : Module) : Prop :=
  Equiv f.flatDen (d.den n m) ∧ f.insts.size = 0 ∧ f.FlatOK ∧
    f.inputs = m.inputs ∧ f.outputs = m.outputs ∧ MResp f.flatDen m.outDeps

theorem kidDeps_noinst (d : Design) (m : Module) (h : m.insts.size = 0) :
    d.kidDeps m = kd0 := by
  funext k j
  unfold Design.kidDeps
  have : m.insts[k]? = none := Array.getElem?_eq_none (by omega)
  simp [this]

theorem flatten_zero (d : Design) (m f : Module) (hwf : d.WF 0 m) (h : flatten d 0 m = .ok f) :
    FlatPost d 0 m f := by
  obtain ⟨h0, hF, hod⟩ := hwf
  have hemp : m.insts.isEmpty = true := by simpa using h0
  unfold flatten at h
  simp only [hemp, if_true, pure, Except.pure] at h
  cases h
  exact ⟨Equiv.refl _, h0, hF, rfl, rfl, flat_resp m hF.2.2.2.2 hF.2.2.1 hod⟩

theorem flatten_noinst (d : Design) (n : Nat) (m f : Module) (hwf : d.WF (n + 1) m)
    (hemp : m.insts.isEmpty = true) (h : flatten d (n + 1) m = .ok f) : FlatPost d (n + 1) m f := by
  have h0 : m.insts.size = 0 := by simpa using hemp
  obtain ⟨hR, hI, hW, hS, hT, hod, -, -⟩ := hwf
  rw [kidDeps_noinst d m h0] at hT hod
  unfold flatten at h
  simp only [hemp, if_true, pure, Except.pure] at h
  cases h
  have hF : m.FlatOK := ⟨hR, hI, hW, hS, hT⟩
  exact ⟨m.flatDen_equiv_den h0 _, h0, hF, rfl, rfl, flat_resp m hT hW hod⟩

theorem flatten_step (d : Design) (n : Nat) (m f : Module) (hwf : d.WF (n + 1) m)
    (hne : m.insts.isEmpty = false)
    (ih : ∀ c f', d.WF n c → flatten d n c = .ok f' → FlatPost d n c f')
    (h : flatten d (n + 1) m = .ok f) : FlatPost d (n + 1) m f := by
  obtain ⟨cfs, c, hm, hs, rfl⟩ := flatten_succ_ok d n m f hne h
  obtain ⟨hR, hI, hW, hS, hT, hod, hinst, hkids⟩ := hwf
  obtain ⟨hlen, hspec⟩ := mapM_ok_spec _ _ _ hm
  have hl2 : m.insts.toList.length = m.insts.size := Array.length_toList
  have hK : cfs.toArray.size = m.insts.size := by simp [hlen]
  have hP : ∀ k (hk : k < m.insts.size), ∃ cmod, d.find? (m.insts[k]).module = some cmod ∧
      (m.insts[k]).ins.size = cmod.inputs.size ∧ (m.insts[k]).outs.size = cmod.outputs.size ∧
      d.WF n cmod ∧ FlatPost d n cmod (cfs.toArray[k]!) := by
    intro k hk
    obtain ⟨cmod, hfind, hins, houts, hwid, hwfc⟩ := hkids k hk
    have h1 := hspec k (by simpa using hk) (by omega)
    simp only [Array.getElem_toList, hfind] at h1
    refine ⟨cmod, hfind, hins, houts, hwfc, ?_⟩
    have e : cfs.toArray[k]! = cfs[k]'(by omega) := by
      rw [getElem!_pos cfs.toArray k (by omega)]; simp
    rw [e]
    exact ih cmod _ hwfc h1
  have hkd : ∀ k (hk : k < m.insts.size) cmod, d.find? (m.insts[k]).module = some cmod →
      ∀ j, d.kidDeps m k j = cmod.outDeps.getD j #[] := by
    intro k hk cmod hf j
    unfold Design.kidDeps
    rw [Array.getElem?_eq_getElem hk]
    simp [hf]
  have hcf : ∀ k, k < m.insts.size → (cfs.toArray[k]!).FlatOK := by
    intro k hk
    obtain ⟨cmod, -, -, -, -, ⟨-, -, hF, -, -, -⟩⟩ := hP k hk
    exact hF
  have hinst2 : ∀ k j lv, CombItem.instOut k j lv ∈ m.comb →
      (k < m.insts.size ∧ j < (cfs.toArray[k]!).outputs.size) ∧
        ∀ x ∈ lv.target.toList, x ∉ m.instReads (d.kidDeps m) k j := by
    intro k j lv hmem
    obtain ⟨⟨cmod, hf, hk, hj⟩, hnot⟩ := hinst k j lv hmem
    refine ⟨⟨hk, ?_⟩, hnot⟩
    obtain ⟨cmod', hf', -, -, -, ⟨-, -, -, -, hop, -⟩⟩ := hP k hk
    rw [getElem!_pos m.insts k hk] at hf
    have : cmod = cmod' := Option.some.inj (hf.symm.trans hf')
    subst this
    rw [hop]; exact hj
  have hCtx : Ctx m cfs.toArray (d.kidDeps m) :=
    { hK := hK, hm := hR, hmI := hI, hmW := hW, hmS := hS, htopo := hT,
      hinst := hinst2, hcf := hcf,
      hins := by
        intro k hk
        obtain ⟨cmod, -, hins, -, -, ⟨-, -, -, hip, -, -⟩⟩ := hP k hk
        rw [getElem!_pos m.insts k hk, hins, hip] }
  have hres : ∀ k, k < m.insts.size → ∀ (t : FState) (j : Nat) (a b : Array Val),
      (∀ i ∈ d.kidDeps m k j, a.getD i default = b.getD i default) →
      ((cfs.toArray[k]!).readOuts ((cfs.toArray[k]!).cycleEnv kout0 t a)).getD j default =
        ((cfs.toArray[k]!).readOuts ((cfs.toArray[k]!).cycleEnv kout0 t b)).getD j default := by
    intro k hk t j a b hab
    obtain ⟨cmod, hf, -, -, -, ⟨-, -, -, -, -, hr⟩⟩ := hP k hk
    rw [hkd k hk cmod hf j] at hab
    exact hr t a b j hab
  obtain ⟨hcs, σ, hσ, hσc⟩ := schedule_perm _ _ c hs
  have hc1 : ∀ it ∈ c, it ∈ (inlineMod m cfs.toArray).comb := by
    intro it hit
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.mp hit
    have e : c[i] = (inlineMod m cfs.toArray).comb[(σ ⟨i, hi⟩).1]'(σ ⟨i, hi⟩).2 := hσc ⟨i, hi⟩
    rw [e]
    exact Array.getElem_mem _
  have hc2 : ∀ it ∈ (inlineMod m cfs.toArray).comb, it ∈ c := by
    intro it hit
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.mp hit
    obtain ⟨i, hi⟩ := hσ.2 ⟨j, hj⟩
    have e : c[i.1]'i.2 = (inlineMod m cfs.toArray).comb[(σ i).1]'(σ i).2 := hσc i
    have hj' : (σ i).1 = j := congrArg Fin.val hi
    refine Array.mem_iff_getElem.mpr ⟨i.1, i.2, e.trans ?_⟩
    congr 1
  have hFlat := inlineMod_flatOK m cfs.toArray hK hR hI hW hS (fun k j lv hmem => (hinst2 k j lv hmem).1)
    hcf c hs
  have IO : InlineOK m cfs.toArray (d.kidDeps m) ({ inlineMod m cfs.toArray with comb := c } : Module) c :=
    ⟨hCtx, IsInline.mk' m cfs.toArray c, hc1, hc2, hFlat, hres⟩
  refine ⟨?_, rfl, hFlat, rfl, rfl, ?_⟩
  · refine IO.equiv.trans ?_
    refine Module.den_congr m (kidM cfs.toArray m) _ (fun k => ?_)
    obtain ⟨cmod, hf, -, -, -, ⟨he, -⟩⟩ := hP k.1 k.2
    show Equiv (cfs.toArray[k.1]!).flatDen (match d.find? (m.insts[k]).module with
      | some c => d.den n c | none => Mealy.const #[])
    have hf' : d.find? (m.insts[k]).module = some cmod := hf
    rw [hf']
    exact he
  · intro s a b j h
    have hd := den_resp m (d.kidDeps m) (kidM cfs.toArray m) hT hW hod
      (fun k t j a b h => hres k.1 k.2 t j a b h)
    exact (congrArg (fun x : Array Val => x.getD j default) (IO.out_eq s a)).trans
      ((hd (parentSt m s, fun k => blkSt m cfs.toArray s k.1) a b j h).trans
        (congrArg (fun x : Array Val => x.getD j default) (IO.out_eq s b)).symm)

theorem flatten_post (d : Design) :
    ∀ (n : Nat) (m f : Module), d.WF n m → flatten d n m = .ok f → FlatPost d n m f := by
  intro n
  induction n with
  | zero => intro m f hwf h; exact flatten_zero d m f hwf h
  | succ n ih =>
      intro m f hwf h
      cases hne : m.insts.isEmpty with
      | true => exact flatten_noinst d n m f hwf hne h
      | false => exact flatten_step d n m f hwf hne ih h

/-- **Flattening soundness (P7).** -/
theorem flatten_sound (d : Design) (n : Nat) (m f : Module) (hwf : d.WF n m)
    (h : flatten d n m = .ok f) : Mealy.Equiv f.flatDen (d.den n m) :=
  (flatten_post d n m f hwf h).1

end VB
