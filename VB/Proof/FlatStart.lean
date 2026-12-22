import VB.Proof.FlatClosed

/-!
# Starting environments and small facts for P7

`Module.start`: values of non-inputs, values of inputs; `rename id` is the
identity; evaluation of `zextTo`; the correspondence between a flat state and
the parent and child states.
-/

namespace VB

theorem getD_set!_ne {α : Type} (a : Array α) (i : Nat) (v : α) (j : Nat) (d : α) (h : i ≠ j) :
    (a.set! i v).getD j d = a.getD j d := by
  by_cases hi : i < a.size
  · rw [Array.getD_set!' _ _ _ _ _ hi, if_neg h]
  · rw [Array.set!_of_ge _ _ _ hi]

theorem startBase_getD (m : Module) (s : FState) (x : Nat) (hx : x < m.vars.size) :
    (m.startBase s).getD x default =
      if (m.vars.getD x default).isState then
        ⟨(m.vars.getD x default).width,
          (s.regs.getD x (Val.zero (m.vars.getD x default).width)).get (m.vars.getD x default).width⟩
      else Val.zero (m.vars.getD x default).width := by
  unfold Module.startBase
  have hr : x < (Array.mapIdx (fun i d => if d.isState = true then
      ({ w := d.width, bv := (s.regs.getD i (Val.zero d.width)).get d.width } : Val)
      else Val.zero d.width) m.vars).size := by simpa using hx
  rw [Array.getD_of_lt' _ _ _ hr, Array.getD_of_lt' _ _ _ hx, Array.getElem_mapIdx]

theorem start_size (m : Module) (s : FState) (inp : Array Val) :
    (m.start s inp).size = m.vars.size := (m.start_envOK s inp).1

theorem start_nonInput (m : Module) (s : FState) (inp : Array Val) (x : Nat)
    (hx : x ∉ m.inputs) : (m.start s inp).getD x default = (m.startBase s).getD x default := by
  unfold Module.start
  apply List.foldl_inv (fun ρ : Env => ρ.getD x default = (m.startBase s).getD x default)
  · rfl
  · intro j hj ρ hρ
    have hne : m.inputs[j]! ≠ x := by
      intro h
      apply hx
      rw [← h, getElem!_pos m.inputs j (List.mem_range.mp hj)]
      exact Array.getElem_mem _
    unfold Module.startStep
    rw [getD_set!_ne _ _ _ _ _ hne, hρ]

theorem startFold (m : Module) (s : FState) (inp : Array Val) (hnd : m.inputs.toList.Nodup)
    (hrng : ∀ x ∈ m.inputs, x < m.vars.size) :
    ∀ t, t ≤ m.inputs.size →
      ((List.range t).foldl (m.startStep inp) (m.startBase s)).size = m.vars.size ∧
      ∀ j (hj : j < t), ((List.range t).foldl (m.startStep inp) (m.startBase s)).getD m.inputs[j]! default =
        ⟨(m.vars.getD m.inputs[j]! default).width,
          (inp.getD j (Val.zero (m.vars.getD m.inputs[j]! default).width)).get
            (m.vars.getD m.inputs[j]! default).width⟩ := by
  intro t
  induction t with
  | zero => intro _; exact ⟨by simp [Module.startBase], fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ t ih =>
      intro ht
      obtain ⟨h1, h2⟩ := ih (by omega)
      rw [List.range_succ, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      generalize (List.range t).foldl (m.startStep inp) (m.startBase s) = ρ at h1 h2
      have htlt : t < m.inputs.size := by omega
      have hx : m.inputs[t]! < m.vars.size :=
        hrng _ (by rw [getElem!_pos _ t htlt]; exact Array.getElem_mem htlt)
      have hρ : m.inputs[t]! < ρ.size := by rw [h1]; exact hx
      refine ⟨by simp [Module.startStep, h1], ?_⟩
      intro j hj
      by_cases hjt : j = t
      · subst hjt
        simp only [Module.startStep]
        rw [Array.getD_set!' _ _ _ _ _ hρ, if_pos rfl]
      · have hjt' : j < t := by omega
        have hne : m.inputs[t]! ≠ m.inputs[j]! := by
          intro h
          have hpw := (List.pairwise_iff_getElem.mp hnd) j t (by simpa using (by omega : j < m.inputs.size))
            (by simpa using htlt) (by omega)
          apply hpw
          rw [getElem!_pos _ t htlt, getElem!_pos _ j (by omega)] at h
          simpa using h.symm
        simp only [Module.startStep]
        rw [getD_set!_ne _ _ _ _ _ hne]
        exact h2 j hjt'

theorem start_input (m : Module) (s : FState) (inp : Array Val) (hnd : m.inputs.toList.Nodup)
    (hrng : ∀ x ∈ m.inputs, x < m.vars.size) (j : Nat) (hj : j < m.inputs.size) :
    (m.start s inp).getD m.inputs[j]! default =
      ⟨(m.vars.getD m.inputs[j]! default).width,
        (inp.getD j (Val.zero (m.vars.getD m.inputs[j]! default).width)).get
          (m.vars.getD m.inputs[j]! default).width⟩ :=
  (startFold m s inp hnd hrng m.inputs.size (Nat.le_refl _)).2 j hj

end VB
