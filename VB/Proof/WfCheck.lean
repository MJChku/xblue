import VB.Proof.FlatSound

/-!
# `Design.wfCheck`: a computable check of `Design.WF`

`wfCheck_sound : d.wfCheck n m = true → d.WF n m`. The single-writer and
topological-order conditions are checked with a writer table (linear time):
`wr[x]` is the last item writing `x`; every written variable must have its own
item as the last writer, and every read of a written variable must come from the
same or an earlier item.
-/

namespace VB

instance (it : CombItem) : Decidable it.WF := by
  cases it <;> unfold CombItem.WF <;> infer_instance

instance (m : Module) : Decidable m.RefsOK := by unfold Module.RefsOK; infer_instance
instance (m : Module) : Decidable m.InputsOK := by unfold Module.InputsOK; infer_instance

/-- `wr[x]` = the last comb item writing `x`. -/
def Module.writerTable (m : Module) : Array (Option Nat) :=
  (List.range m.comb.size).foldl
    (fun t i => (m.comb[i]!).writes.foldl (fun t x => t.set! x (some i)) t)
    (Array.replicate m.vars.size none)

def Module.chkSWTopo (m : Module) (kd : Nat → Nat → Array Nat) : Bool :=
  let wr := m.writerTable
  (List.range m.comb.size).all fun i =>
    ((m.comb[i]!).writes.all fun x => wr.getD x none == some i) &&
    ((m.comb[i]!).readsWith m kd).all fun x =>
      match wr.getD x none with
      | some j => decide (j ≤ i)
      | none => true

theorem Module.chkSWTopo_sound (m : Module) (kd : Nat → Nat → Array Nat)
    (h : m.chkSWTopo kd = true) : SingleWriter m.comb ∧ Topo m kd m.comb := by
  unfold Module.chkSWTopo at h
  generalize m.writerTable = wr at h
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  have hw : ∀ i (hi : i < m.comb.size), ∀ x ∈ m.comb[i].writes, wr.getD x none = some i := by
    intro i hi x hx
    have := (h i hi).1 x (by rwa [getElem!_pos m.comb i hi])
    exact this
  refine ⟨fun x i j hi hj hxi hxj => ?_, fun i j hi hj hij hdep => ?_⟩
  · have e1 := hw i hi x hxi
    have e2 := hw j hj x hxj
    rw [e1] at e2
    exact Option.some.inj e2
  · obtain ⟨x, hx, hx'⟩ := hdep
    have e2 := hw j hj x hx'
    have := (h i hi).2 x (by rwa [getElem!_pos m.comb i hi])
    rw [e2] at this
    simp only [decide_eq_true_eq] at this
    omega

/-- Instance-output items point at an existing instance output, and their
    target is not among the actuals the output depends on. -/
def Design.chkInstOut (d : Design) (m : Module) (kd : Nat → Nat → Array Nat) : Bool :=
  m.comb.all fun it =>
    match it with
    | .instOut k j lv =>
        (match d.find? (m.insts[k]!).module with
          | some c => decide (k < m.insts.size) && decide (j < c.outputs.size)
          | none => false) &&
        lv.target.toList.all fun x => !(m.instReads kd k j).contains x
    | _ => true

theorem Design.chkInstOut_sound (d : Design) (m : Module) (h : d.chkInstOut m (d.kidDeps m) = true) :
    ∀ k j lv, CombItem.instOut k j lv ∈ m.comb →
      (∃ c, d.find? (m.insts[k]!).module = some c ∧ k < m.insts.size ∧ j < c.outputs.size) ∧
      ∀ x ∈ lv.target.toList, x ∉ m.instReads (d.kidDeps m) k j := by
  intro k j lv hmem
  unfold Design.chkInstOut at h
  rw [Array.all_eq_true_iff_forall_mem] at h
  have := h _ hmem
  simp only [Bool.and_eq_true, List.all_eq_true] at this
  obtain ⟨h1, h2⟩ := this
  refine ⟨?_, fun x hx hx' => ?_⟩
  · revert h1
    cases hf : d.find? (m.insts[k]!).module with
    | none => simp
    | some c =>
        intro h1
        simp only [hf, Bool.and_eq_true, decide_eq_true_eq] at h1
        exact ⟨c, rfl, h1.1, h1.2⟩
  · have := h2 x hx
    simp [hx'] at this

/-- Well-formedness check. -/
def Design.wfCheck (d : Design) : Nat → Module → Bool
  | 0, m =>
      decide (m.insts.size = 0) && decide m.RefsOK && decide m.InputsOK &&
      m.comb.all (fun it => decide it.WF) && m.chkSWTopo kd0 &&
      (m.outDeps == outDeps m kd0)
  | n + 1, m =>
      decide m.RefsOK && decide m.InputsOK && m.comb.all (fun it => decide it.WF) &&
      m.chkSWTopo (d.kidDeps m) && (m.outDeps == outDeps m (d.kidDeps m)) &&
      d.chkInstOut m (d.kidDeps m) &&
      (List.range m.insts.size).all fun k =>
        match d.find? (m.insts[k]!).module with
        | none => false
        | some c =>
            decide ((m.insts[k]!).ins.size = c.inputs.size) &&
            decide ((m.insts[k]!).outs.size = c.outputs.size) &&
            (List.range c.inputs.size).all (fun i =>
              decide (((m.insts[k]!).ins[i]!).w = (c.vars[c.inputs[i]!]!).width)) &&
            d.wfCheck n c

theorem Design.wfCheck_sound (d : Design) :
    ∀ (n : Nat) (m : Module), d.wfCheck n m = true → d.WF n m := by
  intro n
  induction n with
  | zero =>
      intro m h
      simp only [Design.wfCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        Array.all_eq_true_iff_forall_mem] at h
      obtain ⟨⟨⟨⟨⟨h0, hR⟩, hI⟩, hW⟩, hS⟩, hod⟩ := h
      obtain ⟨hsw, htp⟩ := m.chkSWTopo_sound kd0 hS
      exact ⟨h0, ⟨hR, hI, hW, hsw, htp⟩, hod⟩
  | succ n ih =>
      intro m h
      simp only [Design.wfCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
        Array.all_eq_true_iff_forall_mem, List.all_eq_true, List.mem_range] at h
      obtain ⟨⟨⟨⟨⟨⟨hR, hI⟩, hW⟩, hS⟩, hod⟩, hio⟩, hk⟩ := h
      obtain ⟨hsw, htp⟩ := m.chkSWTopo_sound _ hS
      refine ⟨hR, hI, hW, hsw, htp, hod, d.chkInstOut_sound m hio, fun k hk' => ?_⟩
      have h1 := hk k hk'
      rw [getElem!_pos m.insts k hk'] at h1
      revert h1
      cases hf : d.find? (m.insts[k]).module with
      | none => simp
      | some c =>
          intro h1
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h1
          obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h1
          refine ⟨c, rfl, h1, h2, fun i hi => ?_, ih c h4⟩
          have := h3 i hi
          rw [getElem!_pos c.inputs i hi] at this
          exact this

/-! ### Diagnostics (not part of the soundness statement) -/

def Module.chkSW (m : Module) : Bool :=
  let wr := m.writerTable
  (List.range m.comb.size).all fun i => (m.comb[i]!).writes.all fun x => wr.getD x none == some i

/-- Why `wfCheck` fails, one string per violated condition (children prefixed by instance name). -/
def Design.wfReasons (d : Design) : Nat → Module → List String
  | n, m =>
    let kd := if n = 0 then kd0 else d.kidDeps m
    let own :=
      (if n = 0 && m.insts.size != 0 then ["instances below the depth bound"] else []) ++
      (if decide m.RefsOK then [] else ["out-of-range variable/memory reference"]) ++
      (if decide m.InputsOK then [] else ["inputs not distinct or written by the module"]) ++
      (if m.comb.all (fun it => decide it.WF) then [] else ["procedural block writes undeclared variable"]) ++
      (if m.chkSW then [] else ["multiple writers (or write out of range)"]) ++
      (if m.chkSWTopo kd then [] else if m.chkSW then ["items not in dependency order"] else []) ++
      (if m.outDeps == outDeps m kd then [] else ["outDeps stale"]) ++
      (if n = 0 || d.chkInstOut m kd then [] else ["instance output item malformed or target read by its own actuals"])
    match n with
    | 0 => own
    | n + 1 => own ++ (List.range m.insts.size).flatMap fun k =>
        let inst := m.insts[k]!
        match d.find? inst.module with
        | none => [s!"{inst.name}: unknown module {inst.module}"]
        | some c =>
            (if inst.ins.size = c.inputs.size then [] else [s!"{inst.name}: input count"]) ++
            (if inst.outs.size = c.outputs.size then [] else [s!"{inst.name}: output count"]) ++
            (if (List.range c.inputs.size).all (fun i =>
                decide ((inst.ins[i]!).w = (c.vars[c.inputs[i]!]!).width)) then []
              else [s!"{inst.name}: actual width differs from port width"]) ++
            (d.wfReasons n c).map fun r => s!"{inst.name}/{c.name}: {r}"

end VB
