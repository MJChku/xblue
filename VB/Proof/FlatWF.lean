import VB.Proof.FlatBlocks
import VB.Proof.FlatRename
import VB.Flatten

/-!
# Well-formedness for flattening (P7)

The conditions under which `flatten` is sound. `Design.WF` of `VB/PLAN.md`
is extended by range conditions (every variable and memory an item mentions
exists), by conditions on the ports of the modules used as children (inputs
distinct and never written by the module itself), by well-formedness of
procedural blocks, by bounds on instance output items, and by "an instance
output does not combinationally feed its own actuals".
-/

namespace VB

/-- Every variable and memory the module mentions exists. -/
def Module.RefsOK (m : Module) : Prop :=
  (∀ it ∈ m.comb, (∀ x ∈ it.vars, x < m.vars.size) ∧ ∀ a ∈ it.memRefs, a < m.mems.size) ∧
  (∀ b ∈ m.seq, (∀ x ∈ b.body.reads ++ b.body.writes, x < m.vars.size) ∧
      (∀ a ∈ b.body.mems, a < m.mems.size) ∧ ∀ a ∈ b.body.memWrites, a < m.mems.size) ∧
  (∀ x ∈ m.inputs, x < m.vars.size) ∧ (∀ x ∈ m.outputs, x < m.vars.size) ∧
  (∀ inst ∈ m.insts, ∀ a ∈ inst.ins,
    (∀ x ∈ a.e.reads, x < m.vars.size) ∧ ∀ q ∈ a.e.mems, q < m.mems.size)

/-- Inputs are distinct and not written by the module's own items. -/
def Module.InputsOK (m : Module) : Prop :=
  m.inputs.toList.Nodup ∧ ∀ it ∈ m.comb, ∀ x ∈ it.writes, x ∉ m.inputs

/-- A module usable as an inlined child. -/
def Module.FlatOK (f : Module) : Prop :=
  f.RefsOK ∧ f.InputsOK ∧ (∀ it ∈ f.comb, it.WF) ∧ SingleWriter f.comb ∧
    Topo f (fun _ _ => #[]) f.comb

/-- The dependency summaries of `m`'s instances, read from the modules of `d`. -/
def Design.kidDeps (d : Design) (m : Module) : Nat → Nat → Array Nat :=
  fun k j => ((m.insts[k]? >>= fun i => d.find? i.module).map
    (fun c => c.outDeps.getD j #[])).getD #[]

/-- Well-formed to depth `n`. -/
def Design.WF (d : Design) : Nat → Module → Prop
  | 0, m => m.insts.size = 0 ∧ m.FlatOK ∧ m.outDeps = outDeps m (fun _ _ => #[])
  | n + 1, m =>
      m.RefsOK ∧ m.InputsOK ∧ (∀ it ∈ m.comb, it.WF) ∧ SingleWriter m.comb ∧
      Topo m (d.kidDeps m) m.comb ∧ m.outDeps = outDeps m (d.kidDeps m) ∧
      (∀ k j lv, CombItem.instOut k j lv ∈ m.comb →
        (∃ c, d.find? (m.insts[k]!).module = some c ∧ k < m.insts.size ∧ j < c.outputs.size) ∧
        ∀ x ∈ lv.target.toList, x ∉ m.instReads (d.kidDeps m) k j) ∧
      ∀ k (hk : k < m.insts.size), ∃ c, d.find? (m.insts[k]).module = some c ∧
        (m.insts[k]).ins.size = c.inputs.size ∧ (m.insts[k]).outs.size = c.outputs.size ∧
        (∀ i (hi : i < c.inputs.size), ((m.insts[k]).ins[i]!).w = (c.vars[c.inputs[i]]!).width) ∧
        d.WF n c

/-! ### Renaming and the item vocabulary -/

theorem opt_toList_map (o : Option Nat) (f : Nat → Nat) : (o.map f).toList = o.toList.map f := by
  cases o <;> rfl

theorem Expr.reads_rename {w : Nat} (fv : VarId → VarId) (fm : MemId → MemId) (e : Expr w) :
    (e.rename fv fm).reads = e.reads.map fv := by
  induction e <;> simp [Expr.rename, Expr.reads, *]

theorem Expr.mems_rename {w : Nat} (fv : VarId → VarId) (fm : MemId → MemId) (e : Expr w) :
    (e.rename fv fm).mems = e.mems.map fm := by
  induction e <;> simp [Expr.rename, Expr.mems, *]

theorem LVal.reads_rename (fv : VarId → VarId) (fm : MemId → MemId) (lv : LVal) :
    (lv.rename fv fm).reads = lv.reads.map fv := by
  cases lv <;> simp [LVal.rename, LVal.reads, Expr.reads_rename]

theorem LVal.target_rename (fv : VarId → VarId) (fm : MemId → MemId) (lv : LVal) :
    (lv.rename fv fm).target = lv.target.map fv := by
  cases lv <;> simp [LVal.rename, LVal.target, opt_toList_map]

theorem LVal.mems_rename (fv : VarId → VarId) (fm : MemId → MemId) (lv : LVal) :
    (lv.rename fv fm).mems = lv.mems.map fm := by
  cases lv <;> simp [LVal.rename, LVal.mems, Expr.mems_rename]

theorem LVal.memTarget_rename (fv : VarId → VarId) (fm : MemId → MemId) (lv : LVal) :
    (lv.rename fv fm).memTarget = lv.memTarget.map fm := by
  cases lv <;> simp [LVal.rename, LVal.memTarget]

theorem Stmt.reads_rename (fv : VarId → VarId) (fm : MemId → MemId) (s : Stmt) :
    (s.rename fv fm).reads = s.reads.map fv := by
  induction s <;> simp [Stmt.rename, Stmt.reads, LVal.reads_rename, Expr.reads_rename, *]

theorem Stmt.writes_rename (fv : VarId → VarId) (fm : MemId → MemId) (s : Stmt) :
    (s.rename fv fm).writes = s.writes.map fv := by
  induction s <;> simp [Stmt.rename, Stmt.writes, LVal.target_rename, opt_toList_map, *]

theorem Stmt.mems_rename (fv : VarId → VarId) (fm : MemId → MemId) (s : Stmt) :
    (s.rename fv fm).mems = s.mems.map fm := by
  induction s <;> simp [Stmt.rename, Stmt.mems, LVal.mems_rename, Expr.mems_rename, *]

theorem Stmt.memWrites_rename (fv : VarId → VarId) (fm : MemId → MemId) (s : Stmt) :
    (s.rename fv fm).memWrites = s.memWrites.map fm := by
  induction s <;> simp [Stmt.rename, Stmt.memWrites, LVal.memTarget_rename, *]

theorem CombItem.writes_rename (fv : VarId → VarId) (fm : MemId → MemId) (it : CombItem) :
    (it.rename fv fm).writes = it.writes.map fv := by
  cases it <;> simp [CombItem.rename, CombItem.writes, LVal.target_rename, opt_toList_map]

theorem CombItem.vars_rename (fv : VarId → VarId) (fm : MemId → MemId) (it : CombItem) :
    (it.rename fv fm).vars = it.vars.map fv := by
  cases it <;> simp [CombItem.rename, CombItem.vars, LVal.reads_rename, LVal.target_rename,
    Expr.reads_rename, Stmt.reads_rename, Stmt.writes_rename, opt_toList_map]

theorem CombItem.memRefs_rename (fv : VarId → VarId) (fm : MemId → MemId) (it : CombItem) :
    (it.rename fv fm).memRefs = it.memRefs.map fm := by
  cases it <;> simp [CombItem.rename, CombItem.memRefs, LVal.mems_rename, Expr.mems_rename,
    Stmt.mems_rename]

theorem CombItem.WF_rename (fv : VarId → VarId) (fm : MemId → MemId) (it : CombItem)
    (h : it.WF) : (it.rename fv fm).WF := by
  cases it with
  | assign _ _ => trivial
  | instOut _ _ _ => trivial
  | proc ws body =>
      simp only [CombItem.rename, CombItem.WF, Stmt.writes_rename] at h ⊢
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      exact List.mem_map.mpr ⟨y, h y hy, rfl⟩

theorem zextTo_reads {v : Nat} (e : Expr v) (w : Nat) : (zextTo e w).reads = e.reads := by
  unfold zextTo; split
  · rename_i h; subst h; rfl
  · rfl

theorem zextTo_mems {v : Nat} (e : Expr v) (w : Nat) : (zextTo e w).mems = e.mems := by
  unfold zextTo; split
  · rename_i h; subst h; rfl
  · rfl

/-! ### Single writers as pairwise disjointness -/

def Disj (a b : List VarId) : Prop := ∀ x ∈ a, x ∉ b

/-- `SingleWriter` for a list of items. -/
def SWl (l : List CombItem) : Prop := (l.map CombItem.writes).Pairwise Disj

theorem SW_iff (c : Array CombItem) : SingleWriter c ↔ SWl c.toList := by
  unfold SingleWriter SWl
  rw [List.pairwise_iff_getElem]
  constructor
  · intro h i j hi hj hij x hx hx'
    simp only [List.getElem_map, Array.getElem_toList] at hx hx'
    have := h x i j (by simpa using hi) (by simpa using hj) hx hx'
    omega
  · intro h x i j hi hj hx hx'
    by_cases hij : i < j
    · exact (h i j (by simpa using hi) (by simpa using hj) hij x (by simpa using hx) (by simpa using hx')).elim
    · by_cases hji : j < i
      · exact (h j i (by simpa using hj) (by simpa using hi) hji x (by simpa using hx') (by simpa using hx)).elim
      · omega

theorem SWl_append {a b : List CombItem} :
    SWl (a ++ b) ↔ SWl a ∧ SWl b ∧ ∀ x ∈ a, ∀ y ∈ b, Disj x.writes y.writes := by
  unfold SWl
  rw [List.map_append, List.pairwise_append]
  simp only [List.mem_map]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun x hx y hy => h3 _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, ?_⟩
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact h3 x hx y hy

theorem SWl_map_rename (l : List CombItem) (fv : VarId → VarId) (fm : MemId → MemId)
    (hinj : ∀ a b, fv a = fv b → a = b) (h : SWl l) : SWl (l.map (·.rename fv fm)) := by
  unfold SWl at *
  rw [List.map_map]
  have : (CombItem.writes ∘ fun it => it.rename fv fm) = (List.map fv) ∘ CombItem.writes := by
    funext it; simp [CombItem.writes_rename]
  rw [this, ← List.map_map]
  apply List.Pairwise.map _ _ h
  intro a b hab x hx hx'
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨z, hz, hzy⟩ := List.mem_map.mp hx'
  have := hinj _ _ hzy
  subst this
  exact hab _ hy hz

theorem SWl_cat (f : Nat → List CombItem) (lo hi : Nat → Nat) (K : Nat)
    (hblk : ∀ k, k < K → SWl (f k))
    (hrng : ∀ k, k < K → ∀ it ∈ f k, ∀ x ∈ it.writes, lo k ≤ x ∧ x < hi k)
    (hdis : ∀ k k', k < k' → k' < K → hi k ≤ lo k') : SWl (cat f K) := by
  induction K with
  | zero => simp [cat, SWl]
  | succ K ih =>
      rw [cat_succ, SWl_append]
      refine ⟨ih (fun k hk => hblk k (by omega)) (fun k hk => hrng k (by omega))
        (fun k k' h1 h2 => hdis k k' h1 (by omega)), hblk K (by omega), ?_⟩
      intro x hx y hy z hz hz'
      obtain ⟨k, hk, hxk⟩ : ∃ k, k < K ∧ x ∈ f k := by
        unfold cat at hx
        obtain ⟨k, hk, hxk⟩ := List.mem_flatMap.mp hx
        exact ⟨k, List.mem_range.mp hk, hxk⟩
      obtain ⟨h1a, h1b⟩ := hrng k (by omega) x hxk z hz
      obtain ⟨h2a, h2b⟩ := hrng K (by omega) y hy z hz'
      have := hdis k K hk (by omega)
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1b (Nat.le_trans this h2a))

end VB
