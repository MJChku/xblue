# VB: proof plan and migration plan

## Status of the theory

Proved (no `sorry`, no axioms beyond Lean's standard ones; `bv_decide` in one
example):

| Theorem | File |
|---|---|
| `Mealy.Equiv.refl`, `.symm`, `.trans` (Equiv is an equivalence relation) | `Mealy.lean` |
| `Mealy.Bisim.run`, `Bisim.outs`, `Equiv.traces` (bisimilar ⇒ equal output traces) | `Mealy.lean` |
| `Mealy.run_append`, `run_concat`, `outs_length`, `outs_append`, `outs_getLast` | `Mealy.lean` |
| `Mealy.Equiv.of_map` (functional bisimulation), `Equiv.sameState` | `Mealy.lean` |
| `Module.den_congr` — **hierarchy congruence** (equivalent instances ⇒ equivalent parent) | `Theory.lean` |
| `Module.flatDen_equiv_den` (leaf module: flat = hierarchical denotation) | `Theory.lean` |
| `Module.equiv_of_evalComb`, `Module.evalComb_congr` (sameState via item-wise equality) | `Theory.lean` |
| `addComm_equiv` (a combinational identity closed by `bv_decide`) | `Theory.lean` |
| `Module.step_out`, `step_next`, `simulate_eq` (simulator = semantics) | `Sim.lean` |

### Proof packages: status and statement changes (branch `vb-proofs`)

Proved in `VB/Proof/` (no `sorry`/axioms): **P1** `WellShaped`, **P2**
`SchedPerm` (with `Kahn`), **P3** `SchedTopo`, **P4** `EvalReads`, **P5**
`SchedIndep`, **P6** `OutDeps`, **P8** `DesignCongr`, **P9** `ElabWidths`, and
**P7** (flattening soundness, `FlatRename` ... `FlatSound`; **done**, see "P7
status" below).

The statements below were checked while proving them. Where one was false or
ill-typed it was repaired minimally; the repairs, with counterexamples:

* **Code made provable (same behaviour).** `schedule`, `outDeps`, `bitsOf`
  and `Module.start` used `while`/`for` loops (`while` is `partial`, opaque to
  proofs); they are now pure folds / fuel-bounded recursion (`kahnLoop`,
  `depItem`, ...). On all 1734 module variants (every module of the reference core of `VB/README.md`,
  and its comb items reversed) the new `schedule`, `outDeps` and `start`
  agree with the old ones; `vb flatcheck` still agrees.
  `Module.startBase` factors out the initial environment.
* **P2/P3, `schedule` now sizes its writer table by `writerBound`.** Old
  code ignored writes to variables `>= vars.size`, so for a module whose items
  write and read variable 5 with `vars = #[]` no dependency edge existed and
  `schedule_topo` was false. Elaborated modules never do this, so the output
  is unchanged. `Function.Bijective` is not in core Lean; `VB.Bijective`
  (`Injective /\ Surjective`, Mathlib's definition) is used.
* **P4.** `kd` was unbound in the statement (added as an argument).
  `combStep_frame` and `combStep_congr` are false for a `proc ws body` whose
  `body.writes` is not inside `ws` (`proc [] (x = e)` changes `x` though
  `writes = []`): hypothesis `CombItem.WF` (the elaborator builds
  `ws = body.writes.eraseDups`). `combStep_congr` as stated is also false:
  a partial write `x[3:0] = e` depends on the old value of `x`, which is not in
  `readsWith`; and `Val.insert` keeps the old width. The hypothesis now covers
  `readsWith ++ writes`. The refined `combStep_congr'` (reads agree, written
  variables have equal widths, the one variable looked at has equal old
  values) is what P6 uses.
* **P5.** Needs `hwf : forall it in m.comb, it.WF` (same reason). `Topo`,
  `PermOf`, `SingleWriter` are defined in `SchedIndep.lean`; `KoutRespects`
  in `EvalReads.lean`.
* **P6.** Needs `hwf` too. The proof does not use `Topo`: the per-item
  invariant ("a variable's value depends only on the inputs in its bit set")
  holds for every order. (`ht` is kept in the statement.)
* **P8.** False as stated for two reasons. (1) `m` with `m.name = c.name`
  but `m /= c`: take `d = d' = {c}`, `c' = c`, and `m` a different module
  with c's name; then `d.den n m` is not equivalent to `d.den n c`. (2) `d`
  must define `c`: with `d` empty, `c' = c`, `d' = {c}` and `m` instantiating
  `c`, `d.den` sees an empty machine, `d'.den` sees `c`. Fixed by the
  hypotheses `d.find? c.name = some c` and `m.name = c.name -> m = c`.
* **P9.** `sdiv_spec` read `% 2^w`, false for negative quotients (`w = 4`,
  `a = -3`, `b = 2`: quotient `-1`, `-1 % 16 = 15`); it is
  `Int.bmod _ (2^w)`. `srem_spec` was added.

### P7 status: proved

`VB.flatten_sound (d : Design) (n : Nat) (m f : Module) (hwf : d.WF n m)
(h : flatten d n m = .ok f) : Mealy.Equiv f.flatDen (d.den n m)` in
`VB/Proof/FlatSound.lean` (axioms: propext, Classical.choice, Quot.sound).
`Design.WF` is the extended predicate of `FlatWF.lean` (not the one sketched
under P7 below), with exactly the hypotheses the counterexamples force:
reference ranges (`RefsOK`), distinct unwritten child inputs (`InputsOK`),
`CombItem.WF`, `SingleWriter`, `Topo` with the children's summaries,
`outDeps` consistency, in-range instance-output items whose targets are not
read by the output's own dependency actuals, and the recursive child
conditions. The proof is organised as

| file | content |
|---|---|
| `FlatClosed`, `FlatShape`, `FlatBlocks`, `FlatWF` | shape and well-formedness of `inlineMod` (SingleWriter, FlatOK, ranges) |
| `Solve` | solutions of SingleWriter+Topo item lists are unique (`sol_unique`, `sol_eval`) |
| `FlatStart`, `FlatComb` | start environments; embedded environment `embOf` (parent followed by the children's) |
| `FlatSol` | `RunOK.cycleEnv_eq`: the flat module's environment is `embOf` (via uniqueness; one proof per item family: parent items, input drivers, renamed child items) |
| `FlatSeq` | clocked blocks: `RunOK.seq_all` (frames of `Stmt.exec` on the pending state, folds through a renaming) |
| `FlatState` | `parentSt`/`blkSt`/`catSt`, `okState` splits and concatenates |
| `FlatInline` | `InlineOK.equiv`: one-level inlining, `Equiv.of_map` with `s_f ↦ (parentSt, blkSt)` |
| `FlatSound` | `flatten_succ_ok`, `FlatPost`, `flatten_post` (induction on fuel, carrying FlatOK, ports and the output-dependency summaries of the children), `flatten_sound` |

Findings while proving (no statement was false beyond the earlier list):
`Equiv.of_map` needs the output/next equalities for *all* flat states, not
only `okState` ones, so the induction also carries `MResp f.flatDen m.outDeps`
(output `j` depends only on the inputs in `m.outDeps[j]`, in every state);
this is what lets the parent's `Topo` with `Design.kidDeps` (the original
module's summaries, not the flat child's own) justify `kidIns` at the final
environment. Widths of actuals are never used (`zext` semantics on both
sides), only `ins.size = inputs.size`.

### V3, V5, wfCheck (migration support)

* `VB/Proof/Ports.lean`: `Mealy.pre/post`, `Equiv.pre/post`, `reindex`,
  `PortEquiv` (+ `congr_left/right`, `trans`), `Module.portsMatch` (ports matched
  by name and width, extra inputs/outputs dropped) with `portsMatch_sound`,
  `Module.PortsEquiv`; `EquivAfter r M N` with `refl/symm/trans/append/outs/nil`
  and `Equiv.toAfter`.
* `VB/Proof/WfCheck.lean`: `Design.wfCheck` with `wfCheck_sound`; linear-time
  writer-table check for SingleWriter+Topo. `vb wfcheck [--depth N] [--top T] FILE...`.
  On the 272 elaborating BOOM tops (depth 64): 272 pass. The other 83 modules do not
  elaborate (`unknown module 'plusarg_reader'`), unrelated to WF. Depth 0/1 fail as
  expected (instances below the bound; stale outDeps).

### P7: what was missing (history)

`flatten` is `partial` (opaque), so the statement cannot even be unfolded:
first make it a structural recursion on `fuel` (the instance loop becomes a
`List.foldlM` in `Except`). Then the statement of `flatten_sound` needs more
well-formedness than `Design.WF` has; each omission has a counterexample:

* variable and memory references (items, clocked blocks, ports) must be
  `< vars.size` / `< mems.size`: a child's out-of-range write is a no-op in
  `Design.den` but, after renaming by `+vo`, writes another variable;
* `outDeps` consistency at depth 0 (`m.outDeps = outDeps m (fun _ _ => #[])`),
  else the parent's `kd` is unsound for that child;
* a child's comb items do not write its input variables and its inputs are
  distinct: otherwise the flat module has two writers (the driver and the
  item) and `SingleWriter` fails, and the order is not determined;
* states: `okState` is not preserved when a register has an initializer, so
  the bisimulation must range over shape-correct states, not `okState` ones.

Suggested architecture (checked on paper): (i) one-level inlining theorem
`Equiv (inline1 m cs).flatDen (m.den fun k => (cs k).flatDen)` for
instance-free children `cs k`, with relation `s_f = combine s ts` (a
function, so `Equiv.of_map` applies); (ii) `flatten_sound` by induction on `n`
from (i), the induction hypothesis and `Module.den_congr`; (iii) facts about
`flatten` outputs carried by the induction (instance-free, `SingleWriter`,
`Topo` from P3, range-well-formed). For (i) the combinational part is best
proved by *uniqueness of solutions* rather than an explicit reference order:
in a `SingleWriter`+`Topo` item list the result of evaluation is the unique
environment in which every written variable equals its item evaluated on that
environment (with its own written variables reset to the initial values); the
hierarchical result, with child blocks taken from the children's flat
evaluation, is such an environment (P6 justifies `kidIns` at the final
environment). P7a (renaming through `VCorr`/`MCorr`) is the basis for the
block-wise reading of the flat environment; the clocked blocks then follow
from `Stmt.exec_rename` plus a frame lemma for writes outside the block.

Planned below, as proof packages. Each package lists the
exact statement, the definitions it may add (definitions are allowed;
`sorry`/`axiom`/`native_decide` are not), and a proof plan. Packages are
ordered by dependency; P1–P4 are independent of each other.

Conventions: put each package in its own file `VB/Proof/<Name>.lean`
importing `VB.Theory` (and earlier packages), `autoImplicit false`; build
with `timeout 600 lake build VB.Proof.<Name>`.

---

### P1 `WellShaped`: environments keep their shape

Definitions to add:

```lean
def Module.envOK (m : Module) (ρ : Env) : Prop :=
  ρ.size = m.vars.size ∧ ∀ i (h : i < ρ.size), (ρ[i]).w = (m.vars[i]!).width
def Module.memsOK (m : Module) (μ : Mems) : Prop :=
  μ.size = m.mems.size ∧ ∀ k (h : k < μ.size),
    (μ[k]).size = (m.mems[k]!).depth ∧ ∀ v ∈ μ[k], v.w = (m.mems[k]!).width
```

Statements:

```lean
theorem Val.insert_w {v : Nat} (old : Val) (lo : Nat) (x : BitVec v) : (old.insert lo x).w = old.w
theorem Loc.writeEnv_envOK (m : Module) {w : Nat} (x : BitVec w) (l : Loc) (ρ : Env) :
    m.envOK ρ → m.envOK (l.writeEnv x ρ)
theorem Stmt.exec_envOK (m : Module) (μ : Mems) (s : Stmt) (cur : Env) (pend : Env × Mems) :
    m.envOK cur → m.envOK pend.1 → m.memsOK pend.2 →
    m.envOK (s.exec μ cur pend).1 ∧ m.envOK (s.exec μ cur pend).2.1 ∧ m.memsOK (s.exec μ cur pend).2.2
theorem Module.start_envOK (m : Module) (s : FState) (i : Array Val) : m.envOK (m.start s i)
theorem Module.evalComb_envOK (m : Module) μ kout ρ : m.envOK ρ → m.envOK (m.evalComb μ kout ρ)
theorem Module.okState_next (m : Module) (s : FState) (i : Array Val) :
    m.okState s = true → (∀ d ∈ m.vars, d.init = none) → m.okState (m.flatDen.next s i) = true
```

Plan: `Array.size_modify`, `Array.getElem_modify`; induction on `Stmt`;
`Array.foldl` induction (`Array.foldl_induction`) for `evalComb`/`seqNext`;
`Array.size_mapIdx`. `Val.get_self : v.get v.w = v.bv` is the key rewrite.

### P2 `SchedPerm`: the schedule is a permutation

```lean
theorem schedule_perm (m : Module) (kd : Nat → Nat → Array Nat) (c : Array CombItem) :
    schedule m kd = .ok c → c.size = m.comb.size ∧
      ∃ σ : Fin c.size → Fin m.comb.size, Function.Bijective σ ∧ ∀ i, c[i] = m.comb[σ i]
```

Plan: `CombItem` has no `DecidableEq`; state it on indices. Refactor
`schedule` (same result) into a pure function returning the index order
`Array Nat` (Kahn loop as `Nat`-fuelled recursion), prove that the order is
a duplicate-free list of `[0, n)` with length `n` when no error is raised
(each index is pushed exactly when its in-degree reaches 0; in-degrees only
decrease). Then map. Moderate: ~300 lines.

### P3 `SchedTopo`: the schedule is topological

```lean
def CombItem.dependsOn (m : Module) (kd : Nat → Nat → Array Nat) (a b : CombItem) : Prop :=
  ∃ x, x ∈ a.readsWith m kd ∧ x ∈ b.writes
theorem schedule_topo (m : Module) kd (c : Array CombItem) :
    schedule m kd = .ok c → ∀ i j (hi : i < c.size) (hj : j < c.size), i ≠ j →
      c[i].dependsOn m kd c[j] → j < i
```

Plan: same refactor as P2; the invariant "an index is emitted only after all
its predecessors" follows from in-degree = number of un-emitted
predecessors.

### P4 `EvalReads`: evaluation depends only on what is read

```lean
theorem Expr.eval_congr {w : Nat} (e : Expr w) (ρ ρ' : Env) (μ : Mems) :
    (∀ x ∈ e.reads, ρ.getD x default = ρ'.getD x default) → e.eval ρ μ = e.eval ρ' μ
theorem Module.combStep_frame (m : Module) μ kout (it : CombItem) (ρ : Env) (x : VarId) :
    x ∉ it.writes → (m.combStep μ kout ρ it).getD x default = ρ.getD x default
theorem Module.combStep_congr (m : Module) μ kout (it : CombItem) (ρ ρ' : Env) :
    -- for instOut items, kout k must ignore inputs outside kd k j
    (∀ k j (a b : Array Val), (∀ i ∈ kd k j, a.getD i default = b.getD i default) →
        (kout k a).getD j default = (kout k b).getD j default) →
    (∀ x ∈ it.readsWith m kd, ρ.getD x default = ρ'.getD x default) →
    ∀ x ∈ it.writes, (m.combStep μ kout ρ it).getD x default = (m.combStep μ kout ρ' it).getD x default
```

Plan: induction on `Expr`; `Array.getD_modify`. For `proc`, the block-local
reads of its own targets are after a reset, so first prove an `exec` frame
lemma for `Stmt` (writes only `Stmt.writes`). Needs P1-style width facts only
for `Val.insert`; state the lemmas for arbitrary `Val`s (no shape needed).

### P5 `SchedIndep`: any two topological orders agree

Definitions to add (`Topo` is P3's conclusion, `PermOf` P2's):

```lean
def Topo (m : Module) (kd : Nat → Nat → Array Nat) (c : Array CombItem) : Prop :=
  ∀ i j (hi : i < c.size) (hj : j < c.size), i ≠ j → c[i].dependsOn m kd c[j] → j < i
def PermOf (c c' : Array CombItem) : Prop :=
  c.size = c'.size ∧ ∃ σ : Fin c'.size → Fin c.size, Function.Bijective σ ∧ ∀ i, c'[i] = c[σ i]
def SingleWriter (c : Array CombItem) : Prop :=
  ∀ x i j (hi : i < c.size) (hj : j < c.size), x ∈ c[i].writes → x ∈ c[j].writes → i = j
def KoutRespects (kd : Nat → Nat → Array Nat) (kout : Nat → Array Val → Array Val) : Prop :=
  ∀ k j (a b : Array Val), (∀ i ∈ kd k j, a.getD i default = b.getD i default) →
    (kout k a).getD j default = (kout k b).getD j default
```

```lean
theorem evalComb_perm (m : Module) (c : Array CombItem) (kd : Nat → Nat → Array Nat)
    (kout : Nat → Array Val → Array Val) (μ : Mems) (ρ : Env)
    (hp : PermOf m.comb c) (h₁ : Topo m kd m.comb) (h₂ : Topo m kd c)
    (hw : SingleWriter m.comb) (hk : KoutRespects kd kout) :
    m.evalComb μ kout ρ = ({ m with comb := c } : Module).evalComb μ kout ρ
```

Plan: the standard "commuting independent steps" argument: adjacent items
with no dependency in either direction commute (P4 frame + congr, and
`SingleWriter` for write/write independence); bubble one order into the
other by adjacent transpositions that keep `Topo`. Split into (a) the
adjacent swap lemma, (b) the permutation-by-swaps induction. ~500 lines.
(Elaborated firtool and CcNoc modules are `SingleWriter`: every target is a
whole variable written by one item; `vb elab` can check it.)

### P6 `OutDeps`: dependency summaries are sound

```lean
theorem outDeps_sound (m : Module) (kd : Nat → Nat → Array Nat) (kout : Nat → Array Val → Array Val)
    (ht : Topo m kd m.comb) (hk : KoutRespects kd kout) (s : FState) (i i' : Array Val) (j : Nat)
    (hi : ∀ p ∈ (outDeps m kd).getD j #[], i.getD p default = i'.getD p default) :
    (m.readOuts (m.cycleEnv kout s i)).getD j default = (m.readOuts (m.cycleEnv kout s i')).getD j default
```

(`Topo`, `KoutRespects` as defined in P5; P6 only needs the definitions.)

Plan: invariant along the fold: for every variable `x`, its value depends
only on the inputs in the bit set `dep[x]` (P4 per item, `bitsOf` correctness
lemma `p ∈ bitsOf n ↔ n.testBit p`). This is what justifies evaluating an
instance output before all of the instance's inputs are computed.

### P7 `Flatten`: flattening soundness

```lean
/-- Well-formed to depth `n`: every instance names a module of the design
    whose port widths match the instance's actuals and targets, every
    module's items are `SingleWriter` and `Topo` with the child summaries,
    whose `outDeps` are `outDeps` of its children's summaries, and the
    hierarchy below `m` has depth less than `n`. -/
def Design.WF (d : Design) : Nat → Module → Prop
  | 0, m => m.insts.size = 0 ∧ SingleWriter m.comb ∧ Topo m (fun _ _ => #[]) m.comb
  | n + 1, m =>
      let kd := fun k j => ((m.insts[k]? >>= fun i => d.find? i.module).map
        (fun c => c.outDeps.getD j #[])).getD #[]
      SingleWriter m.comb ∧ Topo m kd m.comb ∧ m.outDeps = outDeps m kd ∧
      ∀ k (hk : k < m.insts.size), ∃ c, d.find? (m.insts[k]).module = some c ∧
        (m.insts[k]).ins.size = c.inputs.size ∧ (m.insts[k]).outs.size = c.outputs.size ∧
        (∀ i (hi : i < c.inputs.size), ((m.insts[k]).ins[i]!).w = (c.vars[c.inputs[i]]!).width) ∧
        d.WF n c
theorem flatten_sound (d : Design) (n : Nat) (m f : Module) :
    d.WF n m → flatten d n m = .ok f → Mealy.Equiv f.flatDen (d.den n m)
```

Plan: induction on `n`. State relation: the flat state restricted to the
parent's variables is the parent's flat state, and restricted to instance
`k`'s renamed block is (recursively) related to instance `k`'s state.
Steps: (a) renaming lemmas: `Expr.eval (rename fv fm) ρ μ = Expr.eval ρ∘fv μ∘fm`
for injective offset maps; same for `Stmt.exec`, `combStep`; (b) the flat
comb evaluation equals, on the parent's variables, the hierarchical one: use
P5 to reorder the flat items into "parent items with each `instOut k j`
replaced by [child k's items needed for output j]" — that order is
topological by P6; (c) `seqNext` of concatenated blocks splits over disjoint
variable ranges; (d) `restrict` commutes with the split. Split into P7a
(renaming, ~200 lines), P7b (`seqNext` splitting, ~150), P7c (comb
reordering via P5/P6, ~400), P7d (assembly, ~200). Until proved, `vb
flatcheck` co-simulates `Design.den` against `flatten` (all selected
modules agree).

### P8 `DesignCongr`: congruence at design level

```lean
/-- `d'` is `d` with module `c` replaced by `c'` (same name and ports). -/
theorem Design.den_replace (d d' : Design) (c c' : Module) (n : Nat)
    (hrep : ∀ name, d'.find? name = if name = c.name then some c' else d.find? name)
    (hc : ∀ k ≤ n, Mealy.Equiv (d.den k c) (d'.den k c')) :
    ∀ m, Mealy.Equiv (d.den n m) (d'.den n (if m.name = c.name then c' else m))
```

Plan: induction on `n` using `Module.den_congr`; the `match` on
`d.find?` in `Design.den` is handled by `split` on `d.find? …` with `hrep`.
Short (~100 lines). Together with P7 this gives "equivalent submodules ⇒
equivalent flattened parents".

### P9 `ElabWidths`: elaboration agrees with IEEE on a reference evaluator

A full proof of the elaborator is out of scope (it is `partial`); instead,
specify the §11.6–11.8 rules as a small reference evaluator on `Int`s and
prove the AST constructors used by `Elab` agree with it:

```lean
theorem ext_zext {v : Nat} (e : Expr v) (w : Nat) (ρ μ) : v ≤ w →
    (Elab.ext e w false).eval ρ μ = (e.eval ρ μ).setWidth w
theorem ext_sext {v : Nat} (e : Expr v) (w : Nat) (ρ μ) : v ≤ w →
    ((Elab.ext e w true).eval ρ μ).toInt = (e.eval ρ μ).toInt
theorem sdiv_spec {w : Nat} (a b : BitVec w) : b ≠ 0 → (BinOp.sdiv.eval a b).toInt = (a.toInt.tdiv b.toInt) % 2^w … 
```

Plan: `BitVec.toInt_signExtend`, `BitVec.setWidth` lemmas; small.

### Not planned as proofs

* `parse (emit m)` round trip: the parser is `partial`; checked by
  `vb roundtrip` on every reference-core and CcNoc module.
* VB = IEEE event semantics for synthesizable designs: a meta-argument
  (README), validated against Verilator.

---

## Phase 2: XBlue on VB (done for the first release)

XBlue keeps its own expression type (`XBlue.Expr`: typed variables, total
renaming, packed-array reads, `dynUpdate`) with its own operator names
(`XBlue.BinOp`, `XBlue.CmpOp`), whose meaning is `VB.Ops`'s. Lowering
translates expressions with `XBlue.Expr.toVB` (`eval_toVB` proved) and
produces a `VB.Module` (`XBlue.Lower.lower`): registers are state variables
of one clocked block, arrays are VB memories, every scheduled value is one
combinational `assign`. Emission prints that module with `VB.Module.toSV`
(`XBlue/Emit.lean`). The lowering theorems still to prove are packages
L2–L5, E1, P1 and O1–O2 of `docs/proof-todo.md`.
