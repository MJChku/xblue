-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Lean
import Std.Tactic.BVDecide
open Lean Elab Tactic Meta

/-!
`corr_cone`: clear every hypothesis outside the goal's cone of influence.

A wire atom is an application with a string-literal argument
(`combEnv body st inp "x" w`, `st "x" w`, `step … "x" w`). Starting from the
atoms of the goal, an equation `l = r` is kept when `l` is a kept atom (it
defines something needed), or when `r` is a single kept atom (an equation
between two atoms, such as a state correspondence); its atoms are then kept,
up to a fixpoint. Hypotheses with no wire atom are kept. Clearing only
weakens the context, so this is sound by construction.
-/

namespace XBlue.Corr

def isWireAtom (e : Expr) : Bool :=
  e.isApp && e.getAppArgs.any fun a => match a with
    | .lit (.strVal _) => true
    | _ => false

/-- The wire atoms of `e`, added to `acc`. Each shared subterm is visited once
    (the first component): the hypotheses of a step proof are DAGs whose tree
    unfolding is far larger than their size. -/
partial def wireAtomsAux (e : Expr) : StateM (Std.HashSet Expr × Std.HashSet Expr) Unit := do
  if (← get).1.contains e then return
  modify fun (v, acc) => (v.insert e, if isWireAtom e then acc.insert e else acc)
  match e with
  | .app f a => wireAtomsAux f; wireAtomsAux a
  | .lam _ t b _ | .forallE _ t b _ => wireAtomsAux t; wireAtomsAux b
  | .letE _ t v b _ => wireAtomsAux t; wireAtomsAux v; wireAtomsAux b
  | .mdata _ b | .proj _ _ b => wireAtomsAux b
  | _ => pure ()

def wireAtoms (e : Expr) (acc : Std.HashSet Expr := {}) : Std.HashSet Expr :=
  ((wireAtomsAux e).run ({}, acc)).2.2

/-- The cone of influence (`corr_cone`), as a worklist instead of a fixpoint
    over every equation: an equation `l = r` is kept when `l` is kept, or `r`
    is a kept wire atom; a fact (`facts`) when any of its atoms is kept; a kept
    one keeps all its atoms. `inCtx` filters the candidates. Returns the kept
    hypotheses (the least fixpoint, so the same set the scan computes). -/
def coneKeep (goalAtoms : Std.HashSet Expr)
    (eqs : Array (FVarId × Expr × Expr × Std.HashSet Expr))
    (facts : Array (FVarId × Std.HashSet Expr)) (inCtx : FVarId → Bool) : Std.HashSet FVarId := Id.run do
  -- atom ↦ the equations and facts it triggers
  let mut trig : Std.HashMap Expr (Array (Bool × Nat)) := {}
  for i in [0:eqs.size] do
    let (h, l, r, _) := eqs[i]!
    unless inCtx h do continue
    trig := trig.alter l fun o => some ((o.getD #[]).push (true, i))
    if isWireAtom r && r != l then trig := trig.alter r fun o => some ((o.getD #[]).push (true, i))
  for i in [0:facts.size] do
    let (h, atoms) := facts[i]!
    unless inCtx h do continue
    for a in atoms do trig := trig.alter a fun o => some ((o.getD #[]).push (false, i))
  let mut keep : Std.HashSet Expr := {}
  let mut work : Array Expr := #[]
  for a in goalAtoms do keep := keep.insert a; work := work.push a
  let mut used : Std.HashSet FVarId := {}
  while h : work.size > 0 do
    let a := work[work.size - 1]
    work := work.pop
    for (isEq, i) in trig.getD a #[] do
      let (h, atoms) := if isEq then (eqs[i]!.1, eqs[i]!.2.2.2) else facts[i]!
      if used.contains h then continue
      used := used.insert h
      for b in atoms do
        unless keep.contains b do keep := keep.insert b; work := work.push b
  return used

/-- `tryClearMany` in one pass. `MVarId.tryClearMany` clears one hypothesis at
    a time, each time scanning every other hypothesis for a dependency and
    allocating a new goal: quadratic in the context, which in a step proof is
    hundreds of equations, for each of hundreds of goals. Here the context is
    scanned once, last to first: a hypothesis of `drop` is removed unless the
    target or a hypothesis that stays mentions it (exactly when `tryClear`, run
    last to first, could not remove it). Sound by construction: only clears. -/
def clearManyFast (g : MVarId) (drop : Array FVarId) : MetaM MVarId := g.withContext do
  if drop.isEmpty then return g
  g.checkNotAssigned `clear
  let dropSet : Std.HashSet FVarId := drop.foldl (·.insert ·) {}
  let lctx ← getLCtx
  let decl ← g.getDecl
  let mut needed : Std.HashSet FVarId := {}
  for f in (collectFVars {} (← instantiateMVars decl.type)).fvarIds do needed := needed.insert f
  let mut gone : Array FVarId := #[]
  for d in lctx.decls.toArray.reverse do
    let some d := d | continue
    if dropSet.contains d.fvarId && !needed.contains d.fvarId then
      gone := gone.push d.fvarId
    else
      let mut st := collectFVars {} (← instantiateMVars d.type)
      if let some v := d.value? then st := collectFVars st (← instantiateMVars v)
      for f in st.fvarIds do needed := needed.insert f
  if gone.isEmpty then return g
  let goneSet : Std.HashSet FVarId := gone.foldl (·.insert ·) {}
  let lctx' := gone.foldl (·.erase ·) lctx
  let insts := (← getLocalInstances).filter fun i => !goneSet.contains i.fvar.fvarId!
  let m ← mkFreshExprMVarAt lctx' insts decl.type .syntheticOpaque (← g.getTag)
  g.assign m
  return m.mvarId!

elab "corr_cone" : tactic => withMainContext do
  let goal ← getMainGoal
  let keep := wireAtoms (← instantiateMVars (← goal.getType))
  let mut eqs : Array (FVarId × Expr × Expr × Std.HashSet Expr) := #[]
  for h in (← getLCtx).getFVarIds do
    let d ← h.getDecl
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if let some (_, l, r) := t.eq? then
      let atoms := wireAtoms t
      unless atoms.isEmpty do eqs := eqs.push (h, l, r, atoms)
  let used := coneKeep keep eqs #[] fun _ => true
  let mut drop := eqs.filterMap fun (h, _, _, _) => if used.contains h then none else some h
  -- other propositions (leftover list facts) are not needed by the solver
  for h in (← getLCtx).getFVarIds do
    let d ← h.getDecl
    if d.isImplementationDetail then continue
    if (← isProp d.type) && (← instantiateMVars d.type).eq?.isNone then drop := drop.push h
  let g ← clearManyFast goal drop
  replaceMainGoal [g]

/-- `corr_cones`: `corr_cone` on every goal at once. The goals of a step
    proof share one context (hundreds of equations); the wire atoms of each
    hypothesis are computed once here instead of once per goal. Each goal
    keeps exactly the hypotheses `corr_cone` would keep (only hypotheses
    present in that goal's context are considered). Sound by construction:
    it only clears hypotheses. -/
elab "corr_cones" : tactic => do
  let goals ← getGoals
  let some g0 := goals.head? | return
  let (eqs, props, facts) ← g0.withContext do
    let mut eqs : Array (FVarId × Expr × Expr × Std.HashSet Expr) := #[]
    let mut props : Array FVarId := #[]
    -- non-equation facts about wires (an invariant's `∨`, `≠`, ...): kept with the cone they touch
    let mut facts : Array (FVarId × Std.HashSet Expr) := #[]
    for h in (← getLCtx).getFVarIds do
      let d ← h.getDecl
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      if let some (_, l, r) := t.eq? then
        let atoms := wireAtoms t
        -- an equation whose sides are not wire atoms (an invariant `x &&& (x - 1) = 0`) is a fact
        if isWireAtom l || isWireAtom r then
          unless atoms.isEmpty do eqs := eqs.push (h, l, r, atoms)
        else if !atoms.isEmpty then facts := facts.push (h, atoms)
      else if ← isProp d.type then
        let atoms := wireAtoms t
        if atoms.isEmpty then props := props.push h else facts := facts.push (h, atoms)
    return (eqs, props, facts)
  let mut out : List MVarId := []
  for goal in goals do
    let g ← goal.withContext do
      let lctx ← getLCtx
      let used := coneKeep (wireAtoms (← instantiateMVars (← goal.getType))) eqs facts lctx.contains
      let mut drop := eqs.filterMap fun (h, _, _, _) =>
        if used.contains h || !lctx.contains h then none else some h
      for (h, _) in facts do
        if !used.contains h && lctx.contains h then drop := drop.push h
      for h in props do
        if lctx.contains h then drop := drop.push h
      clearManyFast goal drop
    out := out ++ [g]
  setGoals out

/-- A wide arithmetic node (`*`, `/`, `%`, signed variants) on non-literal
    bit-vector operands: abstracted like an atom, so the solver never
    bit-blasts it when both circuits compute the same product. -/
def isArithNode (e : Expr) : Bool :=
  (e.isAppOfArity ``HMul.hMul 6 || e.isAppOfArity ``HDiv.hDiv 6 || e.isAppOfArity ``HMod.hMod 6 ||
   e.isAppOfArity ``BitVec.sdiv 3 || e.isAppOfArity ``BitVec.srem 3 || e.isAppOfArity ``BitVec.smod 3) &&
  !(e.getAppArgs.back!.isAppOfArity ``OfNat.ofNat 3 || e.getAppArgs.back!.isAppOfArity ``BitVec.ofNat 2)

partial def arithNodesAux (e : Expr) : StateM (Std.HashSet Expr × Std.HashSet Expr) Unit := do
  if (← get).1.contains e then return
  modify fun (v, acc) => (v.insert e, if isArithNode e then acc.insert e else acc)
  match e with
  | .app f a => arithNodesAux f; arithNodesAux a
  | .lam _ t b _ | .forallE _ t b _ => arithNodesAux t; arithNodesAux b
  | .letE _ t v b _ => arithNodesAux t; arithNodesAux v; arithNodesAux b
  | .mdata _ b | .proj _ _ b => arithNodesAux b
  | _ => pure ()

def arithNodes (e : Expr) (acc : Std.HashSet Expr := {}) : Std.HashSet Expr :=
  ((arithNodesAux e).run ({}, acc)).2.2

/-- An atom up to the spelling of its numerals: each argument that evaluates
    to a natural number (a width) becomes a raw literal. Arithmetic nodes are
    keyed by their operands' keys. -/
partial def atomKey (a : Expr) : MetaM Expr := do
  if isArithNode a || !isWireAtom a then
    return ← Core.transform a (pre := fun x => do
      if x != a && isWireAtom x then return .done (← atomKey x) else return .continue)
  let args ← a.getAppArgs.mapM fun x => do
    if x.isLit then return x
    if (← whnfR (← inferType x)).isConstOf ``Nat then
      if let some n ← evalNat x |>.run then return mkRawNatLit n
    return x
  return mkAppN a.getAppFn args

def abstractAtoms (g : MVarId) (bvs : Array Expr) (nh : Nat) : MetaM MVarId := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  -- atoms equal up to numerals share one variable
  let mut keys : Std.HashMap Expr Nat := {}
  let mut reps : Array Expr := #[]
  let mut idx : Std.HashMap Expr Nat := {}
  for a in bvs do
    let k ← atomKey a
    match keys[k]? with
    | some i => idx := idx.insert a i
    | none => keys := keys.insert k reps.size; idx := idx.insert a reps.size; reps := reps.push a
  let tys ← reps.mapM inferType
  let decls := tys.mapIdx fun i t => ((`w).appendIndexAfter i, fun (_ : Array Expr) => pure t)
  let newTy ← withLocalDeclsD decls fun xs => do
    mkForallFVars xs (ty.replace fun e => idx[e]?.map (xs[·]!))
  -- the new goal lives in the original context (not the binders')
  let n ← mkFreshExprSyntheticOpaqueMVar newTy
  g.assign (mkAppN n reps)
  return (← n.mvarId!.introNP (reps.size + nh)).2

/-- `proveEq a b`: a proof of `a = b` by `bv_decide`, if there is one. -/
def proveEq (a b : Expr) : TacticM (Option Expr) := do
  if a == b then return some (← mkEqRefl a)
  let ty ← mkEq a b
  let m ← mkFreshExprSyntheticOpaqueMVar ty
  let saved ← saveState
  let goals ← getGoals
  try
    setGoals [m.mvarId!]
    evalTactic (← `(tactic| bv_decide))
    let ok := (← getGoals).isEmpty
    setGoals goals
    if ok then return some (← instantiateMVars m) else saved.restore; return none
  catch _ =>
    saved.restore
    return none

/-- `corr_atoms`: replace every bit-vector wire atom by a fresh variable,
    everywhere, so the solver sees plain variables (and never unfolds the
    resolver while comparing atoms). Generalizing is sound by construction. -/
elab "corr_atoms" : tactic => withMainContext do
  let mut atoms : Std.HashSet Expr := wireAtoms (← instantiateMVars (← (← getMainGoal).getType))
  let mut hyps : Array FVarId := #[]
  for h in (← getLCtx).getFVarIds do
    let d ← h.getDecl
    if d.isImplementationDetail then continue
    if ← isProp d.type then
      atoms := wireAtoms (← instantiateMVars d.type) atoms
      hyps := hyps.push h
  let mut bvs : Array Expr := #[]
  for a in atoms do
    if (← whnfR (← inferType a)).isAppOfArity ``BitVec 1 then bvs := bvs.push a
  if !bvs.isEmpty then
    -- one pass: revert the hypotheses, replace every atom by a bound variable
    -- (syntactically, outermost first), and reintroduce
    let (_, g) ← (← getMainGoal).revert hyps (preserveOrder := true)
    replaceMainGoal [← abstractAtoms g bvs hyps.size]
  -- Wide arithmetic nodes (`*`, `/`, `%`): once the atoms are variables,
  -- identify variables the hypotheses equate (`subst_vars`), so the same
  -- product on both sides is one syntactic term; then abstract each product
  -- by its operands, so the solver never bit-blasts it.
  withMainContext do
    let mut ar : Std.HashSet Expr := arithNodes (← instantiateMVars (← (← getMainGoal).getType))
    for h in (← getLCtx).getFVarIds do
      let d ← h.getDecl
      if d.isImplementationDetail then continue
      if ← isProp d.type then ar := arithNodes (← instantiateMVars d.type) ar
    unless ar.isEmpty do
      evalTactic (← `(tactic| subst_vars))
      withMainContext do
        let mut ar : Std.HashSet Expr := arithNodes (← instantiateMVars (← (← getMainGoal).getType))
        let mut hyps : Array FVarId := #[]
        for h in (← getLCtx).getFVarIds do
          let d ← h.getDecl
          if d.isImplementationDetail then continue
          if ← isProp d.type then
            ar := arithNodes (← instantiateMVars d.type) ar
            hyps := hyps.push h
        let mut ns : Array Expr := #[]
        for a in ar do
          let w ← whnfR (← inferType a)
          if w.isAppOfArity ``BitVec 1 then
            if let some n ← evalNat w.appArg! |>.run then
              if n ≥ 12 then ns := ns.push a
        if !ns.isEmpty then
          -- Two nodes of the same operator whose operands the solver proves
          -- equal (the circuits spell widening differently: `signExt` vs a
          -- replicate/concat) are equated by a congruence hypothesis; the
          -- abstraction then sees `w_i = w_j` instead of two products.
          let mut extra : Array FVarId := #[]
          for i in [0:ns.size] do
            for j in [i+1:ns.size] do
              let a := ns[i]!
              let b := ns[j]!
              if a.getAppFn != b.getAppFn || a.getAppNumArgs != b.getAppNumArgs then continue
              unless (← isDefEq (← inferType a) (← inferType b)) do continue
              let n := a.getAppNumArgs
              let aa := a.getAppArgs
              let ba := b.getAppArgs
              if n < 3 || aa[n-3]! == ba[n-3]! && aa[n-2]! == ba[n-2]! then continue
              let some e1 ← proveEq aa[n-2]! ba[n-2]! | continue
              let some e2 ← proveEq aa[n-1]! ba[n-1]! | continue
              let f := mkAppN a.getAppFn (aa.extract 0 (n-2))
              let pf ← mkCongr (← mkCongrArg f e1) e2
              let g ← (← getMainGoal).assert `hc (← mkEq a b) pf
              let (h, g) ← g.intro1P
              replaceMainGoal [g]
              extra := extra.push h
          withMainContext do
            let (_, g) ← (← getMainGoal).revert (hyps ++ extra) (preserveOrder := true)
            replaceMainGoal [← abstractAtoms g ns (hyps.size + extra.size)]

end XBlue.Corr

namespace XBlue.Corr
open Lean Elab Tactic Meta

/-- `corr_close`: prove the current goal as a standalone lemma. Every
    hypothesis and variable is reverted into one closed statement, which
    `bv_decide` proves in an empty context; the original goal is then that
    lemma applied to the reverted locals. Sound by construction (the lemma is
    kernel-checked like any other). -/
elab "corr_close" : tactic => withMainContext do
  let goal ← getMainGoal
  let lctx ← getLCtx
  let fvars := lctx.getFVarIds.filter fun h => !(lctx.get! h).isImplementationDetail
  let (_, g) ← goal.revert fvars (preserveOrder := true)
  let ty ← instantiateMVars (← g.getType)
  if ty.hasFVar || ty.hasMVar then throwError "corr_close: goal still depends on the context"
  -- prove `ty` in a fresh context
  let pf ← withLCtx {} {} do
    let m ← mkFreshExprMVar ty
    let gs ← Elab.Term.TermElabM.run' (Tactic.run m.mvarId! (evalTactic (← `(tactic| intros; bv_decide))))
    unless gs.isEmpty do throwError "corr_close: bv_decide left goals"
    instantiateMVars m
  -- `ty` is closed, so the lemma needs no closure; add it as its own
  -- declaration (keeping each solver certificate out of the caller's term)
  let base := (← Term.getDeclName?).getD ((← getEnv).mainModule ++ `corr)
  let name := base ++ `corr_close ++ (← mkFreshId)
  let lps := (collectLevelParams (collectLevelParams {} ty) pf).params.toList
  addDecl (.thmDecl { name, levelParams := lps, type := ty, value := pf })
  g.assign (mkConst name (lps.map mkLevelParam))
  replaceMainGoal []

end XBlue.Corr

namespace XBlue.Corr
open Lean Elab Tactic Meta

/-- `corr_close?`: print the closed statement `corr_close` would prove, as a
    standalone `example` (for timing the solver in isolation), and admit it. -/
elab "corr_close?" : tactic => withMainContext do
  let goal ← getMainGoal
  let lctx ← getLCtx
  let fvars := lctx.getFVarIds.filter fun h => !(lctx.get! h).isImplementationDetail
  let (_, g) ← goal.revert fvars (preserveOrder := true)
  let ty ← instantiateMVars (← g.getType)
  let s ← withOptions (fun o => (o.setBool `pp.proofs true).setBool `pp.fieldNotation false |>.setBool `pp.deepTerms false) (ppExpr ty)
  logInfo m!"example : {s} := by intros; bv_decide"
  g.admit
  replaceMainGoal []

end XBlue.Corr

namespace XBlue.Corr
open Lean Elab Tactic Meta

/-- The conjuncts of a proof `p : t`, split all the way down (`And.left`/`And.right`). -/
partial def andLeaves (t p : Expr) (acc : Array (Expr × Expr)) : MetaM (Array (Expr × Expr)) := do
  let t ← instantiateMVars t
  match t.and? with
  | some (a, b) =>
    let acc ← andLeaves a (mkApp3 (mkConst ``And.left) a b p) acc
    andLeaves b (mkApp3 (mkConst ``And.right) a b p) acc
  | none => return acc.push (t, p)

/-- `corr_split`: `casesm* _ ∧ _` in one pass. Every hypothesis that is a
    conjunction is replaced by its conjuncts (nested ones too), added at the
    end of the context as projections of it, and then cleared. `casesm`
    destructs one conjunction per step, each step copying the whole context:
    quadratic in the hundreds of equations of a step proof. Sound by
    construction (new hypotheses are proved, old ones only cleared). -/
elab "corr_split" : tactic => withMainContext do
  let goal ← getMainGoal
  let mut hyps : Array Hypothesis := #[]
  let mut old : Array FVarId := #[]
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``And 2 then
      old := old.push d.fvarId
      for (ty, pf) in ← andLeaves t (mkFVar d.fvarId) #[] do
        hyps := hyps.push { userName := ← mkFreshUserName `h, type := ty, value := pf }
  if old.isEmpty then return
  let (_, g) ← goal.assertHypotheses hyps
  replaceMainGoal [← clearManyFast g old]

end XBlue.Corr
