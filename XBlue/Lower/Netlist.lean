/-
  XBlue.Netlist — schedules to netlists, with a proof that they agree.

  A netlist (`Block`) is a sequence of `let`-bound signals followed by the
  next value of every register, the final value of every wire, and the
  ordered write ports of every array. Each rule contributes one signal for
  its guard and, per write:

      r'  = g ? value : r                 -- register or wire
      (en = g, idx, data)                  -- array write port

  A chained rule reads the signals the previous rule produced (a wire, never
  a copy of its logic); a parallel rule reads the signals from before. The
  compiler inserts nothing else: no firing logic, no conflict resolution.

  `compile_correct`: evaluating the netlist is exactly `Sched.run`.
-/
import XBlue.Core.Rule

namespace XBlue

variable {S : Sig}

/-- Netlist expression over signals `Γ`. -/
abbrev NExpr (_S : Sig) (Γ : List Nat) := Expr (Mem Γ)

/-- Renaming of signals into a larger scope. -/
abbrev Lift (Γ Γ' : List Nat) := ∀ w, Mem Γ w → Mem Γ' w

/-- `env'` agrees with `env` along `l`. -/
def Ext {Γ Γ' : List Nat} (l : Lift Γ Γ') (env : Env Γ) (env' : Env Γ') : Prop :=
  ∀ w (m : Mem Γ w), env'.get (l w m) = env.get m

/-- An array write port: enable, index and data signals. -/
structure AW (Γ : List Nat) (s : ArrayShape) where
  en : Mem Γ 1
  idx : Mem Γ s.1
  data : Mem Γ s.2
  mask : Option (Mem Γ (Memory.maskWidth s.2 s.granule)) := none

namespace AW

variable {Γ Γ' : List Nat} {s : ArrayShape}

def lift (l : Lift Γ Γ') (x : AW Γ s) : AW Γ' s := ⟨l _ x.en, l _ x.idx, l _ x.data, x.mask.map (l _)⟩

def apply (env : Env Γ) (f : ArrayValue s) (x : AW Γ s) : ArrayValue s :=
  Memory.maskedLaneWriteVal s.granule f (env.get x.en) (env.get x.idx) (env.get x.data)
    (x.mask.map (fun m => env.get m))

/-- Apply write ports in order. -/
def applyAll (env : Env Γ) (l : List (AW Γ s)) (f : ArrayValue s) : ArrayValue s := l.foldl (apply env) f

theorem applyAll_lift {l : Lift Γ Γ'} {env : Env Γ} {env' : Env Γ'} (hx : Ext l env env') :
    ∀ (ps : List (AW Γ s)) (f : ArrayValue s), applyAll env' (ps.map (lift l)) f = applyAll env ps f
  | [], _ => rfl
  | p :: ps, f => by
    simp only [applyAll, List.map, List.foldl] at *
    rw [show apply env' f (lift l p) = apply env f p by
      have hx' : ∀ w (m : Mem Γ w), env'.get (l w m) = env.get m := hx
      rcases p with ⟨en, idx, data, mask⟩
      cases mask with
      | none => simp [AW.apply, AW.lift, Option.map, hx']
      | some mask =>
        simp only [AW.apply, AW.lift, Option.map]
        rw [hx _ en, hx _ idx, hx _ data, hx _ mask]]
    exact applyAll_lift hx ps _

theorem applyAll_snoc (env : Env Γ) (ps : List (AW Γ s)) (x : AW Γ s) (f : ArrayValue s) :
    applyAll env (ps ++ [x]) f = apply env (applyAll env ps f) x := by
  simp [applyAll, List.foldl_append]

end AW

abbrev AWs (Γ : List Nat) := HList (fun s => List (AW Γ s))

/-- Straight-line netlist over signals `Γ` (most recent first). -/
inductive Block (S : Sig) : List Nat → Type where
  | ret {Γ : List Nat} : HList (Mem Γ) S.regs → HList (Mem Γ) S.wires →
      HList (fun s => Mem Γ (arrayWidth s)) S.arrs → AWs Γ S.arrs → Block S Γ
  | bind {Γ : List Nat} {u : Nat} : NExpr S Γ u → Block S (u :: Γ) → Block S Γ

namespace Block

/-- Arrays are initial packed signals; ports apply in order only at the edge. -/
def eval : {Γ : List Nat} → Block S Γ → Env Γ → State S
  | _, .ret ρ ω α ports, env =>
    let arrs := α.map (fun m => env.get m)
    ⟨ρ.map (fun m => env.get m), ω.map (fun m => env.get m), arrs,
      HList.map2 (fun ps f => AW.applyAll env ps f) ports arrs⟩
  | _, .bind e b, env => b.eval (.cons (e.eval (fun _ m => env.get m)) env)

end Block

/-- Which signal currently holds each register, wire and input, and the
    write ports issued so far for each array. -/
structure SigMap (S : Sig) (Γ : List Nat) where
  regs : HList (Mem Γ) S.regs
  wires : HList (Mem Γ) S.wires
  inps : HList (Mem Γ) S.inps
  arrs : HList (fun s => Mem Γ (arrayWidth s)) S.arrs
  arrw : AWs Γ S.arrs

namespace SigMap

variable {Γ Γ' : List Nat}

def src (μ : SigMap S Γ) : ∀ w, Src S w → Mem Γ w
  | _, .reg m => μ.regs.get m
  | _, .wire m => μ.wires.get m
  | _, .inp m => μ.inps.get m
  | _, .arr m => μ.arrs.get m

def cur (μ : SigMap S Γ) {w : Nat} : Dst S w → Mem Γ w
  | .reg m => μ.regs.get m
  | .wire m => μ.wires.get m

def write (μ : SigMap S Γ) {w : Nat} : Dst S w → Mem Γ w → SigMap S Γ
  | .reg m, x => { μ with regs := μ.regs.set m x }
  | .wire m, x => { μ with wires := μ.wires.set m x }

def writeArr (μ : SigMap S Γ) {s : ArrayShape} (m : Mem S.arrs s) (x : AW Γ s) : SigMap S Γ :=
  { μ with arrw := μ.arrw.set m (μ.arrw.get m ++ [x]) }

def lift (μ : SigMap S Γ) (l : Lift Γ Γ') : SigMap S Γ' :=
  ⟨μ.regs.map (l _), μ.wires.map (l _), μ.inps.map (l _), μ.arrs.map (l _), μ.arrw.map (List.map (AW.lift l))⟩

def select (pr pw pa : Nat → Bool) (a b : SigMap S Γ) : SigMap S Γ :=
  ⟨HList.select pr a.regs b.regs, HList.select pw a.wires b.wires, a.inps, a.arrs,
   HList.select pa a.arrw b.arrw⟩

/-- `μ` names, in `env`, the state `s` (whose start-of-cycle arrays are
    `arrs`) and inputs `inp`. -/
def Rep (μ : SigMap S Γ) (arrs : Arrays S.arrs) (env : Env Γ) (s : State S)
    (inp : Env S.inps) : Prop :=
  s.arrs = arrs ∧
  μ.regs.map (fun m => env.get m) = s.regs ∧
  μ.wires.map (fun m => env.get m) = s.wires ∧
  μ.inps.map (fun m => env.get m) = inp ∧
  μ.arrs.map (fun m => env.get m) = arrs ∧
  HList.map2 (fun ps f => AW.applyAll env ps f) μ.arrw arrs = s.next

variable {μ : SigMap S Γ} {arrs : Arrays S.arrs} {env : Env Γ} {s : State S} {inp : Env S.inps}

theorem Rep.src (h : μ.Rep arrs env s inp) : ∀ w (x : Src S w), env.get (μ.src w x) = s.read inp w x
  | _, .reg m => by simp only [SigMap.src, State.read]; rw [← h.2.1, HList.get_map]
  | _, .wire m => by simp only [SigMap.src, State.read]; rw [← h.2.2.1, HList.get_map]
  | _, .inp m => by simp only [SigMap.src, State.read]; rw [← h.2.2.2.1, HList.get_map]

  | _, .arr m => by
    simp only [SigMap.src, State.read]
    rw [h.1, ← h.2.2.2.2.1, HList.get_map]

theorem Rep.cur (h : μ.Rep arrs env s inp) {w : Nat} : ∀ d : Dst S w, env.get (μ.cur d) = s.cur d
  | .reg m => by simp only [SigMap.cur, State.cur]; rw [← h.2.1, HList.get_map]
  | .wire m => by simp only [SigMap.cur, State.cur]; rw [← h.2.2.1, HList.get_map]

theorem Rep.eval (h : μ.Rep arrs env s inp) {w : Nat} (e : RExpr S w) :
    (e.map μ.src).eval (fun _ m => env.get m) = e.eval (s.read inp) := by
  rw [Expr.eval_map]
  exact congrArg (fun σ => e.eval σ) (funext fun w => funext fun x => h.src w x)

theorem Rep.lift (h : μ.Rep arrs env s inp) {l : Lift Γ Γ'} {env' : Env Γ'} (hx : Ext l env env') :
    (μ.lift l).Rep arrs env' s inp := by
  refine ⟨h.1, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [SigMap.lift, HList.map_map]; rw [← h.2.1]
    exact HList.map_congr (fun w m => hx w m) _
  · simp only [SigMap.lift, HList.map_map]; rw [← h.2.2.1]
    exact HList.map_congr (fun w m => hx w m) _
  · simp only [SigMap.lift, HList.map_map]; rw [← h.2.2.2.1]
    exact HList.map_congr (fun w m => hx w m) _
  · simp only [SigMap.lift, HList.map_map]; rw [← h.2.2.2.2.1]
    exact HList.map_congr (fun w m => hx _ m) _
  · simp only [SigMap.lift]; rw [← h.2.2.2.2.2]
    exact HList.map2_map_eq _ (fun _ ps f => AW.applyAll_lift hx ps f) _ _

theorem Rep.write (h : μ.Rep arrs env s inp) {w : Nat} (d : Dst S w) (x : Mem Γ w) :
    (μ.write d x).Rep arrs env (s.write d (env.get x)) inp := by
  cases d with
  | reg m =>
    exact ⟨h.1, by simp [SigMap.write, State.write, HList.map_set, h.2.1], h.2.2.1, h.2.2.2.1,
      h.2.2.2.2.1, h.2.2.2.2.2⟩
  | wire m =>
    exact ⟨h.1, h.2.1, by simp [SigMap.write, State.write, HList.map_set, h.2.2.1], h.2.2.2.1,
      h.2.2.2.2.1, h.2.2.2.2.2⟩

theorem Rep.writeArr (h : μ.Rep arrs env s inp) {x : ArrayShape} (m : Mem S.arrs x) (p : AW Γ x) :
    (μ.writeArr m p).Rep arrs env
      { s with next := s.next.set m (AW.apply env (s.next.get m) p) } inp := by
  refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, ?_⟩
  simp only [SigMap.writeArr, HList.map2_set, AW.applyAll_snoc]
  rw [h.2.2.2.2.2, ← h.2.2.2.2.2, HList.get_map2]

theorem Rep.select (pr pw pa : Nat → Bool) {a b : SigMap S Γ} {sa sb : State S}
    (ha : a.Rep arrs env sa inp) (hb : b.Rep arrs env sb inp) :
    (SigMap.select pr pw pa a b).Rep arrs env (State.select pr pw pa sa sb) inp := by
  refine ⟨ha.1, ?_, ?_, ha.2.2.2.1, ha.2.2.2.2.1, ?_⟩
  · simp [SigMap.select, State.select, HList.map_select, ha.2.1, hb.2.1]
  · simp [SigMap.select, State.select, HList.map_select, ha.2.2.1, hb.2.2.1]
  · simp [SigMap.select, State.select, HList.map2_select, ha.2.2.2.2.2, hb.2.2.2.2.2]

end SigMap

/-- Continuation: what to build once the given state is named by signals. -/
abbrev Cont (S : Sig) (Γ : List Nat) :=
  (Γ' : List Nat) → Lift Γ Γ' → SigMap S Γ' → Block S Γ'

/-- Writes of one rule: each becomes `g ? value : current`. -/
def compileWrites : {Γ : List Nat} → Mem Γ 1 → SigMap S Γ → SigMap S Γ →
    List (Write S) → Cont S Γ → Block S Γ
  | _, _, _, acc, [], k => k _ (fun _ m => m) acc
  | _, g, pre, acc, wr :: ws, k =>
    .bind (.mux (.var g) (wr.val.map pre.src) (.var (acc.cur wr.dst)))
      (compileWrites (.there g) (pre.lift fun _ => .there)
        ((acc.lift fun _ => .there).write wr.dst .here) ws
        (fun Γ' l μ => k Γ' (fun _ m => l _ (.there m)) μ))

/-- Array ports bind enable, address, data and mask once, in that order. -/
def compileArrayWrites : {Γ : List Nat} → Mem Γ 1 → SigMap S Γ → SigMap S Γ →
    List (ArrayWrite S) → Cont S Γ → Block S Γ
  | _, _, _, acc, [], k => k _ (fun _ m => m) acc
  | _, g, pre, acc, wr :: ws, k =>
    .bind (.mux (.var g) (wr.en.map pre.src) (.const 0)) <|
    .bind (wr.idx.map (pre.lift fun _ => .there).src) <|
    .bind (wr.data.map (pre.lift fun _ x => .there (.there x)).src) <|
    .bind ((wr.mask.getD (.const 0)).map
      (pre.lift fun _ x => .there (.there (.there x))).src) <|
      compileArrayWrites (.there (.there (.there (.there g))))
        (pre.lift fun _ x => .there (.there (.there (.there x))))
        ((acc.lift fun _ x => .there (.there (.there (.there x)))).writeArr wr.dst
          ⟨.there (.there (.there .here)), .there (.there .here), .there .here,
            wr.mask.map (fun _ => .here)⟩)
        ws (fun Γ' l μ => k Γ' (fun _ x => l _ (.there (.there (.there (.there x))))) μ)

def compileAction {Γ : List Nat} (a : Action S) (μ : SigMap S Γ) (k : Cont S Γ) : Block S Γ :=
  .bind (a.guard.map μ.src)
    (compileWrites .here (μ.lift fun _ => .there) (μ.lift fun _ => .there) a.writes
      (fun _ l μ' =>
        compileArrayWrites (l _ .here) ((μ.lift fun _ => .there).lift l) μ' a.arrayWrites
          (fun Γ'' l' μ'' => k Γ'' (fun _ x => l' _ (l _ (.there x))) μ'')))

def compileSched : Sched S → {Γ : List Nat} → SigMap S Γ → Cont S Γ → Block S Γ
  | .skip, _, μ, k => k _ (fun _ m => m) μ
  | .rule _ a, _, μ, k => compileAction a μ k
  | .seq a b, _, μ, k =>
    compileSched a μ fun _ la μa =>
      compileSched b μa fun Γb lb μb => k Γb (fun _ m => lb _ (la _ m)) μb
  | .par a b, _, μ, k =>
    compileSched a μ fun _ la μa =>
      compileSched b (μ.lift la) fun Γb lb μb =>
        k Γb (fun _ m => lb _ (la _ m))
          (SigMap.select b.regFp b.wireFp b.arrFp (μa.lift lb) μb)

/-- Netlist inputs: registers, inputs, wire defaults, then packed arrays. -/
abbrev Base (S : Sig) := S.regs ++ (S.inps ++ (S.wires ++ S.arrWidths))

def baseMap (S : Sig) : SigMap S (Base S) :=
  ⟨(HList.mems S.regs).map (fun m => Mem.inl m),
   (HList.mems S.wires).map (fun m => Mem.inr S.regs (Mem.inr S.inps (Mem.inl m))),
   (HList.mems S.inps).map (fun m => Mem.inr S.regs (Mem.inl m)),
   (HList.mems S.arrs).map (fun m =>
      Mem.inr S.regs (Mem.inr S.inps (Mem.inr S.wires (m.mapIndex arrayWidth)))),
   (HList.mems S.arrs).map (fun _ => [])⟩

def compile (sc : Sched S) : Block S (Base S) :=
  compileSched sc (baseMap S) fun _ _ μ => .ret μ.regs μ.wires μ.arrs μ.arrw

/-! ### Correctness -/

/-- If the continuation turns any representation of `t` into `F t`, the
    whole block evaluates to `F` of the semantic result. -/
def ContOk {Γ : List Nat} (k : Cont S Γ) (arrs : Arrays S.arrs) (env : Env Γ)
    (inp : Env S.inps) (F : State S → State S) : Prop :=
  ∀ Γ' (l : Lift Γ Γ') μ' env' t, Ext l env env' → μ'.Rep arrs env' t inp →
    (k Γ' l μ').eval env' = F t

theorem ContOk.there {Γ : List Nat} {u : Nat} {k : Cont S Γ} {arrs : Arrays S.arrs} {env : Env Γ}
    {inp : Env S.inps} {F : State S → State S} (hk : ContOk k arrs env inp F) (v : BitVec u) :
    ContOk (S := S) (fun Γ' l μ => k Γ' (fun _ x => l _ (.there x)) μ) arrs (.cons v env) inp F :=
  fun Γ' _ μ' env' t hx hr => hk Γ' _ μ' env' t (fun w m => hx w (.there m)) hr

theorem compileWrites_correct (arrs : Arrays S.arrs) (inp : Env S.inps) (s : State S) (F : State S → State S) :
    ∀ (ws : List (Write S)) {Γ : List Nat} (g : Mem Γ 1) (pre acc : SigMap S Γ)
      (k : Cont S Γ) (env : Env Γ) (t : State S),
      pre.Rep arrs env s inp → acc.Rep arrs env t inp → ContOk k arrs env inp F →
      (compileWrites g pre acc ws k).eval env =
        F (writesIf (decide (env.get g = 1#1)) s inp ws t)
  | [], _, g, pre, acc, k, env, t, _, hacc, hk => hk _ _ _ _ _ (fun _ _ => rfl) hacc
  | wr :: ws, _, g, pre, acc, k, env, t, hpre, hacc, hk => by
    simp only [compileWrites, Block.eval, writesIf]
    have hext : Ext (fun _ => Mem.there) env
        (.cons ((Expr.mux (.var g) (wr.val.map pre.src) (.var (acc.cur wr.dst))).eval
          (fun _ m => env.get m)) env) := fun _ _ => rfl
    have hval : (Expr.mux (.var g) (wr.val.map pre.src) (.var (acc.cur wr.dst))).eval
          (fun _ m => env.get m) =
        if decide (env.get g = 1#1) then wr.val.eval (s.read inp) else t.cur wr.dst := by
      simp only [Expr.eval, hpre.eval, hacc.cur, decide_eq_true_eq]
    have hacc' := (hacc.lift hext).write wr.dst Mem.here
    simp only [HList.get] at hacc'
    rw [← hval]
    exact compileWrites_correct arrs inp s F ws (.there g) _ _ _ _ _ (hpre.lift hext) hacc'
      (fun Γ' l μ' env' t' hx hr => hk Γ' _ μ' env' t' (fun w m => (hx w (.there m))) hr)

theorem compileArrayWrites_correct (arrs : Arrays S.arrs) (inp : Env S.inps)
    (s : State S) (F : State S → State S) :
    ∀ (ws : List (ArrayWrite S)) {Γ : List Nat} (g : Mem Γ 1) (pre acc : SigMap S Γ)
      (k : Cont S Γ) (env : Env Γ) (t : State S),
      pre.Rep arrs env s inp → acc.Rep arrs env t inp → ContOk k arrs env inp F →
      (compileArrayWrites g pre acc ws k).eval env =
        F (arrayWritesIf (decide (env.get g = 1#1)) s inp ws t)
  | [], _, g, pre, acc, k, env, t, _, hacc, hk => hk _ _ _ _ _ (fun _ _ => rfl) hacc
  | wr :: ws, _, g, pre, acc, k, env, t, hpre, hacc, hk => by
    simp only [compileArrayWrites, Block.eval, arrayWritesIf]
    generalize hev : (Expr.mux (.var g) (wr.en.map pre.src) (.const 0)).eval
      (fun _ m => env.get m) = ev
    have hx1 : Ext (fun _ => Mem.there) env (.cons ev env) := fun _ _ => rfl
    generalize hiv : (wr.idx.map (pre.lift fun _ => Mem.there).src).eval
      (fun _ m => (HList.cons ev env).get m) = iv
    have hx2 : Ext (fun _ x => Mem.there (Mem.there x)) env (.cons iv (.cons ev env)) := fun _ _ => rfl
    generalize hdv : (wr.data.map (pre.lift fun _ x => Mem.there (Mem.there x)).src).eval
      (fun _ m => (HList.cons iv (.cons ev env)).get m) = dv
    have hx3 : Ext (fun _ x => Mem.there (Mem.there (Mem.there x))) env
      (.cons dv (.cons iv (.cons ev env))) := fun _ _ => rfl
    generalize hmv : ((wr.mask.getD (.const 0)).map
      (pre.lift fun _ x => Mem.there (Mem.there (Mem.there x))).src).eval
      (fun _ m => (HList.cons dv (.cons iv (.cons ev env))).get m) = mv
    have hx4 : Ext (fun _ x => Mem.there (Mem.there (Mem.there (Mem.there x)))) env
      (.cons mv (.cons dv (.cons iv (.cons ev env)))) := fun _ _ => rfl
    have hacc' := (hacc.lift hx4).writeArr wr.dst
      ⟨.there (.there (.there .here)), .there (.there .here), .there .here,
        wr.mask.map (fun _ => .here)⟩
    have hp : AW.apply (.cons mv (.cons dv (.cons iv (.cons ev env)))) (t.next.get wr.dst)
        ⟨.there (.there (.there .here)), .there (.there .here), .there .here,
          wr.mask.map (fun _ => .here)⟩ =
        Memory.maskedLaneWriteVal wr.shape.granule (t.next.get wr.dst)
          (if decide (env.get g = 1#1) then wr.en.eval (s.read inp) else 0)
          (wr.idx.eval (s.read inp)) (wr.data.eval (s.read inp))
          (wr.mask.map (fun e => e.eval (s.read inp))) := by
      simp only [AW.apply, HList.get, Option.map_map]
      rw [← hev, ← hiv, ← hdv, ← hmv]
      simp only [Expr.eval, hpre.eval, (hpre.lift hx1).eval, (hpre.lift hx2).eval,
        (hpre.lift hx3).eval, decide_eq_true_eq]
      congr 1
      cases wr.mask <;> rfl
    rw [hp] at hacc'
    exact compileArrayWrites_correct arrs inp s F ws _ _ _ _ _ _ (hpre.lift hx4) hacc'
      ((((hk.there ev).there iv).there dv).there mv)

theorem compileAction_correct (arrs : Arrays S.arrs) (inp : Env S.inps) (a : Action S)
    {Γ : List Nat} (μ : SigMap S Γ) (k : Cont S Γ) (env : Env Γ) (s : State S)
    (F : State S → State S) (hμ : μ.Rep arrs env s inp) (hk : ContOk k arrs env inp F) :
    (compileAction a μ k).eval env = F (a.step inp s) := by
  simp only [compileAction, Block.eval]
  have hext : Ext (fun _ => Mem.there) env
      (.cons ((a.guard.map μ.src).eval (fun _ m => env.get m)) env) := fun _ _ => rfl
  let guardEnv := HList.cons ((a.guard.map μ.src).eval (fun _ m => env.get m)) env
  have hc : ContOk (fun Γ' l μ' =>
      compileArrayWrites (l _ .here) ((μ.lift fun _ => .there).lift l) μ' a.arrayWrites
        (fun Γ'' l' μ'' => k Γ'' (fun _ x => l' _ (l _ (.there x))) μ''))
      arrs guardEnv inp (fun t => F (arrayWritesIf (a.fires inp s) s inp a.arrayWrites t)) := by
    intro Γ' l μ' env' t hx hr
    rw [compileArrayWrites_correct arrs inp s F a.arrayWrites _ _ _ _ _ t
      ((hμ.lift hext).lift hx) hr]
    · congr 2
      rw [hx]
      simp [guardEnv, HList.get, hμ.eval, Action.fires]
    · intro Γ'' l' μ'' env'' t' hx' hr'
      exact hk _ _ _ _ _ (fun w m => (hx' w _).trans (hx w (.there m))) hr'
  rw [compileWrites_correct arrs inp s _ a.writes .here _ _ _ _ s
    (hμ.lift hext) (hμ.lift hext) hc]
  simp only [HList.get, hμ.eval, Action.step_eq_arrayWritesIf, Action.fires]

theorem compileSched_correct (arrs : Arrays S.arrs) (inp : Env S.inps) :
    ∀ (sc : Sched S) {Γ : List Nat} (μ : SigMap S Γ) (k : Cont S Γ)
      (env : Env Γ) (s : State S) (F : State S → State S),
      μ.Rep arrs env s inp → ContOk k arrs env inp F →
      (compileSched sc μ k).eval env = F (sc.run inp s)
  | .skip, _, μ, k, env, s, F, hμ, hk => hk _ _ _ _ _ (fun _ _ => rfl) hμ
  | .rule _ a, _, μ, k, env, s, F, hμ, hk => compileAction_correct arrs inp a μ k env s F hμ hk
  | .seq a b, _, μ, k, env, s, F, hμ, hk => by
    simp only [compileSched, Sched.run]
    refine compileSched_correct arrs inp a μ _ env s (fun t => F (b.run inp t)) hμ ?_
    intro Γa la μa enva ta hxa hra
    refine compileSched_correct arrs inp b μa _ enva ta F hra ?_
    intro Γb lb μb envb tb hxb hrb
    exact hk _ _ _ _ _ (fun w m => (hxb w _).trans (hxa w m)) hrb
  | .par a b, _, μ, k, env, s, F, hμ, hk => by
    simp only [compileSched, Sched.run]
    refine compileSched_correct arrs inp a μ _ env s
      (fun t => F (State.select b.regFp b.wireFp b.arrFp t (b.run inp s))) hμ ?_
    intro Γa la μa enva ta hxa hra
    refine compileSched_correct arrs inp b (μ.lift la) _ enva s
      (fun t => F (State.select b.regFp b.wireFp b.arrFp ta t)) (hμ.lift hxa) ?_
    intro Γb lb μb envb tb hxb hrb
    exact hk _ _ _ _ _ (fun w m => (hxb w _).trans (hxa w m))
      (SigMap.Rep.select _ _ _ (hra.lift hxb) hrb)

theorem baseMap_rep (regs : Env S.regs) (inp : Env S.inps) (wires : Env S.wires)
    (arrs : Arrays S.arrs) :
    (baseMap S).Rep arrs (regs.append (inp.append (wires.append (arrs.reindex arrayWidth))))
      ⟨regs, wires, arrs, arrs⟩ inp := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [baseMap, HList.map_map, HList.get_append_inl]; exact HList.mems_map_get _
  · simp only [baseMap, HList.map_map, HList.get_append_inr, HList.get_append_inl]
    exact HList.mems_map_get _
  · simp only [baseMap, HList.map_map, HList.get_append_inr, HList.get_append_inl]
    exact HList.mems_map_get _
  · simp only [baseMap, HList.map_map, HList.get_append_inr, HList.get_reindex]
    exact HList.mems_map_get _
  · exact (HList.map2_map_eq _ (fun _ _ _ => rfl) _ _).trans (HList.map2_snd _ _)

/-- The compiler preserves scalar state and the ordered array-write semantics. -/
theorem compile_correct (sc : Sched S) (regs : Env S.regs) (inp : Env S.inps)
    (wires : Env S.wires) (arrs : Arrays S.arrs := Arrays.zero S.arrs) :
    (compile sc).eval (regs.append (inp.append (wires.append (arrs.reindex arrayWidth)))) =
      sc.run inp ⟨regs, wires, arrs, arrs⟩ :=
  compileSched_correct arrs inp sc _ _ _ _ id (baseMap_rep regs inp wires arrs)
    (fun _ _ μ env' t _ h => by
      simp only [Block.eval, id]
      rw [h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, ← h.1])

end XBlue
