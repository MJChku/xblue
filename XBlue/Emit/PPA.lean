-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.Emit.Shell

namespace XBlue.Emit

/-- The staged optimizer lifts its selected expression rewrites through
    substitution, dead-code elimination and renaming. -/
theorem ppaCore_equiv (cfg : VB.PPARewrite.Config) {S : Sig} (d : Design S) (base : VB.Module) :
    VB.Mealy.Equiv (optCore d base cfg).flatDen base.flatDen :=
  VB.optimize_equiv _ _ _ _ _ _ cfg

/-- The text printed for this exact design, checked by the SV round trip,
    plus the behavioral equivalence of its optimized core and port shell. -/
def PPASpec (cfg : VB.PPARewrite.Config) {S : Sig} (d : Design S) (name : String) (clocks : List String) (txt : String) : Prop :=
  let n := name ++ "_rules"
  let base := lowerShared d (n ++ "_core")
  let core := optCore d base cfg
  let pins := if clocks.isEmpty && !S.regs.isEmpty then ["clock"] else clocks
  let top := shell core n pins .none
  txt = toSV core top ∧ VB.Design.roundTripText ⟨#[core, top]⟩ txt = none ∧
    VB.Mealy.Equiv ((VB.Design.mk #[core, top]).den 1 top) ((Lower.ruleMachine d).pre (shellIn top))

/-- The same checked lowering, simplifier, shell and printer as `emitRulesE`.
    The successful branch also supplies the proof erased by native code. -/
def emitCertifiedPPA (cfg : VB.PPARewrite.Config) {S : Sig} (d : Design S) (name : String) (clocks : List String) :
    Except String {txt // PPASpec cfg d name clocks txt} := do
  if hs : Lower.Sched.supported d.sched = true then
    let n := name ++ "_rules"
    let base := lowerShared d (n ++ "_core")
    if hc : CachedCheck.hoist (Lower.lowerFast d (n ++ "_core")) base = true then
      unless Lower.wellNamed base do throw "lowered names collide"
      let core := optCore d base cfg
      unless Lower.wellNamed core do throw "optimized names collide"
      let pins := if clocks.isEmpty && !S.regs.isEmpty then ["clock"] else clocks
      let top := shell core n pins .none
      if ht : shellShapeb core top = true then
        unless shellPortsb core top pins.head? none do throw "shell port check failed"
        let txt := toSV core top
        match hr : VB.Design.roundTripText ⟨#[core, top]⟩ txt with
        | some err => throw err
        | none =>
          return ⟨txt, rfl, hr, by
            change VB.Mealy.Equiv ((VB.Design.mk #[core, top]).den 1 top) _
            have shape := shellShapeb_sound ht
            rw [design_den_shell _ _ shape]
            apply (shell_equiv _ _ shape).trans
            apply VB.Mealy.Equiv.pre
            apply (ppaCore_equiv cfg d base).trans
            apply lowerShared_correct _ _ hs
            rwa [CachedCheck.hoist_impl]⟩
      else throw "shell shape check failed"
    else throw "hoist check failed"
  else throw "unsupported schedule"

/-- The string API used by both PPA benchmarking drivers. -/
def emitRulesPPA (cfg : VB.PPARewrite.Config) {S : Sig} (d : Design S) (name : String) (clocks : List String) : Except String String :=
  (emitCertifiedPPA cfg d name clocks).map Subtype.val

/-- Successful emission is sufficient for the round-trip and machine-level
    equivalence conclusions in `PPASpec`, for any design or selected passes. -/
theorem emittedTopOptPPA_correct (cfg : VB.PPARewrite.Config) {S : Sig} (d : Design S) (name : String)
    (clocks : List String) (txt : String) (success : emitRulesPPA cfg d name clocks = .ok txt) :
    PPASpec cfg d name clocks txt := by
  unfold emitRulesPPA at success
  cases h : emitCertifiedPPA cfg d name clocks with
  | error err => simp [h, Except.map] at success
  | ok result =>
    have eq : result.val = txt := by simpa [h, Except.map] using success
    exact eq ▸ result.property

end XBlue.Emit
