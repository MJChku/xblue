-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.Emit.PPA
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let permitted := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``VB.PPARewrite.eval_bin, ``VB.PPARewrite.eval_lane, ``VB.PPARewrite.eval_mux,
      ``VB.PPARewrite.eval_shift, ``VB.eval_rwEWith, ``VB.optSubst_equiv, ``VB.optimize_equiv,
      ``XBlue.MemoTranslate.reference_impl, ``XBlue.Emit.CachedCheck.hoist_impl,
      ``XBlue.Emit.ppaCore_equiv, ``XBlue.Emit.emitCertifiedPPA, ``XBlue.Emit.emittedTopOptPPA_correct] do
    let unexpected := (← collectAxioms decl).filter (!permitted.contains ·)
    unless unexpected.isEmpty do
      throwError "{decl} uses unexpected axioms: {unexpected}"
