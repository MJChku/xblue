-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import VB.Opt.PPA.BlockCarry
import VB.Opt.PPA.FmaRows
import VB.Opt.PPA.Radix4
import VB.Opt.PPA.Priority
import VB.Opt.PPA.LateShift
import VB.Opt.PPA.MaskedPriority

namespace VB.PPARewrite

inductive Arithmetic where
  | original | signedProduct | blockCarry (width : Nat) | fmaRows | radix4

inductive Lanes where
  | original | binary | decoded

inductive Muxes where
  | original | grouped | oneHot | masked

/-- Rewrite choices for both substitution passes of the VB optimizer. -/
structure Config where
  arithmetic : Arithmetic := .original
  lanes : Lanes := .original
  muxes : Muxes := .original
  lateShift : Bool := false

def Config.asap7 : Config :=
  { arithmetic := .blockCarry 8, lanes := .decoded, muxes := .oneHot }

def bin {w} (mode : Arithmetic) (fold : Expr w → Expr w) (op : BinOp) (a b : Expr w) : Expr w :=
  match mode with
  | .original => fold (.bin op a b)
  | .signedProduct => SignedProduct.mkBin fold op a b
  | .blockCarry width => BlockCarry.mkBin width fold op a b
  | .fmaRows => FmaRows.mkBin fold op a b
  | .radix4 => Radix4.mkBin fold op a b

theorem eval_bin {w} (mode : Arithmetic) (fold : Expr w → Expr w) (op : BinOp) (a b : Expr w)
    (ρ : Env) (μ : Mems) (hf : ∀ e, (fold e).eval ρ μ = e.eval ρ μ) :
    (bin mode fold op a b).eval ρ μ = (Expr.bin op a b).eval ρ μ := by
  cases mode
  · exact hf _
  · exact SignedProduct.eval_mkBin _ _ _ _ _ _ hf
  · exact BlockCarry.eval_mkBin _ _ _ _ _ _ _ hf
  · exact FmaRows.eval_mkBin _ _ _ _ _ _ hf
  · exact Radix4.eval_mkBin _ _ _ _ _ _ hf

def lane {k p} (mode : Lanes) (w : Nat) (fold : Expr w → Expr w) (a : Expr k) (i : Expr p) : Expr w :=
  match mode with
  | .original => fold (.dynExtract w a i)
  | .binary => LaneSelect.rewrite w fold a i
  | .decoded => DecodedLane.rewrite w fold a i

theorem eval_lane {k p} (mode : Lanes) (w : Nat) (fold : Expr w → Expr w) (a : Expr k) (i : Expr p)
    (ρ : Env) (μ : Mems) (hf : ∀ e, (fold e).eval ρ μ = e.eval ρ μ) :
    (lane mode w fold a i).eval ρ μ = (Expr.dynExtract w a i).eval ρ μ := by
  cases mode
  · exact hf _
  · exact LaneSelect.eval_rewrite _ _ _ _ _ _ hf
  · exact DecodedLane.eval_rewrite _ _ _ _ _ _ hf

def mux {w} (mode : Muxes) (fallback : Expr 1 → Expr w → Expr w → Expr w)
    (c : Expr 1) (t e : Expr w) : Expr w :=
  match mode with
  | .original => fallback c t e
  | .grouped => Priority.group fallback c t e
  | .oneHot => OneHotMux.rewrite fallback c t e
  | .masked => MaskedPriority.rewrite fallback c t e

theorem eval_mux {w} (mode : Muxes) (fallback : Expr 1 → Expr w → Expr w → Expr w)
    (ρ : Env) (μ : Mems) (hf : ∀ c t e, (fallback c t e).eval ρ μ = (Expr.mux c t e).eval ρ μ)
    (c : Expr 1) (t e : Expr w) :
    (mux mode fallback c t e).eval ρ μ = (Expr.mux c t e).eval ρ μ := by
  cases mode
  · exact hf _ _ _
  · exact Priority.eval_group _ _ _ hf _ _ _
  · exact OneHotMux.eval_rewrite _ _ _ hf _ _ _
  · exact MaskedPriority.eval_rewrite _ _ _ hf _ _ _

def shift {w k} (late : Bool) (fold : Expr w → Expr w) (op : ShOp) (a : Expr w) (n : Expr k) : Expr w :=
  if late then LateShift.mkShift fold op a n else fold (.shift op a n)

theorem eval_shift {w k} (late : Bool) (fold : Expr w → Expr w) (op : ShOp) (a : Expr w)
    (n : Expr k) (ρ : Env) (μ : Mems) (hf : ∀ e, (fold e).eval ρ μ = e.eval ρ μ) :
    (shift late fold op a n).eval ρ μ = (Expr.shift op a n).eval ρ μ := by
  cases late
  · exact hf _
  · exact LateShift.eval_mkShift _ _ _ _ _ _ hf

end VB.PPARewrite
