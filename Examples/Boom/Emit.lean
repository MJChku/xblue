-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.Core
import XBlue.Emit.PPA

open Examples.Boom

/-- Emit the standalone processor using the selected VB rewrites. -/
def main (args : List String) : IO Unit := do
  let (cfg, path) ← match args with
    | [path] => pure (VB.PPARewrite.Config.asap7, path)
    | ["--plain", path] => pure ({}, path)
    | _ => throw <| IO.userError "usage: boom-sv [--plain] OUTPUT.sv"
  let sv ← IO.ofExcept <| XBlue.Emit.emitRulesPPA cfg mkBoomCore.design
    "BoomCore" mkBoomCore.clockPort.toList
  IO.FS.writeFile path sv
