-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.Emit

/-
  SystemVerilog for a CcNoc design with bsc's port conventions: the emitted
  core (`XBlue.Emit.lowerShared`, the lowering with shared subexpressions)
  inside a wiring-only shell `<name>_xb` with bsc's clock and reset, `CLK`
  and active-low, synchronous `RST_N`. Reset loads every register's `mkReg`
  value, as bsc's reset does (the lowering's `rst`). Arrays are not reset.
-/

namespace XBlue.Examples.CcNoc

def emitBsc {S : XBlue.Sig} (design : XBlue.Design S) (name : String) : String :=
  match XBlue.Emit.emit design (name ++ "_xb") ["CLK"] (.activeLow "RST_N") with
  | .ok s => s
  | .error e => panic! s!"emission failed: {e}"

end XBlue.Examples.CcNoc
