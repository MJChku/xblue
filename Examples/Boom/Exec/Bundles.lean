-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.MicroOp
open XBlue

/-
  Execution-unit payloads. BOOM's `ExeUnitResp(w)` is a micro-op plus
  `data`, `predicated` and a `Valid(FFlagsResp)`; the killable queue keeps
  the micro-op apart from the rest, so `ExeUnitResult#(w)` is the
  response without its `uop` (ports `<p>_data`, `<p>_fflags_bits_flags`, …).
-/

-- BOOM's FFlagsResp: the micro-op that raised the flags, and the flags
xblue typedef struct { Bit#(5) flags; MicroOp uop; } FFlagsResp;
xblue typedef struct { FFlagsResp bits; Bool valid; } ValidFFlagsResp;
xblue typedef struct { ValidFFlagsResp fflags; Bool predicated; Bit#(w) data; }
  ExeUnitResult#(numeric type w);
