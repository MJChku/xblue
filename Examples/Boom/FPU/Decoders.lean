-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.FPU.Prims
import Examples.Boom.FPU.DecodeTables
open XBlue

/-
  BOOM's two small FPU decoders, by micro-op code: the tables as BOOM writes
  them (`fpu.scala` `FMADecoder`, `fdiv.scala` `UOPCodeFDivDecoder`), in
  DecodeTables.lean, minimized by Chisel's own minimizer at elaboration.
  FMADecoder's output is that PLA; the divide/sqrt decoder's outputs are the
  PLA's truth tables as constants, checked against it by `decide`.
-/

namespace Examples.Boom.FPU
set_option maxHeartbeats 0

-- the multiply-add command: bit 0 negates the addend, bit 1 the product
xblue module mkFMADecoder;
  input Bit#(7) io_uopc;
  method Bit#(2) io_cmd = FpDec.fmaCmdOf(io_uopc);
  schedule interfaces;
endmodule

-- the divide/sqrt unit's control signals: per output, the codes (bit c set
-- for code c) where BOOM's table, minimized, gives 1 (FpDec.fdivCodes_agree)
xblue module mkUOPCodeFDivDecoder;
  input Bit#(7) io_uopc;
  Bit#(128) tagIn = 128'hff40000000000000000000000000;   -- 102, 104 (double), and 105..111
  Bit#(128) div   = 128'h70000000000000000000000000;     -- 101, 102, and 100
  Bit#(128) sqrt  = 128'hff80000000000000000000000000;   -- 103, 104, and 105..111
  method Bit#(2) io_sigs_typeTagIn = zeroExtend(tagIn[io_uopc]);
  method Bool io_sigs_div = div[io_uopc];
  method Bool io_sigs_sqrt = sqrt[io_uopc];
  schedule interfaces;
endmodule

end Examples.Boom.FPU
