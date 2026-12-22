-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.BSV
import XBlue.Sim
/-! Bit-pattern literals: a sized literal whose `?` digits match anything
    (one bit in binary, three in octal, four in hex), used with `matches` or
    in `inside {…}` (as SystemVerilog's wildcard `inside`). Elsewhere a
    pattern is an error. -/

namespace XBlue.Examples.BSV.Patterns

xblue module mkPatterns;
  input Bit#(7) op;
  input Bit#(8) x;
  -- loads and stores: 0000011 and 0100011
  method Bool mem = op matches 7'b0?00011;
  method Bool load = op matches 7'b0000011;
  method Bool low_f = x matches 8'h?f;
  method Bool alu = op inside {7'b0?10011, 7'b0110111};
  method Bit#(2) kind = priority case
    op matches 7'b0000011 : 1;
    op matches 7'b0100011 : 2;
    op matches 7'b??10011 : 3;
    default : 0;
  endcase;
  schedule interfaces;
endmodule

def o (op x : Nat) := (XBlue.Sim.run mkPatterns.design [[("op", op), ("x", x)]]).head!

#guard (o 0b0000011 0).lookup "mem" = some 1 ∧ (o 0b0100011 0).lookup "mem" = some 1
#guard (o 0b0000111 0).lookup "mem" = some 0
#guard (o 0b0000011 0).lookup "load" = some 1 ∧ (o 0b0100011 0).lookup "load" = some 0
#guard (o 0 0x3f).lookup "low_f" = some 1 ∧ (o 0 0x3e).lookup "low_f" = some 0
#guard (o 0b0010011 0).lookup "alu" = some 1 ∧ (o 0b0110011 0).lookup "alu" = some 1
#guard (o 0b0110111 0).lookup "alu" = some 1 ∧ (o 0b1110011 0).lookup "alu" = some 0
#guard (o 0b0000011 0).lookup "kind" = some 1 ∧ (o 0b0100011 0).lookup "kind" = some 2
#guard (o 0b1110011 0).lookup "kind" = some 3 ∧ (o 0b1111111 0).lookup "kind" = some 0

end XBlue.Examples.BSV.Patterns
