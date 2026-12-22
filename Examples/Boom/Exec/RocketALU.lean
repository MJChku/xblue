-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.Exec.Ops
open XBlue

/-
  rocket-chip's integer `ALU` (64-bit): add/sub, compares, logic, and one
  right shifter shared by all shifts (a left shift reverses its input and
  its output). `fn` is rocket's ALU function code; bit 3 marks the
  operations that invert in2 (sub, compares, sra, andn/orn/xnor).
-/

namespace Examples.Boom.Exec
open Examples.Boom.FPU   -- orR, sra, … (Lean calls)
set_option maxHeartbeats 0
set_option maxRecDepth 100000

xblue module mkRocketALU;
  input Bool     io_dw;
  input Bit#(5)  io_fn;
  input Bit#(64) io_in2;
  input Bit#(64) io_in1;

  -- each wire holds a value read in several places (the emitted SV is a tree)
  Wire#(Bit#(64)) in2_inv   <- mkDWire(0);
  Wire#(Bit#(64)) adder_out <- mkDWire(0);
  Wire#(Bit#(64)) shin_r    <- mkDWire(0);
  Wire#(Bit#(64)) shin      <- mkDWire(0);
  Wire#(Bit#(64)) shout_r   <- mkDWire(0);
  Wire#(Bit#(64)) out       <- mkDWire(0);

  Bool isSub = io_fn[3];
  -- set-less-than: from the sum when the signs agree, else from the signs
  Bool slt   = io_in1[63] == io_in2[63] ? adder_out[63] : (io_fn[1] ? io_in2[63] : io_in1[63]);
  Bool isCmp = io_fn > 5'd11 && !io_fn[4];
  Bool shiftsRight = io_fn inside {5'd5, 5'd11, 5'd18, 5'd19};   -- SR, SRA, ROR, BEXT
  -- a 32-bit shift works on in1's low word, sign-filled for sraw
  Bit#(32) shin_hi = io_dw ? io_in1[63:32] : (isSub && io_in1[31] ? 32'hffffffff : 0);
  Bit#(6)  shamt   = {io_in2[5] && io_dw, io_in2[4:0]};
  Bit#(65) shifted = sra({isSub && shin[63], shin}, zeroExtend(shamt));

  Bit#(64) logic = (io_fn inside {5'd4, 5'd6, 5'd25, 5'd26} ? io_in1 ^ in2_inv : 0)   -- XOR OR ORN XNOR
                 | (io_fn inside {5'd6, 5'd7, 5'd25, 5'd24} ? io_in1 & in2_inv : 0);  -- OR AND ORN ANDN
  Bit#(64) shout = (io_fn inside {5'd5, 5'd11, 5'd19} ? shout_r : 0)
                 | (io_fn == 5'd1 ? reverse(shout_r) : 0);
  Bit#(64) shift_logic = zeroExtend(isCmp && slt) | logic | shout;

  method Bit#(64) io_out = io_dw ? out : signExtend(out[31:0]);

  rule operands;
    in2_inv <= {64{isSub}} ^ io_in2;
    shin_r  <= {shin_hi, io_in1[31:0]};
  endrule
  -- in1 + in2_inv + isSub as one 65-bit sum, the carry-in entering at bit 0
  Bit#(65) sum = {io_in1, 1'b1} + {in2_inv, isSub};
  rule add;
    adder_out <= sum[64:1];
  endrule
  -- one right shifter; a left shift reverses its input and its output
  rule shiftIn;
    shin <= shiftsRight ? shin_r : reverse(shin_r);
  endrule
  rule shift;
    shout_r <= shifted[63:0];
  endrule
  rule result;
    out <= io_fn inside {5'd0, 5'd10} ? adder_out : shift_logic;
  endrule
  schedule operands ≫ add ≫ shiftIn ≫ shift ≫ result ≫ interfaces;
endmodule

end Examples.Boom.Exec
