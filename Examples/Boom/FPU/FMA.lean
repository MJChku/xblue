-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.FPU.MulAdd
open XBlue

/-
  rocket-chip's FPUFMAPipe(latency 4, t): an input register that turns
  add/sub into a * 1 + c and a multiply into a * b + (+-0), the
  MulAddRecFNPipe, and one output register. A result of the wider format
  has its NaN payload bits cleared (rocket's sanitizeNaN; the narrowest
  format, type tag 0, is left as is).
-/

namespace Examples.Boom.FPU
set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- rocket-chip's FPUCtrlSigs and FPInput (fLen = 64)
xblue typedef struct {
  Bool ldst; Bool wen; Bool ren1; Bool ren2; Bool ren3; Bool swap12; Bool swap23;
  Bit#(2) typeTagIn; Bit#(2) typeTagOut; Bool fromint; Bool toint; Bool fastpipe;
  Bool fma; Bool div; Bool sqrt; Bool wflags;
  Bit#(3) rm; Bit#(2) fmaCmd; Bit#(2) typ; Bit#(2) fmt;
  Bit#(65) in1; Bit#(65) in2; Bit#(65) in3;
} FPInput;
xblue typedef struct { Bit#(65) data; Bit#(5) exc; } FPResult;

xblue module mkFPUFMAPipe#(Integer e, Integer s);
  input Bool reset;
  input Bool io_in_valid;
  input FPInput io_in_bits except {ldst, wen, ren1, ren2, swap12, typeTagIn, typeTagOut,
    fromint, toint, fastpipe, fma, div, sqrt, wflags, typ, fmt};

  Reg#(Bool) valid <- mkRegU;
  Reg#(FPInput) inputs <- mkRegU;
  Reg#(Bool) io_out_valid_r <- mkReg(0);
  Reg#(FPResult) io_out_bits_r <- mkRegU;

  MulAddRecFNPipe fma <- mkMulAddRecFNPipe(e, s);
  fma.reset = reset;
  fma.io_validin = valid;
  fma.io_op = inputs.fmaCmd;
  fma.io_roundingMode = inputs.rm;
  fma.io_a = truncate(inputs.in1);
  fma.io_b = truncate(inputs.in2);
  fma.io_c = truncate(inputs.in3);

  Bool cmd_fma = io_in_bits.ren3;
  Bool cmd_addsub = io_in_bits.swap23;
  -- the format's 1.0 and a zero signed as the product
  Bit#(65) one = 2 ** (e + s - 1);
  Bit#(65) zero = (io_in_bits.in1 ^ io_in_bits.in2) & (2 ** (e + s));
  Bit#(TAdd#(TAdd#(e, s), 1)) out = fma.io_out;
  -- sanitizeNaN: clear the quiet bit's neighbour and an exponent bit of a NaN
  Bit#(TAdd#(TAdd#(e, s), 1)) maskedNaN = out & ~(2 ** (s - 1) + 2 ** (e + s - 4));
  Bool isNaN = out[e + s - 1 : e + s - 3] == 7;
  Bit#(65) data = zeroExtend(e == 8 ? out : (isNaN ? maskedNaN : out));

  method Bool io_out_valid = io_out_valid_r;
  method FPResult io_out_bits = io_out_bits_r;

  rule capture (io_in_valid);
    inputs.rm <= io_in_bits.rm;
    inputs.fmaCmd <= io_in_bits.fmaCmd;
    inputs.in1 <= io_in_bits.in1;
    inputs.in2 <= cmd_addsub ? one : io_in_bits.in2;
    inputs.in3 <= cmd_fma || cmd_addsub ? io_in_bits.in3 : zero;
  endrule
  rule result (fma.io_validout);
    io_out_bits_r <= FPResult { data: data, exc: fma.io_exceptionFlags };
  endrule
  rule advance;
    valid <= io_in_valid;
    io_out_valid_r <= fma.io_validout;
  endrule
  rule clear (reset);
    io_out_valid_r <= False;
  endrule
  -- the pipe's combinational stages first, then every register reads the
  -- cycle-start state
  schedule fma.preMul.schedule ≫ fma.postMul.schedule ≫ fma.round.schedule ≫ interfaces
    ≫ (fma.multiplyAdd ∥ fma.normalize ∥ fma.advance ∥ capture ∥ result ∥ advance)
    ≫ fma.clear ≫ clear;
endmodule

xblue module mkFPUFMAPipe_l4_f32 = FPUFMAPipe mkFPUFMAPipe(8, 24);
xblue module mkFPUFMAPipe_l4_f64 = FPUFMAPipe mkFPUFMAPipe(11, 53);

end Examples.Boom.FPU
