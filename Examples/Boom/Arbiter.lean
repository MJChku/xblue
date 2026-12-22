-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import XBlue.BSV
open XBlue

/-
  Arbiters.

  `mkArbiter#(n, t)`: Chisel's `Arbiter(gen, n)`, fixed priority. `t` is a
  Decoupled payload, a struct with a `valid` field and the payload fields
  (`bits`, or `bits_uop` and `bits` when the micro-op travels beside its
  request). The lowest-numbered valid input wins; input i is ready when the
  output is ready and no lower input is valid; the output carries the
  winner (input n-1 when none is valid). Ports are Chisel's: `io_in_<i>_*`,
  `io_in_<i>_ready`, `io_out_*`, `io_out_ready`. The ready outputs are the
  struct `io` (`ArbiterReadys`), whose only field is the vector `in`.

  Generic in `n` through functions of an `Integer` that recurse until a
  static condition stops them (a `?:` on a compile-time condition expands
  only the branch taken).

-/

xblue typedef struct { Bool ready; } ArbiterReady;
xblue typedef struct { Vector#(n, ArbiterReady) «in»; } ArbiterReadys#(numeric type n);

xblue module mkArbiter#(Integer n, type t);
  input Vector#(n, t) io_in;
  input Bool          io_out_ready;

  function Bool valid(Integer i) = validOf(io_in[i]);
  function Bool validOf(t x) = x.valid;
  -- some input below i is valid
  function Bool lowerValid(Integer i) = 0 < i ? valid(i - 1) || lowerValid(i - 1) : False;
  function Bit#(n) readysFrom(Integer i) =
    i < n ? (io_out_ready && !lowerValid(i) ? 2 ** i : 0) | readysFrom(i + 1) : 0;
  -- the first valid input from i on, else the last
  function t winnerFrom(Integer i) =
    i < n - 1 ? (valid(i) ? io_in[i] : winnerFrom(i + 1)) : io_in[n - 1];

  Bit#(n) readys = readysFrom(0);
  -- the winner is valid exactly when some input is
  t       winner = winnerFrom(0);

  method ArbiterReadys#(n) io = readys;
  method t io_out = winner;
  schedule interfaces;
endmodule
