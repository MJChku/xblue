-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.Issue.RRDecode
open XBlue

/-
  BOOM's three FPU micro-op decoders as BOOM writes them (`fpu.scala`:
  `UOPCodeFPUDecoder`, `FMADecoder`; `fdiv.scala`: `UOPCodeFDivDecoder`):
  one row per micro-op code, the control signals in rocket-chip's
  `FPUCtrlSigs` order. `minimize` turns each table into a PLA with Chisel's
  own minimizer (`XBlue/Lib/Pla.lean`, as `DecodeLogic` does) and checks by
  `decide` that the PLA agrees with the table on every code; the modules
  (Decoders.lean, Exec/IntToFP.lean) read their outputs from those PLAs.

  `UOPCodeFPUDecoder`'s `X` is `false.B` in BOOM (not a don't care), so its
  table is fully specified (every unlisted code decodes to 0);
  `UOPCodeFDivDecoder`'s `X` and `FMADecoder`'s default are don't cares,
  filled as Chisel's minimizer fills them.
-/

namespace Examples.Boom.FPU.FpDec
open XBlue.Logic Pat
open Examples.Boom.Issue.RRd (uopFCLASS_S uopFMV_W_X uopFMV_X_W uopFCVT_S_X uopFCVT_X_S uopCMPR_S
  uopFSGNJ_S uopFMINMAX_S uopFADD_S uopFSUB_S uopFMUL_S uopFMADD_S uopFMSUB_S uopFNMADD_S uopFNMSUB_S
  uopFCLASS_D uopFMV_D_X uopFMV_X_D uopFCVT_S_D uopFCVT_D_S uopFCVT_D_X uopFCVT_X_D uopCMPR_D uopFSGNJ_D
  uopFMINMAX_D uopFADD_D uopFSUB_D uopFMUL_D uopFMADD_D uopFMSUB_D uopFNMADD_D uopFNMSUB_D
  uopFDIV_S uopFDIV_D uopFSQRT_S uopFSQRT_D)

abbrev Rows := List (Nat × List Pat)

/-! `UOPCodeFPUDecoder` (fpu.scala). Fields, first highest: ldst, wen, ren1,
    ren2, ren3, swap12, swap23, typeTagIn, typeTagOut, fromint, toint,
    fastpipe, fma, div, sqrt, wflags (one bit each; `S` = 0, `D` = 1). -/
-- one-bit fields: N, Y; the type tags S (single) = 0, D (double) = 1
def N := lit 1 0
def Y := lit 1 1
def S := lit 1 0
def D := lit 1 1
-- `UOPCodeFPUDecoder`'s X is `false.B`: a fixed 0, not a don't care
def Z := lit 1 0

section

def fTable : Rows := [
  --                 ldst wen ren1 ren2 ren3 swap12 swap23 tagIn tagOut fromint toint fastpipe fma div sqrt wflags
  (uopFCLASS_S,  [Z,Z,Y,N,N, N,Z,S,S,N,Y,N, N,N,N,N]),
  (uopFMV_W_X,   [Z,Z,N,N,N, Z,Z,S,D,Y,N,N, N,N,N,N]),
  (uopFMV_X_W,   [Z,Z,Y,N,N, N,Z,D,S,N,Y,N, N,N,N,N]),
  (uopFCVT_S_X,  [Z,Z,N,N,N, Z,Z,S,S,Y,N,N, N,N,N,Y]),
  (uopFCVT_X_S,  [Z,Z,Y,N,N, N,Z,S,S,N,Y,N, N,N,N,Y]),
  (uopCMPR_S,    [Z,Z,Y,Y,N, N,N,S,S,N,Y,N, N,N,N,Y]),
  (uopFSGNJ_S,   [Z,Z,Y,Y,N, N,N,S,S,N,N,Y, N,N,N,N]),
  (uopFMINMAX_S, [Z,Z,Y,Y,N, N,N,S,S,N,N,Y, N,N,N,Y]),
  (uopFADD_S,    [Z,Z,Y,Y,N, N,Y,S,S,N,N,N, Y,N,N,Y]),
  (uopFSUB_S,    [Z,Z,Y,Y,N, N,Y,S,S,N,N,N, Y,N,N,Y]),
  (uopFMUL_S,    [Z,Z,Y,Y,N, N,N,S,S,N,N,N, Y,N,N,Y]),
  (uopFMADD_S,   [Z,Z,Y,Y,Y, N,N,S,S,N,N,N, Y,N,N,Y]),
  (uopFMSUB_S,   [Z,Z,Y,Y,Y, N,N,S,S,N,N,N, Y,N,N,Y]),
  (uopFNMADD_S,  [Z,Z,Y,Y,Y, N,N,S,S,N,N,N, Y,N,N,Y]),
  (uopFNMSUB_S,  [Z,Z,Y,Y,Y, N,N,S,S,N,N,N, Y,N,N,Y])]

def dTable : Rows := [
  (uopFCLASS_D,  [Z,Z,Y,N,N, N,Z,D,D,N,Y,N, N,N,N,N]),
  (uopFMV_D_X,   [Z,Z,N,N,N, Z,Z,D,D,Y,N,N, N,N,N,N]),
  (uopFMV_X_D,   [Z,Z,Y,N,N, N,Z,D,D,N,Y,N, N,N,N,N]),
  (uopFCVT_S_D,  [Z,Z,Y,N,N, N,Z,D,S,N,N,Y, N,N,N,Y]),
  (uopFCVT_D_S,  [Z,Z,Y,N,N, N,Z,S,D,N,N,Y, N,N,N,Y]),
  (uopFCVT_D_X,  [Z,Z,N,N,N, Z,Z,D,D,Y,N,N, N,N,N,Y]),
  (uopFCVT_X_D,  [Z,Z,Y,N,N, N,Z,D,D,N,Y,N, N,N,N,Y]),
  (uopCMPR_D,    [Z,Z,Y,Y,N, N,N,D,D,N,Y,N, N,N,N,Y]),
  (uopFSGNJ_D,   [Z,Z,Y,Y,N, N,N,D,D,N,N,Y, N,N,N,N]),
  (uopFMINMAX_D, [Z,Z,Y,Y,N, N,N,D,D,N,N,Y, N,N,N,Y]),
  (uopFADD_D,    [Z,Z,Y,Y,N, N,Y,D,D,N,N,N, Y,N,N,Y]),
  (uopFSUB_D,    [Z,Z,Y,Y,N, N,Y,D,D,N,N,N, Y,N,N,Y]),
  (uopFMUL_D,    [Z,Z,Y,Y,N, N,N,D,D,N,N,N, Y,N,N,Y]),
  (uopFMADD_D,   [Z,Z,Y,Y,Y, N,N,D,D,N,N,N, Y,N,N,Y]),
  (uopFMSUB_D,   [Z,Z,Y,Y,Y, N,N,D,D,N,N,N, Y,N,N,Y]),
  (uopFNMADD_D,  [Z,Z,Y,Y,Y, N,N,D,D,N,N,N, Y,N,N,Y]),
  (uopFNMSUB_D,  [Z,Z,Y,Y,Y, N,N,D,D,N,N,N, Y,N,N,Y])]

def fpuTable : Table := Table.ofFields 7 (List.replicate 16 1) (List.replicate 16 Z) (fTable ++ dTable)
end

/-! `UOPCodeFDivDecoder` (fdiv.scala), the same sixteen fields, `X` a don't care. -/
section
def fdivRows : Rows := [
  (uopFDIV_S,  [X,X,Y,Y,X, X,X,S,S,X,X,X, X,Y,N,Y]),
  (uopFDIV_D,  [X,X,Y,Y,X, X,X,D,D,X,X,X, X,Y,N,Y]),
  (uopFSQRT_S, [X,X,Y,N,X, X,X,S,S,X,X,X, X,N,Y,Y]),
  (uopFSQRT_D, [X,X,Y,N,X, X,X,D,D,X,X,X, X,N,Y,Y])]

def fdivTable : Table := Table.ofFields 7 (List.replicate 16 1) (List.replicate 16 X) fdivRows
end

/-! `FMADecoder` (fpu.scala): the multiply-add command (bit 0 negates the
    addend, bit 1 the product); default `b??`. -/
def fmaRows : Rows := [
  (uopFADD_S,   [lit 2 0]), (uopFSUB_S,   [lit 2 1]), (uopFMUL_S,   [lit 2 0]),
  (uopFMADD_S,  [lit 2 0]), (uopFMSUB_S,  [lit 2 1]), (uopFNMADD_S, [lit 2 3]), (uopFNMSUB_S, [lit 2 2]),
  (uopFADD_D,   [lit 2 0]), (uopFSUB_D,   [lit 2 1]), (uopFMUL_D,   [lit 2 0]),
  (uopFMADD_D,  [lit 2 0]), (uopFMSUB_D,  [lit 2 1]), (uopFNMADD_D, [lit 2 3]), (uopFNMSUB_D, [lit 2 2])]

def fmaTable : Table := Table.ofFields 7 [2] [X] fmaRows

/-! The PLAs, minimized when this file is elaborated; `*_agrees` checks each
    against its table on all 128 codes. -/
minimize fpuSigs := fpuTable
minimize fdivSigs := fdivTable
minimize fmaCmd := fmaTable

/-- Field `k` (0 = ldst … 15 = wflags) of a sixteen-field control word. -/
def sig {σ : XBlue.Sig} (p : Pla) (c : XBlue.RExpr σ 7) (k : Nat) : XBlue.RExpr σ 1 := bitsE p c (15 - k) 1

section
variable {σ : XBlue.Sig} (c : XBlue.RExpr σ 7)
-- UOPCodeFPUDecoder's outputs (the fields its users read)
def fpuRen2 := sig fpuSigs c 3
def fpuRen3 := sig fpuSigs c 4
def fpuSwap23 := sig fpuSigs c 6
def fpuTagIn := sig fpuSigs c 7
def fpuTagOut := sig fpuSigs c 8
def fpuFromint := sig fpuSigs c 9
def fpuToint := sig fpuSigs c 10
def fpuFastpipe := sig fpuSigs c 11
def fpuFma := sig fpuSigs c 12
def fpuWflags := sig fpuSigs c 15
-- FMADecoder's command
def fmaCmdOf : XBlue.RExpr σ 2 := bitsE fmaCmd c 0 2
end

/-! `UOPCodeFDivDecoder`'s hardware (Decoders.lean) is one constant per
    output, indexed by the code: the codes for which the minimized table gives
    1 (as a sum of products it synthesized one level deeper than BOOM's SV). -/
def fdivTagInCodes : Nat := 0xff40000000000000000000000000  -- 102, 104 (double), and 105..111
def fdivDivCodes : Nat := 0x70000000000000000000000000      -- 101, 102, and 100
def fdivSqrtCodes : Nat := 0xff80000000000000000000000000   -- 103, 104, and 105..111


end Examples.Boom.FPU.FpDec
