-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.MicroOp
import XBlue.Lib.Pla
open XBlue

/-
  BOOM's register-read decode (`register-read-decode.scala`).

  `mkRRDecodes#(lanes, kinds)`: the register-read decode of `lanes` issued
  micro-ops; lane i decodes with table `kinds` digit i: 0 the FP unit, 1 the
  memory unit, 2 the integer unit with jumps, CSRs and mul/div. The tables
  (`RRd`) give the ALU control (`ctrl_*`) by `uopc`, written as BOOM writes
  them (`func-unit-decode.scala`): one row per micro-op, `X` for a field
  the row does not care about. `minimize` turns each into a PLA with
  Chisel's own minimizer (`XBlue/Pla.lean`) and checks it against the table
  by `decide`; the hardware is that sum of products, as in the pinned SV.
  Where a table says `X` (and for the opcodes it does not list, whose
  op1/op2/imm select are `X` by default) the cover decides the value, as
  Chisel's did: e.g. FN 31 for the FP table's 0x46–0x68.
  A load-reserved or AMO address has no immediate; a CSR set/clear of x0 is
  a CSR read.

  `mkRegisterReadDecode#(kind)`: one lane, as Chisel's `RegisterReadDecode`.
-/

namespace Examples.Boom.Issue
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace RRd
open XBlue.Logic Pat

-- micro-op codes (BOOM `consts.scala`)
def uopLD := 1
def uopSTA := 2
def uopSTD := 3
def uopLUI := 4
def uopADDI := 5
def uopANDI := 6
def uopORI := 7
def uopXORI := 8
def uopSLTI := 9
def uopSLTIU := 10
def uopSLLI := 11
def uopSRAI := 12
def uopSRLI := 13
def uopSLL := 14
def uopADD := 15
def uopSUB := 16
def uopSLT := 17
def uopSLTU := 18
def uopAND := 19
def uopOR := 20
def uopXOR := 21
def uopSRA := 22
def uopSRL := 23
def uopBEQ := 24
def uopBNE := 25
def uopBGE := 26
def uopBGEU := 27
def uopBLT := 28
def uopBLTU := 29
def uopCSRRW := 30
def uopCSRRS := 31
def uopCSRRC := 32
def uopCSRRWI := 33
def uopCSRRSI := 34
def uopCSRRCI := 35
def uopJAL := 37
def uopJALR := 38
def uopAUIPC := 39
def uopADDIW := 43
def uopADDW := 44
def uopSUBW := 45
def uopSLLIW := 46
def uopSLLW := 47
def uopSRAIW := 48
def uopSRAW := 49
def uopSRLIW := 50
def uopSRLW := 51
def uopMUL := 52
def uopMULH := 53
def uopMULHU := 54
def uopMULHSU := 55
def uopMULW := 56
def uopDIV := 57
def uopDIVU := 58
def uopREM := 59
def uopREMU := 60
def uopDIVW := 61
def uopDIVUW := 62
def uopREMW := 63
def uopREMUW := 64
def uopAMO_AG := 67
def uopFMV_W_X := 68
def uopFMV_D_X := 69
def uopFMV_X_W := 70
def uopFMV_X_D := 71
def uopFSGNJ_S := 72
def uopFSGNJ_D := 73
def uopFCVT_S_D := 74
def uopFCVT_D_S := 75
def uopFCVT_S_X := 76
def uopFCVT_D_X := 77
def uopFCVT_X_S := 78
def uopFCVT_X_D := 79
def uopCMPR_S := 80
def uopCMPR_D := 81
def uopFCLASS_S := 82
def uopFCLASS_D := 83
def uopFMINMAX_S := 84
def uopFMINMAX_D := 85
def uopFADD_S := 87
def uopFSUB_S := 88
def uopFMUL_S := 89
def uopFADD_D := 90
def uopFSUB_D := 91
def uopFMUL_D := 92
def uopFMADD_S := 93
def uopFMSUB_S := 94
def uopFNMADD_S := 95
def uopFNMSUB_S := 96
def uopFMADD_D := 97
def uopFMSUB_D := 98
def uopFNMADD_D := 99
def uopFNMSUB_D := 100
def uopFDIV_S := 101
def uopFDIV_D := 102
def uopFSQRT_S := 103
def uopFSQRT_D := 104
def uopWFI := 105
def uopERET := 106
def uopSFENCE := 107

-- control fields (BOOM `consts.scala`, rocket-chip `ALU`, `CSR`)
def BR_N := lit 4 0
def BR_NE := lit 4 1
def BR_EQ := lit 4 2
def BR_GE := lit 4 3
def BR_GEU := lit 4 4
def BR_LT := lit 4 5
def BR_LTU := lit 4 6
def BR_J := lit 4 7
def BR_JR := lit 4 8
def FN_X := X
def FN_ADD := lit 5 0
def FN_SL := lit 5 1
def FN_SEQ := lit 5 2
def FN_SNE := lit 5 3
def FN_XOR := lit 5 4
def FN_SR := lit 5 5
def FN_OR := lit 5 6
def FN_AND := lit 5 7
def FN_SUB := lit 5 10
def FN_SRA := lit 5 11
def FN_SLT := lit 5 12
def FN_SLTU := lit 5 14
def FN_DIV := FN_XOR
def FN_DIVU := FN_SR
def FN_REM := FN_OR
def FN_REMU := FN_AND
def FN_MUL := FN_ADD
def FN_MULH := FN_SL
def FN_MULHSU := FN_SEQ
def FN_MULHU := FN_SNE
-- BOOM's DW_X is `true.B`: a fixed 1, not a don't care
def DW_X := lit 1 1
def DW_32 := lit 1 0
def DW_XPR := lit 1 1
def OP1_RS1 := lit 2 0
def OP1_ZERO := lit 2 1
def OP1_PC := lit 2 2
def OP1_X := X
def OP2_RS2 := lit 3 0
def OP2_IMM := lit 3 1
def OP2_ZERO := lit 3 2
def OP2_NEXT := lit 3 3
def OP2_IMMC := lit 3 4
def OP2_X := X
def IS_I := lit 3 0
def IS_S := lit 3 1
def IS_B := lit 3 2
def IS_U := lit 3 3
def IS_J := lit 3 4
def IS_X := X
def CSR_N := lit 3 0
def CSR_I := lit 3 4
def CSR_W := lit 3 5
def CSR_S := lit 3 6
def CSR_C := lit 3 7

/-- Rows of BOOM's register-read decode (`func-unit-decode.scala`), fields
    br_type, op_fcn, fcn_dw, op1_sel, op2_sel, imm_sel, csr_cmd. -/
abbrev Rows := List (Nat × List Pat)

def alu : Rows := [
  (uopLUI,   [BR_N  , FN_ADD , DW_XPR, OP1_ZERO, OP2_IMM , IS_U, CSR_N]),
  (uopADDI,  [BR_N  , FN_ADD , DW_XPR, OP1_RS1 , OP2_IMM , IS_I, CSR_N]),
  (uopANDI,  [BR_N  , FN_AND , DW_XPR, OP1_RS1 , OP2_IMM , IS_I, CSR_N]),
  (uopORI,   [BR_N  , FN_OR  , DW_XPR, OP1_RS1 , OP2_IMM , IS_I, CSR_N]),
  (uopXORI,  [BR_N  , FN_XOR , DW_XPR, OP1_RS1 , OP2_IMM , IS_I, CSR_N]),
  (uopSLTI,  [BR_N  , FN_SLT , DW_XPR, OP1_RS1 , OP2_IMM , IS_I, CSR_N]),
  (uopSLTIU, [BR_N  , FN_SLTU, DW_XPR, OP1_RS1 , OP2_IMM , IS_I, CSR_N]),
  (uopSLLI,  [BR_N  , FN_SL  , DW_XPR, OP1_RS1 , OP2_IMM , IS_I, CSR_N]),
  (uopSRAI,  [BR_N  , FN_SRA , DW_XPR, OP1_RS1 , OP2_IMM , IS_I, CSR_N]),
  (uopSRLI,  [BR_N  , FN_SR  , DW_XPR, OP1_RS1 , OP2_IMM , IS_I, CSR_N]),
  (uopADDIW, [BR_N  , FN_ADD , DW_32 , OP1_RS1 , OP2_IMM , IS_I, CSR_N]),
  (uopSLLIW, [BR_N  , FN_SL  , DW_32 , OP1_RS1 , OP2_IMM , IS_I, CSR_N]),
  (uopSRAIW, [BR_N  , FN_SRA , DW_32 , OP1_RS1 , OP2_IMM , IS_I, CSR_N]),
  (uopSRLIW, [BR_N  , FN_SR  , DW_32 , OP1_RS1 , OP2_IMM , IS_I, CSR_N]),
  (uopADD,   [BR_N  , FN_ADD , DW_XPR, OP1_RS1 , OP2_RS2 , IS_X, CSR_N]),
  (uopSLL,   [BR_N  , FN_SL  , DW_XPR, OP1_RS1 , OP2_RS2 , IS_X, CSR_N]),
  (uopSUB,   [BR_N  , FN_SUB , DW_XPR, OP1_RS1 , OP2_RS2 , IS_X, CSR_N]),
  (uopSLT,   [BR_N  , FN_SLT , DW_XPR, OP1_RS1 , OP2_RS2 , IS_X, CSR_N]),
  (uopSLTU,  [BR_N  , FN_SLTU, DW_XPR, OP1_RS1 , OP2_RS2 , IS_X, CSR_N]),
  (uopAND,   [BR_N  , FN_AND , DW_XPR, OP1_RS1 , OP2_RS2 , IS_X, CSR_N]),
  (uopOR,    [BR_N  , FN_OR  , DW_XPR, OP1_RS1 , OP2_RS2 , IS_X, CSR_N]),
  (uopXOR,   [BR_N  , FN_XOR , DW_XPR, OP1_RS1 , OP2_RS2 , IS_X, CSR_N]),
  (uopSRA,   [BR_N  , FN_SRA , DW_XPR, OP1_RS1 , OP2_RS2 , IS_X, CSR_N]),
  (uopSRL,   [BR_N  , FN_SR  , DW_XPR, OP1_RS1 , OP2_RS2 , IS_X, CSR_N]),
  (uopADDW,  [BR_N  , FN_ADD , DW_32 , OP1_RS1 , OP2_RS2 , IS_X, CSR_N]),
  (uopSUBW,  [BR_N  , FN_SUB , DW_32 , OP1_RS1 , OP2_RS2 , IS_X, CSR_N]),
  (uopSLLW,  [BR_N  , FN_SL  , DW_32 , OP1_RS1 , OP2_RS2 , IS_X, CSR_N]),
  (uopSRAW,  [BR_N  , FN_SRA , DW_32 , OP1_RS1 , OP2_RS2 , IS_X, CSR_N]),
  (uopSRLW,  [BR_N  , FN_SR  , DW_32 , OP1_RS1 , OP2_RS2 , IS_X, CSR_N]),
  (uopBEQ,   [BR_EQ , FN_SUB , DW_XPR, OP1_X   , OP2_X   , IS_B, CSR_N]),
  (uopBNE,   [BR_NE , FN_SUB , DW_XPR, OP1_X   , OP2_X   , IS_B, CSR_N]),
  (uopBGE,   [BR_GE , FN_SLT , DW_XPR, OP1_X   , OP2_X   , IS_B, CSR_N]),
  (uopBGEU,  [BR_GEU, FN_SLTU, DW_XPR, OP1_X   , OP2_X   , IS_B, CSR_N]),
  (uopBLT,   [BR_LT , FN_SLT , DW_XPR, OP1_X   , OP2_X   , IS_B, CSR_N]),
  (uopBLTU,  [BR_LTU, FN_SLTU, DW_XPR, OP1_X   , OP2_X   , IS_B, CSR_N])]

def jmp : Rows := [
  (uopJAL,   [BR_J  , FN_ADD , DW_XPR, OP1_PC  , OP2_NEXT, IS_J, CSR_N]),
  (uopJALR,  [BR_JR , FN_ADD , DW_XPR, OP1_PC  , OP2_NEXT, IS_I, CSR_N]),
  (uopAUIPC, [BR_N  , FN_ADD , DW_XPR, OP1_PC  , OP2_IMM , IS_U, CSR_N])]

def mulDiv : Rows := [
  (uopMUL,    [BR_N , FN_MUL   , DW_XPR, OP1_RS1, OP2_RS2, IS_X, CSR_N]),
  (uopMULH,   [BR_N , FN_MULH  , DW_XPR, OP1_RS1, OP2_RS2, IS_X, CSR_N]),
  (uopMULHU,  [BR_N , FN_MULHU , DW_XPR, OP1_RS1, OP2_RS2, IS_X, CSR_N]),
  (uopMULHSU, [BR_N , FN_MULHSU, DW_XPR, OP1_RS1, OP2_RS2, IS_X, CSR_N]),
  (uopMULW,   [BR_N , FN_MUL   , DW_32 , OP1_RS1, OP2_RS2, IS_X, CSR_N]),
  (uopDIV,    [BR_N , FN_DIV   , DW_XPR, OP1_RS1, OP2_RS2, IS_X, CSR_N]),
  (uopDIVU,   [BR_N , FN_DIVU  , DW_XPR, OP1_RS1, OP2_RS2, IS_X, CSR_N]),
  (uopREM,    [BR_N , FN_REM   , DW_XPR, OP1_RS1, OP2_RS2, IS_X, CSR_N]),
  (uopREMU,   [BR_N , FN_REMU  , DW_XPR, OP1_RS1, OP2_RS2, IS_X, CSR_N]),
  (uopDIVW,   [BR_N , FN_DIV   , DW_32 , OP1_RS1, OP2_RS2, IS_X, CSR_N]),
  (uopDIVUW,  [BR_N , FN_DIVU  , DW_32 , OP1_RS1, OP2_RS2, IS_X, CSR_N]),
  (uopREMW,   [BR_N , FN_REM   , DW_32 , OP1_RS1, OP2_RS2, IS_X, CSR_N]),
  (uopREMUW,  [BR_N , FN_REMU  , DW_32 , OP1_RS1, OP2_RS2, IS_X, CSR_N])]

def mem : Rows := [
  (uopLD,     [BR_N , FN_ADD , DW_XPR, OP1_RS1 , OP2_IMM , IS_I, CSR_N]),
  (uopSTA,    [BR_N , FN_ADD , DW_XPR, OP1_RS1 , OP2_IMM , IS_S, CSR_N]),
  (uopSTD,    [BR_N , FN_X   , DW_X  , OP1_RS1 , OP2_RS2 , IS_X, CSR_N]),
  (uopSFENCE, [BR_N , FN_X   , DW_X  , OP1_RS1 , OP2_RS2 , IS_X, CSR_N]),
  (uopAMO_AG, [BR_N , FN_ADD , DW_XPR, OP1_RS1 , OP2_ZERO, IS_X, CSR_N])]

def csr : Rows := [
  (uopCSRRW,  [BR_N , FN_ADD , DW_XPR, OP1_RS1 , OP2_ZERO, IS_I, CSR_W]),
  (uopCSRRS,  [BR_N , FN_ADD , DW_XPR, OP1_RS1 , OP2_ZERO, IS_I, CSR_S]),
  (uopCSRRC,  [BR_N , FN_ADD , DW_XPR, OP1_RS1 , OP2_ZERO, IS_I, CSR_C]),
  (uopCSRRWI, [BR_N , FN_ADD , DW_XPR, OP1_ZERO, OP2_IMMC, IS_I, CSR_W]),
  (uopCSRRSI, [BR_N , FN_ADD , DW_XPR, OP1_ZERO, OP2_IMMC, IS_I, CSR_S]),
  (uopCSRRCI, [BR_N , FN_ADD , DW_XPR, OP1_ZERO, OP2_IMMC, IS_I, CSR_C]),
  (uopWFI,    [BR_N , FN_ADD , DW_XPR, OP1_ZERO, OP2_IMMC, IS_I, CSR_I]),
  (uopERET,   [BR_N , FN_ADD , DW_XPR, OP1_ZERO, OP2_IMMC, IS_I, CSR_I])]

/-- Every FP row is the same: the FP unit takes no ALU control. -/
def fpRow (u : Nat) : Nat × List Pat := (u, [BR_N, FN_X, DW_X, OP1_X, OP2_X, IS_X, CSR_N])

def fpu : Rows := List.map fpRow [
  uopFCLASS_S, uopFCLASS_D, uopFMV_X_W, uopFMV_X_D, uopFSGNJ_S, uopFSGNJ_D,
  uopFCVT_S_D, uopFCVT_D_S, uopFCVT_S_X, uopFCVT_D_X, uopFCVT_X_S, uopFCVT_X_D,
  uopCMPR_S, uopCMPR_D, uopFMINMAX_S, uopFMINMAX_D,
  uopFADD_S, uopFSUB_S, uopFMUL_S, uopFADD_D, uopFSUB_D, uopFMUL_D,
  uopFMADD_S, uopFMSUB_S, uopFNMADD_S, uopFNMSUB_S, uopFMADD_D, uopFMSUB_D, uopFNMADD_D, uopFNMSUB_D]

def fdiv : Rows := List.map fpRow [uopFDIV_S, uopFDIV_D, uopFSQRT_S, uopFSQRT_D]

def ifmv : Rows := List.map fpRow [uopFMV_W_X, uopFMV_D_X, uopFCVT_S_X, uopFCVT_D_X]

def default : List Pat := [BR_N, FN_ADD, DW_X, OP1_X, OP2_X, IS_X, CSR_N]

/-- The control word of a decode table: br_type (bits 20–17), op_fcn
    (16–12), fcn_dw (11), op1_sel (10–9), op2_sel (8–6), imm_sel (5–3),
    csr_cmd (2–0). -/
def table (rows : Rows) : Table := Table.ofFields 7 [4, 5, 1, 2, 3, 3, 3] default rows


/-! The three tables, minimized when this file is elaborated (Chisel's QMC,
    `XBlue.Logic.qmc`); `*_agrees` checks each PLA against its table. -/

-- lane kind 0: the FP unit (FPU and divide/sqrt)
minimize fpCtrl := table (alu ++ fpu ++ fdiv)
-- lane kind 1: the memory unit
minimize memCtrl := table (alu ++ mem)
-- lane kind 2: the integer unit with jumps, mul/div, CSRs and int-to-FP moves
minimize intCtrl := table (alu ++ jmp ++ mulDiv ++ csr ++ ifmv)

/-! The fields of a control word, as expressions of the micro-op code. -/
section
variable {S : XBlue.Sig} (p : Pla) (c : XBlue.RExpr S 7)
def brTypeOf : XBlue.RExpr S 4 := bitsE p c 17 4
def opFcnOf : XBlue.RExpr S 5 := bitsE p c 12 5
def fcnDwOf : XBlue.RExpr S 1 := bitsE p c 11 1
def op1SelOf : XBlue.RExpr S 2 := bitsE p c 9 2
def op2SelOf : XBlue.RExpr S 3 := bitsE p c 6 3
def immSelOf : XBlue.RExpr S 3 := bitsE p c 3 3
def csrCmdOf : XBlue.RExpr S 3 := bitsE p c 0 3
end

end RRd

xblue module mkRRDecodes#(Integer lanes, Integer kinds);
  input Vector#(lanes, MicroOp) io_iss_uops;

  -- `x` in table `want` only (chosen when the module is built)
  function Bool on(Integer k, Integer want, Bool x) = k == want ? x : False;
  -- The control fields by table (0 FP, 1 memory, 2 integer).
  function Bit#(4) brType(Integer k, Bit#(7) c) =
    k == 0 ? RRd.brTypeOf(RRd.fpCtrl, c) : k == 1 ? RRd.brTypeOf(RRd.memCtrl, c) : RRd.brTypeOf(RRd.intCtrl, c);
  function Bit#(2) op1Sel(Integer k, Bit#(7) c) =
    k == 0 ? RRd.op1SelOf(RRd.fpCtrl, c) : k == 1 ? RRd.op1SelOf(RRd.memCtrl, c) : RRd.op1SelOf(RRd.intCtrl, c);
  function Bit#(3) op2Sel(Integer k, Bit#(7) c) =
    k == 0 ? RRd.op2SelOf(RRd.fpCtrl, c) : k == 1 ? RRd.op2SelOf(RRd.memCtrl, c) : RRd.op2SelOf(RRd.intCtrl, c);
  function Bit#(3) immSel(Integer k, Bit#(7) c) =
    k == 0 ? RRd.immSelOf(RRd.fpCtrl, c) : k == 1 ? RRd.immSelOf(RRd.memCtrl, c) : RRd.immSelOf(RRd.intCtrl, c);
  function Bit#(5) opFcn(Integer k, Bit#(7) c) =
    k == 0 ? RRd.opFcnOf(RRd.fpCtrl, c) : k == 1 ? RRd.opFcnOf(RRd.memCtrl, c) : RRd.opFcnOf(RRd.intCtrl, c);
  function Bool fcnDw(Integer k, Bit#(7) c) =
    k == 0 ? RRd.fcnDwOf(RRd.fpCtrl, c) : k == 1 ? RRd.fcnDwOf(RRd.memCtrl, c) : RRd.fcnDwOf(RRd.intCtrl, c);
  -- CSR command: I 4, W 5, S 6, C 7; R 2 for an S or C that leaves x0 alone
  function Bit#(3) csrTable(Integer k, Bit#(7) c) =
    k == 0 ? RRd.csrCmdOf(RRd.fpCtrl, c) : k == 1 ? RRd.csrCmdOf(RRd.memCtrl, c) : RRd.csrCmdOf(RRd.intCtrl, c);
  function Bit#(3) csrCmd(Integer k, Bit#(7) c, Bit#(6) prs1) =
    on(k, 2, c inside {7'h1f, 7'h22, 7'h20, 7'h23}) && prs1 == 0 ? 2 : csrTable(k, c);

  function MicroOp decode(Integer k, MicroOp u) =
    (u & ~MicroOp { imm_packed: 20'hfffff })
    | MicroOp {
        ctrl_br_type: brType(k, u.uopc), ctrl_op1_sel: op1Sel(k, u.uopc), ctrl_op2_sel: op2Sel(k, u.uopc),
        ctrl_imm_sel: immSel(k, u.uopc), ctrl_op_fcn: opFcn(k, u.uopc), ctrl_fcn_dw: fcnDw(k, u.uopc),
        ctrl_csr_cmd: csrCmd(k, u.uopc, u.prs1),
        ctrl_is_load: u.uopc == 7'h01,
        ctrl_is_sta: u.uopc == 7'h02 || u.uopc == 7'h43,
        ctrl_is_std: u.uopc == 7'h03 || (u.uopc == 7'h02 || u.uopc == 7'h43) && u.lrs2_rtype == 0,
        imm_packed: u.uopc == 7'h43 || u.uopc == 7'h01 && u.mem_cmd == 5'h06 ? 0 : u.imm_packed };

  -- lane i decodes with table hex digit i of `kinds`
  method MicroOp rrdUop(Integer i) = decode(kinds / 16 ** i - 16 * (kinds / 16 ** (i + 1)), io_iss_uops[i]);
endmodule

xblue module mkRegisterReadDecode#(Integer kind);
  input Bool io_iss_valid;
  input MicroOp io_iss_uop except {ctrl_br_type, ctrl_op1_sel, ctrl_op2_sel, ctrl_imm_sel,
    ctrl_op_fcn, ctrl_fcn_dw, ctrl_csr_cmd, ctrl_is_load, ctrl_is_sta, ctrl_is_std,
    iw_p1_poisoned, iw_p2_poisoned};
  RRDecodes d <- mkRRDecodes(1, kind);
  d.io_iss_uops = io_iss_uop;
  method Bool io_rrd_valid = io_iss_valid;
  method MicroOp io_rrd_uop = d.rrdUop(0) except {iw_p1_poisoned, iw_p2_poisoned};
  schedule interfaces;
endmodule

xblue module mkRegisterReadDecode = RegisterReadDecode mkRegisterReadDecode(0);
xblue module mkRegisterReadDecode_1 = RegisterReadDecode mkRegisterReadDecode(1);
xblue module mkRegisterReadDecode_2 = RegisterReadDecode mkRegisterReadDecode(2);

end Examples.Boom.Issue
