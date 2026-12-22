-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.FPU.Round
open XBlue

/-
  HardFloat's double-precision divide and square root
  (DivSqrtRecF64_mulAddZ31): an iterative unit that borrows an external
  54 x 54 multiply-add (Mul54, three stages) for a Newton-Raphson
  refinement, after a 9 x 9 multiply-add of its own computes the first
  approximation from piecewise-linear (division) or quadratic (square root)
  tables.

  Operations move through three stages PA, PB, PC; special cases (NaN,
  infinity, zero operands) skip the iteration. Cycle counters A, B, C, E
  count down through each stage's steps; `cyc_B7_sqrt` is the cycle where
  counter B is 7, used by square roots. The mul-add's operands are an OR
  of terms, each enabled on the cycle that uses it.

  Only this one format exists in HardFloat, so the module is not generic.
-/

namespace Examples.Boom.FPU
set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- what each stage carries for every operation, special or not
xblue typedef struct {
  Bool sqrtOp; Bool majorExc; Bool isNaN; Bool isInf; Bool isZero; Bool sign;
} DivSqrtFlags;

xblue module mkDivSqrtRecF64ToRaw_mulAddZ31;
  input Bool reset;
  input Bool io_inValid;
  input Bool io_sqrtOp;
  input Bit#(65) io_a;
  input Bit#(65) io_b;
  input Bit#(3) io_roundingMode;
  input Bit#(105) io_mulAddResult_3;

  Reg#(Bit#(3)) cycleNum_A <- mkReg(0);
  Reg#(Bit#(4)) cycleNum_B <- mkReg(0);
  Reg#(Bit#(3)) cycleNum_C <- mkReg(0);
  Reg#(Bit#(3)) cycleNum_E <- mkReg(0);
  Reg#(Bool) valid_PA <- mkReg(0);
  Reg#(Bool) valid_PB <- mkReg(0);
  Reg#(Bool) valid_PC <- mkReg(0);
  Reg#(DivSqrtFlags) flags_PA <- mkRegU;
  Reg#(DivSqrtFlags) flags_PB <- mkRegU;
  Reg#(DivSqrtFlags) flags_PC <- mkRegU;
  Reg#(Bit#(13)) sExp_PA <- mkRegU;
  Reg#(Bit#(13)) sExp_PB <- mkRegU;
  Reg#(Bit#(13)) sExp_PC <- mkRegU;
  Reg#(Bit#(52)) fractA_PA <- mkRegU;
  Reg#(Bool) bit0FractA_PB <- mkRegU;
  Reg#(Bool) bit0FractA_PC <- mkRegU;
  Reg#(Bit#(52)) fractB_PA <- mkRegU;
  Reg#(Bit#(52)) fractB_PB <- mkRegU;
  Reg#(Bit#(52)) fractB_PC <- mkRegU;
  Reg#(Bit#(3)) roundingMode_PA <- mkRegU;
  Reg#(Bit#(3)) roundingMode_PB <- mkRegU;
  Reg#(Bit#(3)) roundingMode_PC <- mkRegU;
  -- the first approximation (stage A)
  Reg#(Bit#(9)) fractR0_A <- mkRegU;
  Reg#(Bit#(10)) hiSqrR0_A_sqrt <- mkRegU;
  Reg#(Bit#(21)) partNegSigma0_A <- mkRegU;
  Reg#(Bit#(9)) nextMulAdd9A_A <- mkRegU;
  Reg#(Bit#(9)) nextMulAdd9B_A <- mkRegU;
  -- the refinement (stages B, C) and the remainder test (E)
  Reg#(Bit#(17)) ER1_B_sqrt <- mkRegU;
  Reg#(Bit#(32)) ESqrR1_B_sqrt <- mkRegU;
  Reg#(Bit#(58)) sigX1_B <- mkRegU;
  Reg#(Bit#(33)) sqrSigma1_C <- mkRegU;
  Reg#(Bit#(58)) sigXN_C <- mkRegU;
  Reg#(Bit#(31)) u_C_sqrt <- mkRegU;
  Reg#(Bool) E_E_div <- mkRegU;
  Reg#(Bit#(54)) sigT_E <- mkRegU;
  Reg#(Bool) isNegRemT_E <- mkRegU;
  Reg#(Bool) isZeroRemT_E <- mkRegU;

  -- values read in many places are held in wires (the emitted SV is a tree)
  Wire#(Bool) ready_PB <- mkDWire(0);
  Wire#(Bool) ready_PC <- mkDWire(0);
  Wire#(Bool) leaving_PA <- mkDWire(0);
  Wire#(Bool) leaving_PB <- mkDWire(0);
  Wire#(Bool) leaving_PC <- mkDWire(0);
  Wire#(Bool) inReady_div <- mkDWire(0);
  Wire#(Bool) inReady_sqrt <- mkDWire(0);
  Wire#(Bool) entering_PA_normalCase_div <- mkDWire(0);
  Wire#(Bool) entering_PA_normalCase_sqrt <- mkDWire(0);
  Wire#(DivSqrtFlags) flags_S <- mkDWire(0);
  Wire#(Bool) normalCase_S <- mkDWire(0);
  Wire#(Bit#(25)) mulAdd9C_A <- mkDWire(0);
  Wire#(Bit#(25)) mulAdd9Out_A <- mkDWire(0);
  Wire#(Bit#(54)) zComplSigT_C1 <- mkDWire(0);

  -- the cycle of each step
  Bool cyc_A6_sqrt = cycleNum_A == 6;
  Bool cyc_A5_sqrt = cycleNum_A == 5;
  Bool cyc_A4_sqrt = cycleNum_A == 4;
  Bool cyc_A4 = cyc_A4_sqrt || entering_PA_normalCase_div;
  Bool cyc_A3 = cycleNum_A == 3;
  Bool cyc_A2 = cycleNum_A == 2;
  Bool cyc_A1 = cycleNum_A == 1;
  Bool cyc_A3_div = cyc_A3 && !flags_PA.sqrtOp;
  Bool cyc_A1_div = cyc_A1 && !flags_PA.sqrtOp;
  Bool cyc_A1_sqrt = cyc_A1 && flags_PA.sqrtOp;
  Bool cyc_B10_sqrt = cycleNum_B == 10;
  Bool cyc_B9_sqrt = cycleNum_B == 9;
  Bool cyc_B8_sqrt = cycleNum_B == 8;
  Bool cyc_B7_sqrt = cycleNum_B == 7;
  Bool cyc_B6 = cycleNum_B == 6;
  Bool cyc_B5 = cycleNum_B == 5;
  Bool cyc_B4 = cycleNum_B == 4;
  Bool cyc_B3 = cycleNum_B == 3;
  Bool cyc_B2 = cycleNum_B == 2;
  Bool cyc_B1 = cycleNum_B == 1;
  Bool cyc_B6_div = cyc_B6 && valid_PA && !flags_PA.sqrtOp;
  Bool cyc_B2_div = cyc_B2 && !flags_PB.sqrtOp;
  Bool cyc_B6_sqrt = cyc_B6 && valid_PB && flags_PB.sqrtOp;
  Bool cyc_B5_sqrt = cyc_B5 && valid_PB && flags_PB.sqrtOp;
  Bool cyc_B4_sqrt = cyc_B4 && valid_PB && flags_PB.sqrtOp;
  Bool cyc_B3_sqrt = cyc_B3 && flags_PB.sqrtOp;
  Bool cyc_B2_sqrt = cyc_B2 && flags_PB.sqrtOp;
  Bool cyc_B1_sqrt = cyc_B1 && flags_PB.sqrtOp;
  Bool cyc_C6_sqrt = cycleNum_C == 6;
  Bool cyc_C5 = cycleNum_C == 5;
  Bool cyc_C4 = cycleNum_C == 4;
  Bool cyc_C3 = cycleNum_C == 3;
  Bool cyc_C2 = cycleNum_C == 2;
  Bool cyc_C1 = cycleNum_C == 1;
  Bool cyc_C1_div = cyc_C1 && !flags_PC.sqrtOp;
  Bool cyc_C4_sqrt = cyc_C4 && flags_PB.sqrtOp;
  Bool cyc_C1_sqrt = cyc_C1 && flags_PC.sqrtOp;
  Bool cyc_E3 = cycleNum_E == 3;
  Bool cyc_E2 = cycleNum_E == 2;

  function Bool normalCase(DivSqrtFlags f) = !f.isNaN && !f.isInf && !f.isZero;
  Bool normalCase_PA = normalCase(flags_PA);
  Bool normalCase_PB = normalCase(flags_PB);
  Bool valid_normalCase_leaving_PA = (cyc_B4 && valid_PA && !flags_PA.sqrtOp) || cyc_B7_sqrt;
  Bool valid_leaving_PA = normalCase_PA ? valid_normalCase_leaving_PA : ready_PB;
  Bool ready_PA = !valid_PA || valid_leaving_PA;
  Bool valid_leaving_PB = normalCase_PB ? cyc_C3 : ready_PC;
  Bool valid_leaving_PC = !normalCase(flags_PC) || cycleNum_E == 1;

  -- a new operation (stage S)
  RawFloatFromRecFN rawA_S <- mkRawFloatFromRecFN(11, 53);
  RawFloatFromRecFN rawB_S <- mkRawFloatFromRecFN(11, 53);
  rawA_S.io_in = io_a;
  rawB_S.io_in = io_b;
  RawFloat#(11, 53) rawA = rawA_S.out;
  RawFloat#(11, 53) rawB = rawB_S.out;
  Bool cyc_S_div = inReady_div && io_inValid && !io_sqrtOp;
  Bool cyc_S_sqrt = inReady_sqrt && io_inValid && io_sqrtOp;
  Bool cyc_S = cyc_S_div || cyc_S_sqrt;
  Bool notSigNaNIn_invalidExc_S_div = (rawA.isZero && rawB.isZero) || (rawA.isInf && rawB.isInf);
  Bool notSigNaNIn_invalidExc_S_sqrt = !rawB.isNaN && !rawB.isZero && rawB.sign;
  Bool specialCaseA_S = rawA.isNaN || rawA.isInf || rawA.isZero;
  Bool specialCaseB_S = rawB.isNaN || rawB.isInf || rawB.isZero;
  Bool normalCase_S_div = !specialCaseA_S && !specialCaseB_S;
  Bool normalCase_S_sqrt = !specialCaseB_S && !rawB.sign;
  Bit#(14) sExpQuot_S_div = zeroExtend(rawA.sExp) + {{3{io_b[63]}}, ~io_b[62 : 52]};
  Bit#(13) sSatExpQuot_S_div = {sgt(sExpQuot_S_div, 14'hDFF) ? 4'd6 : sExpQuot_S_div[12 : 9], sExpQuot_S_div[8 : 0]};

  Bool entering_PA_normalCase = entering_PA_normalCase_div || entering_PA_normalCase_sqrt;
  Bool entering_PA = entering_PA_normalCase || (cyc_S && (valid_PA || !ready_PB));
  Bool entering_PB_normalCase = valid_PA && normalCase_PA && valid_normalCase_leaving_PA;
  Bool entering_PB = (cyc_S && !normalCase_S && !valid_PA && (leaving_PB || (!valid_PB && !ready_PC)))
    || leaving_PA;
  Bool entering_PC_normalCase = valid_PB && normalCase_PB && cyc_C3;
  Bool entering_PC = (cyc_S && !normalCase_S && !valid_PA && !valid_PB && ready_PC) || leaving_PB;

  -- stage A: the 9 x 9 multiply-add, seeded from tables by the top bits of b
  Bit#(3) linPiece = io_b[51 : 49];
  Bit#(2) quadPiece = io_b[52 : 51];
  Bit#(14) zFractB_A4_div = entering_PA_normalCase_div ? io_b[48 : 35] : 0;
  Bit#(9) zFractB_A7_sqrt = entering_PA_normalCase_sqrt ? io_b[50 : 42] : 0;
  Bit#(9) zK1_A4_div = !entering_PA_normalCase_div ? 0 : (unique case
    linPiece == 0 : 9'h1C7; linPiece == 1 : 9'h16C; linPiece == 2 : 9'h12A; linPiece == 3 : 9'h0F8;
    linPiece == 4 : 9'h0D2; linPiece == 5 : 9'h0B4; linPiece == 6 : 9'h09C; default : 9'h089; endcase);
  Bit#(12) zComplFractK0_A4_div = !entering_PA_normalCase_div ? 0 : (unique case
    linPiece == 0 : 12'h01C; linPiece == 1 : 12'h3A2; linPiece == 2 : 12'h675; linPiece == 3 : 12'h8C6;
    linPiece == 4 : 12'hAB4; linPiece == 5 : 12'hC56; linPiece == 6 : 12'hDBD; default : 12'hEF4; endcase);
  Bit#(9) zK2_A7_sqrt = !entering_PA_normalCase_sqrt ? 0 : (unique case
    quadPiece == 0 : 9'h1C8; quadPiece == 1 : 9'h0C1; quadPiece == 2 : 9'h143; default : 9'h089; endcase);
  Bit#(10) zComplK1_A7_sqrt = !entering_PA_normalCase_sqrt ? 0 : (unique case
    quadPiece == 0 : 10'h02F; quadPiece == 1 : 10'h1DF; quadPiece == 2 : 10'h14D; default : 10'h27E; endcase);
  Bit#(2) quadPiece_A6 = {sExp_PA[0], fractB_PA[51]};
  Bit#(13) zComplFractK0_A6_sqrt = !cyc_A6_sqrt ? 0 : (unique case
    quadPiece_A6 == 0 : 13'h001A; quadPiece_A6 == 1 : 13'h0BCA; quadPiece_A6 == 2 : 13'h12D3;
    default : 13'h1B17; endcase);

  Bit#(9) mulAdd9A_A = zFractB_A4_div[13 : 5] | zK2_A7_sqrt | (cyc_S ? 0 : nextMulAdd9A_A);
  Bit#(9) mulAdd9B_A = zK1_A4_div | zFractB_A7_sqrt | (cyc_S ? 0 : nextMulAdd9B_A);
  Bit#(19) loMulAdd9Out_A = zeroExtend(mulWide(mulAdd9A_A, mulAdd9B_A))
    + zeroExtend(mulAdd9C_A[17 : 0]);

  Bit#(9) zFractR0_A6_sqrt = cyc_A6_sqrt && mulAdd9Out_A[19] ? ~mulAdd9Out_A[18 : 10] : 0;
  Bit#(19) sqrR0_A5_sqrt = sExp_PA[0] ? mulAdd9Out_A[18 : 0] : mulAdd9Out_A[19 : 1];
  Bit#(9) zFractR0_A4_div = entering_PA_normalCase_div && mulAdd9Out_A[20] ? ~mulAdd9Out_A[19 : 11] : 0;
  Bit#(16) r1_A1 = (flags_PA.sqrtOp ? zeroExtend(mulAdd9Out_A[24 : 10]) : mulAdd9Out_A[24 : 9]) | 16'h8000;
  Bit#(17) ER1_A1_sqrt = sExp_PA[0] ? {r1_A1, 1'b0} : {1'b0, r1_A1};

  -- the 54 x 54 multiply-add's operands
  Bit#(46) zSigma1_B4 = cyc_B4 ? ~io_mulAddResult_3[90 : 45] : 0;
  Bit#(53) mulAddA_hi = (cyc_A1_sqrt ? {ER1_A1_sqrt, 36'd0} : 0)
    | (cyc_B7_sqrt || cyc_A1_div ? {1'b1, fractB_PA} : 0)
    | (cyc_B6_div ? {1'b1, fractA_PA} : 0)
    | zeroExtend(zSigma1_B4[45 : 12])
    | (cyc_B3 || cyc_C6_sqrt ? zeroExtend(io_mulAddResult_3[104 : 59]) : 0)
    | (cyc_C4 && !flags_PB.sqrtOp ? zeroExtend({sigXN_C[57 : 25], 13'd0}) : 0)
    | (cyc_C4_sqrt ? zeroExtend({u_C_sqrt, 15'd0}) : 0)
    | (cyc_C1_div ? {1'b1, fractB_PC} : 0);
  Bit#(54) mulAddA = zeroExtend(mulAddA_hi) | (cyc_C1_sqrt ? ~io_mulAddResult_3[104 : 51] : 0);
  Bit#(54) mulAddB = (cyc_A1 ? {2'd0, r1_A1, 36'd0} : 0)
    | (cyc_B7_sqrt ? zeroExtend({ESqrR1_B_sqrt, 19'd0}) : 0)
    | (cyc_B6_sqrt ? zeroExtend({ER1_B_sqrt, 36'd0}) : 0)
    | zeroExtend(zSigma1_B4)
    | (cyc_C6_sqrt ? zeroExtend(sqrSigma1_C[30 : 1]) : 0)
    | (cyc_C4 ? zeroExtend(sqrSigma1_C) : 0)
    | zComplSigT_C1;
  Bit#(2) sqrtRemBits = (sExp_PC[0] ? {fractB_PC[0], 1'b0} : {fractB_PC[1] ^ fractB_PC[0], fractB_PC[0]})
    ^ {!sigT_E[0], 1'b0};
  Bit#(105) mulAddC = (cyc_B1 ? {sigX1_B, 47'd0} : 0)
    | (cyc_C6_sqrt ? zeroExtend({sigX1_B, 46'd0}) : 0)
    | (cyc_C4_sqrt || cyc_C2 ? {sigXN_C, 47'd0} : 0)
    | (cyc_E3 && !flags_PC.sqrtOp && !E_E_div ? zeroExtend({bit0FractA_PC, 53'd0}) : 0)
    | (cyc_E3 && flags_PC.sqrtOp ? zeroExtend({sqrtRemBits, 54'd0}) : 0);
  Bool latchMulAddA = cyc_A1 || cyc_B7_sqrt || cyc_B6_div || cyc_B4 || cyc_B3 || cyc_C6_sqrt
    || cyc_C4 || cyc_C1;
  Bool latchMulAddB = cyc_A1 || cyc_B7_sqrt || cyc_B6_sqrt || cyc_B4 || cyc_C6_sqrt || cyc_C4 || cyc_C1;
  Bit#(4) usingMulAdd = {
    cyc_A4 || cyc_A3_div || cyc_A1_div || cyc_B10_sqrt || cyc_B9_sqrt || cyc_B7_sqrt || cyc_B6
      || cyc_B5_sqrt || cyc_B3_sqrt || cyc_B2_div || cyc_B1_sqrt || cyc_C4,
    cyc_A3 || (cyc_A2 && !flags_PA.sqrtOp) || cyc_B9_sqrt || cyc_B8_sqrt || cyc_B6 || cyc_B5
      || cyc_B4_sqrt || cyc_B2_sqrt || (cyc_B1 && !flags_PB.sqrtOp) || cyc_C6_sqrt || cyc_C3,
    cyc_A2 || cyc_A1_div || cyc_B8_sqrt || cyc_B7_sqrt || cyc_B5 || cyc_B4 || cyc_B3_sqrt
      || cyc_B1_sqrt || cyc_C5 || cyc_C2,
    latchMulAddA || cyc_B6 || cyc_B2_sqrt};

  -- the raw result
  Bit#(13) sExpOut = (!flags_PC.sqrtOp && E_E_div ? sExp_PC : 0)
    | (flags_PC.sqrtOp || E_E_div ? 0 : sExp_PC + 1)
    | (flags_PC.sqrtOp ? {sExp_PC[12], sExp_PC[12 : 1]} + 13'h400 : 0);
  Bool roundDown = flags_PC.sqrtOp ? !isNegRemT_E && !isZeroRemT_E : isNegRemT_E;
  Bit#(55) sigTOut = roundDown ? zeroExtend(sigT_E) : zeroExtend(sigT_E) + 1;
  Bit#(56) sigOut = {sigTOut, !isZeroRemT_E};

  method Bool io_inReady_div = inReady_div;
  method Bool io_inReady_sqrt = inReady_sqrt;
  method Bit#(4) io_usingMulAdd = usingMulAdd;
  method Bool io_latchMulAddA_0 = latchMulAddA;
  method Bit#(54) io_mulAddA_0 = mulAddA;
  method Bool io_latchMulAddB_0 = latchMulAddB;
  method Bit#(54) io_mulAddB_0 = mulAddB;
  method Bit#(105) io_mulAddC_2 = mulAddC;
  method Bool io_rawOutValid_div = leaving_PC && !flags_PC.sqrtOp;
  method Bool io_rawOutValid_sqrt = leaving_PC && flags_PC.sqrtOp;
  method Bit#(3) io_roundingModeOut = roundingMode_PC;
  method Bool io_invalidExc = flags_PC.majorExc && flags_PC.isNaN;
  method Bool io_infiniteExc = flags_PC.majorExc && !flags_PC.isNaN;
  method RawFloat#(11, 55) io_rawOut =
    {flags_PC.isNaN, flags_PC.isInf, flags_PC.isZero, flags_PC.sign, sExpOut, sigOut};

  -- combinational: handshakes (PC, PB, PA: each reads the one after it), then
  -- the new operation, then the multiply-adds. A rule does not see its own
  -- wire writes, so a wire is read only by later rules.
  rule handshake;
    ready_PC <= !valid_PC || valid_leaving_PC;
    leaving_PC <= valid_PC && valid_leaving_PC;
  endrule
  rule handshakePB;
    leaving_PB <= valid_PB && valid_leaving_PB;
    ready_PB <= !valid_PB || valid_leaving_PB;
  endrule
  rule handshakePA;
    leaving_PA <= valid_PA && valid_leaving_PA;
    inReady_div <= ready_PA && !cyc_B7_sqrt && !cyc_B6_sqrt && !cyc_B5_sqrt && !cyc_B4_sqrt
      && !cyc_B3 && !cyc_B2 && !cyc_B1_sqrt && !cyc_C5 && !cyc_C4;
    inReady_sqrt <= ready_PA && !cyc_B6_sqrt && !cyc_B5_sqrt && !cyc_B4_sqrt && !cyc_B2_div
      && !cyc_B1_sqrt;
  endrule
  rule accept;
    entering_PA_normalCase_div <= cyc_S_div && normalCase_S_div;
    entering_PA_normalCase_sqrt <= cyc_S_sqrt && normalCase_S_sqrt;
    normalCase_S <= io_sqrtOp ? normalCase_S_sqrt : normalCase_S_div;
    flags_S <= DivSqrtFlags {
      sqrtOp: io_sqrtOp,
      majorExc: io_sqrtOp ? rawB_S.isSigNaN || notSigNaNIn_invalidExc_S_sqrt
        : rawA_S.isSigNaN || rawB_S.isSigNaN || notSigNaNIn_invalidExc_S_div
          || (!rawA.isNaN && !rawA.isInf && rawB.isZero),
      isNaN: io_sqrtOp ? rawB.isNaN || notSigNaNIn_invalidExc_S_sqrt
        : rawA.isNaN || rawB.isNaN || notSigNaNIn_invalidExc_S_div,
      isInf: io_sqrtOp ? rawB.isInf : rawA.isInf || rawB.isZero,
      isZero: io_sqrtOp ? rawB.isZero : rawA.isZero || rawB.isInf,
      sign: (!io_sqrtOp && rawA.sign) ^ rawB.sign };
  endrule
  rule mulAdd9C;
    mulAdd9C_A <= zeroExtend({zComplK1_A7_sqrt, {10{entering_PA_normalCase_sqrt}}})
      | zeroExtend({cyc_A6_sqrt, zComplFractK0_A6_sqrt, {6{cyc_A6_sqrt}}})
      | zeroExtend({entering_PA_normalCase_div, zComplFractK0_A4_div, {8{entering_PA_normalCase_div}}})
      | (cyc_A5_sqrt ? zeroExtend({1'b0, fractR0_A, 10'd0} + 20'h40000) : 0)
      | (cyc_A4_sqrt && !hiSqrR0_A_sqrt[9] ? 25'h400 : 0)
      | ((cyc_A4_sqrt && hiSqrR0_A_sqrt[9]) || cyc_A3_div ? zeroExtend(fractB_PA[46 : 26] + 21'h400) : 0)
      | ((cyc_A3 && flags_PA.sqrtOp) || cyc_A2 ? zeroExtend(partNegSigma0_A) : 0)
      | (cyc_A1_sqrt ? {fractR0_A, 16'd0} : 0)
      | (cyc_A1_div ? zeroExtend({fractR0_A, 15'd0}) : 0);
  endrule
  rule mulAdd9;
    mulAdd9Out_A <= {loMulAdd9Out_A[18] ? mulAdd9C_A[24 : 18] + 1 : mulAdd9C_A[24 : 18],
                     loMulAdd9Out_A[17 : 0]};
  endrule
  rule complSigT;
    zComplSigT_C1 <= ((cyc_C1_div && io_mulAddResult_3[104]) || cyc_C1_sqrt ? ~io_mulAddResult_3[104 : 51] : 0)
      | (cyc_C1_div && !io_mulAddResult_3[104] ? zeroExtend(~io_mulAddResult_3[102 : 50]) : 0);
  endrule

  -- registers: every rule below reads the cycle-start state
  rule counters;
    if (entering_PA_normalCase || cycleNum_A != 0)
      cycleNum_A <= (entering_PA_normalCase_div ? 3 : 0) | (entering_PA_normalCase_sqrt ? 6 : 0)
        | (entering_PA_normalCase ? 0 : cycleNum_A - 1);
    if (cyc_A1 || cycleNum_B != 0) cycleNum_B <= cyc_A1 ? (flags_PA.sqrtOp ? 10 : 6) : cycleNum_B - 1;
    if (cyc_B1 || cycleNum_C != 0) cycleNum_C <= cyc_B1 ? (flags_PB.sqrtOp ? 6 : 5) : cycleNum_C - 1;
    if (cyc_C1 || cycleNum_E != 0) cycleNum_E <= cyc_C1 ? 4 : cycleNum_E - 1;
  endrule
  rule stagePA;
    if (entering_PA || leaving_PA) valid_PA <= entering_PA;
    if (entering_PA) flags_PA <= flags_S;
    if (entering_PA_normalCase) begin
      sExp_PA <= io_sqrtOp ? zeroExtend(rawB.sExp) : sSatExpQuot_S_div;
      fractB_PA <= io_b[51 : 0];
      roundingMode_PA <= io_roundingMode;
    end
    if (entering_PA_normalCase_div) fractA_PA <= io_a[51 : 0];
  endrule
  rule stagePB;
    if (entering_PB || leaving_PB) valid_PB <= entering_PB;
    if (entering_PB) flags_PB <= valid_PA ? flags_PA : flags_S;
    if (entering_PB_normalCase) begin
      sExp_PB <= sExp_PA;
      bit0FractA_PB <= fractA_PA[0];
      fractB_PB <= fractB_PA;
      roundingMode_PB <= valid_PA ? roundingMode_PA : io_roundingMode;
    end
  endrule
  rule stagePC;
    if (entering_PC || leaving_PC) valid_PC <= entering_PC;
    if (entering_PC) flags_PC <= valid_PB ? flags_PB : flags_S;
    if (entering_PC_normalCase) begin
      sExp_PC <= sExp_PB;
      bit0FractA_PC <= bit0FractA_PB;
      fractB_PC <= fractB_PB;
      roundingMode_PC <= valid_PB ? roundingMode_PB : io_roundingMode;
    end
  endrule
  rule approximate;
    if (cyc_A6_sqrt || entering_PA_normalCase_div) fractR0_A <= zFractR0_A6_sqrt | zFractR0_A4_div;
    if (cyc_A5_sqrt) hiSqrR0_A_sqrt <= sqrR0_A5_sqrt[18 : 9];
    if (cyc_A4_sqrt || cyc_A3)
      partNegSigma0_A <= cyc_A4_sqrt ? mulAdd9Out_A[20 : 0] : zeroExtend(mulAdd9Out_A[24 : 9]);
    if (entering_PA_normalCase_sqrt || cyc_A6_sqrt || cyc_A5_sqrt || cyc_A4 || cyc_A3 || cyc_A2)
      nextMulAdd9A_A <= (entering_PA_normalCase_sqrt ? ~mulAdd9Out_A[19 : 11] : 0) | zFractR0_A6_sqrt
        | (cyc_A4_sqrt ? fractB_PA[43 : 35] : 0) | zFractB_A4_div[8 : 0]
        | (cyc_A5_sqrt || cyc_A3 ? {1'b1, fractB_PA[51 : 44]} : 0)
        | (cyc_A2 && mulAdd9Out_A[11] ? ~mulAdd9Out_A[10 : 2] : 0);
    if (entering_PA_normalCase_sqrt || cyc_A6_sqrt || cyc_A5_sqrt || cyc_A4 || cyc_A2)
      nextMulAdd9B_A <= zFractB_A7_sqrt | zFractR0_A6_sqrt | (cyc_A5_sqrt ? sqrR0_A5_sqrt[8 : 0] : 0)
        | zFractR0_A4_div | (cyc_A4_sqrt ? hiSqrR0_A_sqrt[8 : 0] : 0)
        | (cyc_A2 ? {1'b1, fractR0_A[8 : 1]} : 0);
    if (cyc_A1_sqrt) ER1_B_sqrt <= ER1_A1_sqrt;
  endrule
  rule refine;
    if (cyc_B8_sqrt) ESqrR1_B_sqrt <= io_mulAddResult_3[103 : 72];
    if (cyc_B3) sigX1_B <= io_mulAddResult_3[104 : 47];
    if (cyc_B1) sqrSigma1_C <= io_mulAddResult_3[79 : 47];
    if (cyc_C6_sqrt || (cyc_C5 && !flags_PB.sqrtOp) || (cyc_C3 && flags_PB.sqrtOp))
      sigXN_C <= io_mulAddResult_3[104 : 47];
    if (cyc_C5 && flags_PB.sqrtOp) u_C_sqrt <= io_mulAddResult_3[103 : 73];
    if (cyc_C1) begin
      E_E_div <= !io_mulAddResult_3[104];
      sigT_E <= ~zComplSigT_C1;
    end
    if (cyc_E2) begin
      isNegRemT_E <= flags_PC.sqrtOp ? io_mulAddResult_3[55] : io_mulAddResult_3[53];
      isZeroRemT_E <= io_mulAddResult_3[53 : 0] == 0
        && (!flags_PC.sqrtOp || io_mulAddResult_3[55 : 54] == 0);
    end
  endrule
  rule clear (reset);
    cycleNum_A <= 0;
    cycleNum_B <= 0;
    cycleNum_C <= 0;
    cycleNum_E <= 0;
    valid_PA <= False;
    valid_PB <= False;
    valid_PC <= False;
  endrule
  schedule handshake ≫ handshakePB ≫ handshakePA ≫ accept ≫ mulAdd9C ≫ mulAdd9 ≫ complSigT
    ≫ interfaces ≫ (counters ∥ stagePA ∥ stagePB ∥ stagePC ∥ approximate ∥ refine) ≫ clear;
endmodule

-- the unit with its rounding (tininess before rounding; the significand's
-- top bit is always zero)
xblue module mkDivSqrtRecF64_mulAddZ31;
  input Bool reset;
  input Bool io_inValid;
  input Bool io_sqrtOp;
  input Bit#(65) io_a;
  input Bit#(65) io_b;
  input Bit#(3) io_roundingMode;
  input Bit#(105) io_mulAddResult_3;

  DivSqrtRecF64ToRaw_mulAddZ31 divSqrtRecF64ToRaw <- mkDivSqrtRecF64ToRaw_mulAddZ31;
  divSqrtRecF64ToRaw.reset = reset;
  divSqrtRecF64ToRaw.io_inValid = io_inValid;
  divSqrtRecF64ToRaw.io_sqrtOp = io_sqrtOp;
  divSqrtRecF64ToRaw.io_a = io_a;
  divSqrtRecF64ToRaw.io_b = io_b;
  divSqrtRecF64ToRaw.io_roundingMode = io_roundingMode;
  divSqrtRecF64ToRaw.io_mulAddResult_3 = io_mulAddResult_3;

  RoundRawFNToRecFN roundRawFNToRecFN <- mkRoundRawFNToRecFN(11, 53, 1, 0);
  roundRawFNToRecFN.io_invalidExc = divSqrtRecF64ToRaw.io_invalidExc;
  roundRawFNToRecFN.io_infiniteExc = divSqrtRecF64ToRaw.io_infiniteExc;
  roundRawFNToRecFN.io_in = divSqrtRecF64ToRaw.io_rawOut;
  roundRawFNToRecFN.io_roundingMode = divSqrtRecF64ToRaw.io_roundingModeOut;
  roundRawFNToRecFN.io_detectTininess = False;

  method Bool io_inReady_div = divSqrtRecF64ToRaw.io_inReady_div;
  method Bool io_inReady_sqrt = divSqrtRecF64ToRaw.io_inReady_sqrt;
  method Bit#(4) io_usingMulAdd = divSqrtRecF64ToRaw.io_usingMulAdd;
  method Bool io_latchMulAddA_0 = divSqrtRecF64ToRaw.io_latchMulAddA_0;
  method Bit#(54) io_mulAddA_0 = divSqrtRecF64ToRaw.io_mulAddA_0;
  method Bool io_latchMulAddB_0 = divSqrtRecF64ToRaw.io_latchMulAddB_0;
  method Bit#(54) io_mulAddB_0 = divSqrtRecF64ToRaw.io_mulAddB_0;
  method Bit#(105) io_mulAddC_2 = divSqrtRecF64ToRaw.io_mulAddC_2;
  method Bool io_outValid_div = divSqrtRecF64ToRaw.io_rawOutValid_div;
  method Bool io_outValid_sqrt = divSqrtRecF64ToRaw.io_rawOutValid_sqrt;
  method Bit#(65) io_out = roundRawFNToRecFN.io_out;
  method Bit#(5) io_exceptionFlags = roundRawFNToRecFN.io_exceptionFlags;
  schedule divSqrtRecF64ToRaw.handshake ≫ divSqrtRecF64ToRaw.handshakePB ≫ divSqrtRecF64ToRaw.handshakePA
    ≫ divSqrtRecF64ToRaw.accept ≫ divSqrtRecF64ToRaw.mulAdd9C ≫ divSqrtRecF64ToRaw.mulAdd9
    ≫ divSqrtRecF64ToRaw.complSigT ≫ roundRawFNToRecFN.schedule ≫ interfaces
    ≫ (divSqrtRecF64ToRaw.counters ∥ divSqrtRecF64ToRaw.stagePA ∥ divSqrtRecF64ToRaw.stagePB
       ∥ divSqrtRecF64ToRaw.stagePC ∥ divSqrtRecF64ToRaw.approximate ∥ divSqrtRecF64ToRaw.refine)
    ≫ divSqrtRecF64ToRaw.clear;
endmodule

-- the 54 x 54 multiply-add: operands latched at s0, held at s1, the product
-- plus c at s2, the result at s3
xblue module mkMul54;
  input Bool io_val_s0;
  input Bool io_latch_a_s0;
  input Bit#(54) io_a_s0;
  input Bool io_latch_b_s0;
  input Bit#(54) io_b_s0;
  input Bit#(105) io_c_s2;

  Reg#(Bool) val_s1 <- mkRegU;
  Reg#(Bool) val_s2 <- mkRegU;
  Reg#(Bit#(54)) reg_a_s1 <- mkRegU;
  Reg#(Bit#(54)) reg_b_s1 <- mkRegU;
  Reg#(Bit#(54)) reg_a_s2 <- mkRegU;
  Reg#(Bit#(54)) reg_b_s2 <- mkRegU;
  Reg#(Bit#(105)) reg_result_s3 <- mkRegU;

  method Bit#(105) io_result_s3 = reg_result_s3;

  rule s0;
    val_s1 <= io_val_s0;
    if (io_val_s0 && io_latch_a_s0) reg_a_s1 <= io_a_s0;
    if (io_val_s0 && io_latch_b_s0) reg_b_s1 <= io_b_s0;
  endrule
  rule s1 (val_s1);
    reg_a_s2 <= reg_a_s1;
    reg_b_s2 <= reg_b_s1;
  endrule
  rule s2 (val_s2);
    reg_result_s3 <= zeroExtend(reg_a_s2) * zeroExtend(reg_b_s2) + io_c_s2;
  endrule
  rule advance;
    val_s2 <= val_s1;
  endrule
  schedule interfaces ≫ (s0 ∥ s1 ∥ s2 ∥ advance);
endmodule

-- HardFloat's DivSqrtRecF64: the unit and its multiplier
xblue module mkDivSqrtRecF64;
  input Bool reset;
  input Bool io_inValid;
  input Bool io_sqrtOp;
  input Bit#(65) io_a;
  input Bit#(65) io_b;
  input Bit#(3) io_roundingMode;

  DivSqrtRecF64_mulAddZ31 ds <- mkDivSqrtRecF64_mulAddZ31;
  Mul54 mul <- mkMul54;
  ds.reset = reset;
  ds.io_inValid = io_inValid;
  ds.io_sqrtOp = io_sqrtOp;
  ds.io_a = io_a;
  ds.io_b = io_b;
  ds.io_roundingMode = io_roundingMode;
  ds.io_mulAddResult_3 = mul.io_result_s3;
  mul.io_val_s0 = ds.io_usingMulAdd[0];
  mul.io_latch_a_s0 = ds.io_latchMulAddA_0;
  mul.io_a_s0 = ds.io_mulAddA_0;
  mul.io_latch_b_s0 = ds.io_latchMulAddB_0;
  mul.io_b_s0 = ds.io_mulAddB_0;
  mul.io_c_s2 = ds.io_mulAddC_2;

  method Bool io_inReady_div = ds.io_inReady_div;
  method Bool io_inReady_sqrt = ds.io_inReady_sqrt;
  method Bool io_outValid_div = ds.io_outValid_div;
  method Bool io_outValid_sqrt = ds.io_outValid_sqrt;
  method Bit#(65) io_out = ds.io_out;
  method Bit#(5) io_exceptionFlags = ds.io_exceptionFlags;
  schedule ds.divSqrtRecF64ToRaw.handshake ≫ ds.divSqrtRecF64ToRaw.handshakePB
    ≫ ds.divSqrtRecF64ToRaw.handshakePA ≫ ds.divSqrtRecF64ToRaw.accept ≫ ds.divSqrtRecF64ToRaw.mulAdd9C
    ≫ ds.divSqrtRecF64ToRaw.mulAdd9 ≫ ds.divSqrtRecF64ToRaw.complSigT ≫ ds.roundRawFNToRecFN.schedule
    ≫ interfaces
    ≫ (ds.divSqrtRecF64ToRaw.counters ∥ ds.divSqrtRecF64ToRaw.stagePA ∥ ds.divSqrtRecF64ToRaw.stagePB
       ∥ ds.divSqrtRecF64ToRaw.stagePC ∥ ds.divSqrtRecF64ToRaw.approximate ∥ ds.divSqrtRecF64ToRaw.refine
       ∥ mul.s0 ∥ mul.s1 ∥ mul.s2 ∥ mul.advance)
    ≫ ds.divSqrtRecF64ToRaw.clear;
endmodule

end Examples.Boom.FPU
