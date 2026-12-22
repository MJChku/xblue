-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.FPU.FMA
import Examples.Boom.FPU.Compare
open XBlue

/-
  Conversions out of the recoded format:
  * HardFloat's RecFNToIN(expWidth, sigWidth, intWidth): to a signed or
    unsigned integer, with the integer exception flags.
  * HardFloat's fNFromRecFN(expWidth, sigWidth): back to IEEE encoding.
  * rocket-chip's FType.classify and FType.unsafeConvert (a recoded value
    reinterpreted in a narrower recoded format, no rounding).
  * rocket-chip's FPToInt (fLen = xLen = 64; formats S and D): moves,
    classify, compares and float-to-integer conversions, one register in.
  * rocket-chip's FPToFP: sign injection, min/max and format conversions.
-/

namespace Examples.Boom.FPU
set_option maxHeartbeats 0
set_option maxRecDepth 100000

xblue module mkRecFNToIN#(Integer e, Integer s, Integer i);
  input Bit#(TAdd#(TAdd#(e, s), 1)) io_in;
  input Bit#(3) io_roundingMode;
  input Bool io_signedOut;

  RawFloatFromRecFN rawIn <- mkRawFloatFromRecFN(e, s);
  rawIn.io_in = io_in;
  Wire#(Bit#(TAdd#(s, TSub#(i, 1)))) shiftedSig <- mkDWire(0);

  Bool sign = rawIn.out.sign;
  Bool magGeOne = rawIn.out.sExp[e];
  Bit#(e) posExp = rawIn.out.sExp[e - 1 : 0];
  Bool magJustBelowOne = !magGeOne && andR(posExp);
  Bool near_even = io_roundingMode == 0;
  Bool near_maxMag = io_roundingMode == 4;
  Bool min = io_roundingMode == 2;
  Bool max = io_roundingMode == 3;
  Bool odd = io_roundingMode == 6;

  -- alignedSig = {shiftedSig >> (s - 3), sticky}; its integer part is unroundedInt
  Bit#(i) unroundedInt = shiftedSig[s + i - 2 : s - 1];
  Bool roundBit = shiftedSig[s - 2];
  Bool stickyBit = orR(shiftedSig[s - 3 : 0]);
  Bool common_inexact = magGeOne ? roundBit || stickyBit : !rawIn.out.isZero;
  Bool roundIncr_near_even = (magGeOne && ((shiftedSig[s - 1] && roundBit) || (roundBit && stickyBit)))
    || (magJustBelowOne && (roundBit || stickyBit));
  Bool roundIncr_near_maxMag = (magGeOne && roundBit) || magJustBelowOne;
  Bit#(i) complUnroundedInt = sign ? ~unroundedInt : unroundedInt;
  Bit#(i) roundedInt = (roundIncr ^ sign ? complUnroundedInt + 1 : complUnroundedInt)
    | zeroExtend(odd && common_inexact);
  Bool magGeOne_atOverflowEdge = posExp == i - 1;
  Bool roundCarryBut2 = andR(unroundedInt[i - 3 : 0]) && roundIncr;
  Bool invalidExc = rawIn.out.isNaN || rawIn.out.isInf;
  Bool excSign = !rawIn.out.isNaN && sign;
  Bit#(i) excOut = (io_signedOut == excSign ? 2 ** (i - 1) : 0) | (!excSign ? 2 ** (i - 1) - 1 : 0);
  Bit#(i) out = invalidExc || common_overflow ? excOut : roundedInt;

  rule shift;
    shiftedSig <= zeroExtend({magGeOne, rawIn.out.sig[s - 2 : 0]})
      << zeroExtend(magGeOne ? (truncate(rawIn.out.sExp) : Bit#(TLog#(i))) : 0);
  endrule
  Bool roundIncr = (near_even && roundIncr_near_even) || (near_maxMag && roundIncr_near_maxMag)
      || ((min || odd) && sign && common_inexact) || (max && !sign && common_inexact);
  Bool common_overflow = magGeOne
      ? posExp >= i
        || (io_signedOut
              ? (sign ? magGeOne_atOverflowEdge && (orR(unroundedInt[i - 2 : 0]) || roundIncr)
                      : magGeOne_atOverflowEdge || (posExp == i - 2 && roundCarryBut2))
              : sign || (magGeOne_atOverflowEdge && unroundedInt[i - 2] && roundCarryBut2))
      : !io_signedOut && sign && roundIncr;

  method Bit#(i) io_out = out;
  method Bit#(3) io_intExceptionFlags =
    {invalidExc, !invalidExc && common_overflow, !invalidExc && !common_overflow && common_inexact};
  schedule shift ≫ interfaces;
endmodule

xblue module mkRecFNToIN_e11_s53_i64 = RecFNToIN mkRecFNToIN(11, 53, 64);
xblue module mkRecFNToIN_e11_s53_i32 = RecFNToIN mkRecFNToIN(11, 53, 32) except {io_out};

-- HardFloat's fNFromRecFN: the IEEE encoding of a recoded float
xblue module mkFNFromRecFN#(Integer e, Integer s);
  input Bit#(TAdd#(TAdd#(e, s), 1)) io_in;
  RawFloatFromRecFN rawIn <- mkRawFloatFromRecFN(e, s);
  rawIn.io_in = io_in;
  Bool isSubnormal = slt(rawIn.out.sExp, 2 ** (e - 1) + 2);
  Bit#(TLog#(TSub#(s, 1))) denormShiftDist = 1 - truncate(rawIn.out.sExp);
  Bit#(TSub#(s, 1)) denormFract = ((rawIn.out.sig >> 1) >> zeroExtend(denormShiftDist))[s - 2 : 0];
  Bit#(e) expOut = (isSubnormal ? 0 : rawIn.out.sExp[e - 1 : 0] - (2 ** (e - 1) + 1))
    | {(e){rawIn.out.isNaN || rawIn.out.isInf}};
  Bit#(TSub#(s, 1)) fractOut = isSubnormal ? denormFract : (rawIn.out.isInf ? 0 : rawIn.out.sig[s - 2 : 0]);
  Bit#(TAdd#(e, s)) out = {rawIn.out.sign, expOut, fractOut};
  method Bit#(TAdd#(e, s)) io_out = out;
endmodule

-- rocket-chip's FType.classify: the ten fclass bits
xblue module mkFPClassify#(Integer e, Integer s);
  input Bit#(TAdd#(TAdd#(e, s), 1)) io_in;
  Bool sign = io_in[s + e];
  Bit#(3) code = io_in[e + s - 1 : e + s - 3];
  Bit#(2) codeHi = code[2 : 1];
  Bool isSpecial = codeHi == 3;
  Bool isHighSubnormalIn = io_in[e + s - 3 : s - 1] < 2;
  Bool isSubnormal = code == 1 || (codeHi == 1 && isHighSubnormalIn);
  Bool isNormal = (codeHi == 1 && !isHighSubnormalIn) || codeHi == 2;
  Bool isZero = code == 0;
  Bool isInf = isSpecial && !code[0];
  Bool isNaN = andR(code);
  Bool quiet = io_in[s - 2];
  Bit#(10) out = {isNaN && quiet, isNaN && !quiet, isInf && !sign, isNormal && !sign,
                  isSubnormal && !sign, isZero && !sign, isZero && sign, isSubnormal && sign,
                  isNormal && sign, isInf && sign};
  method Bit#(10) io_out = out;
endmodule

-- rocket-chip's FType.unsafeConvert to another format: the exponent rebiased,
-- the fraction cut or extended, the special codes kept
xblue module mkUnsafeConvert#(Integer e, Integer s, Integer oe, Integer os);
  input Bit#(TAdd#(TAdd#(e, s), 1)) io_in;
  Bit#(TAdd#(e, 1)) expIn = io_in[s + e - 1 : s - 1];
  Bit#(3) expCode = expIn[e : e - 2];
  Bit#(TAdd#(TMax#(e, oe), 1)) commonCase = zeroExtend(expIn) + 2 ** oe - 2 ** e;
  Bit#(TAdd#(oe, 1)) expOut = expCode == 0 || expCode >= 6 ? {expCode, commonCase[oe - 3 : 0]}
                                                           : commonCase[oe : 0];
  Bit#(TSub#(os, 1)) fractOut =
    truncate((zeroExtend(io_in[s - 2 : 0]) : Bit#(TAdd#(TSub#(s, 1), os))) << os >> s);
  Bit#(TAdd#(TAdd#(oe, os), 1)) out = {io_in[s + e], expOut, fractOut};
  method Bit#(TAdd#(TAdd#(oe, os), 1)) io_out = out;
endmodule

-- rocket-chip's FPU.ieee for D: the double's IEEE encoding, with a boxed
-- single's in the low word when the value is a NaN box
xblue module mkFPIeee;
  input Bit#(65) io_in;
  FNFromRecFN unrecodedD <- mkFNFromRecFN(11, 53);
  FNFromRecFN unrecodedS <- mkFNFromRecFN(8, 24);
  unrecodedD.io_in = io_in;
  unrecodedS.io_in = {io_in[31], io_in[52], io_in[30 : 0]};
  Bit#(64) out = {unrecodedD.io_out[63 : 32],
                  andR(io_in[63 : 61]) ? unrecodedS.io_out : unrecodedD.io_out[31 : 0]};
  method Bit#(64) io_out = out;
endmodule

-- rocket-chip's FPToInt: one register in, then compares, moves, fclass and
-- conversions to integers (only the ports BOOM uses: lt, toint, exc)
xblue module mkFPToInt;
  input Bool io_in_valid;
  input FPInput io_in_bits except {ldst, wen, ren1, ren3, swap12, swap23, typeTagIn,
    fromint, toint, fastpipe, fma, div, sqrt, fmaCmd, in3};

  Reg#(FPInput) inputs <- mkRegU;
  Bit#(65) in1 = inputs.in1;

  CompareRecFN dcmp <- mkCompareRecFN(11, 53);
  dcmp.io_a = in1;
  dcmp.io_b = inputs.in2;
  dcmp.io_signaling = !inputs.rm[1];

  FPIeee ieee <- mkFPIeee;
  ieee.io_in = in1;
  Bit#(64) ieeeD = ieee.io_out;
  Bool isNaND = andR(in1[63 : 61]);
  Bool tagD = inputs.typeTagOut[0];
  Wire#(Bit#(64)) toint_ieee <- mkDWire(0);
  Wire#(Bit#(10)) classify_out <- mkDWire(0);
  Wire#(Bit#(64)) cvtOut <- mkDWire(0);
  Bit#(64) highWord = {toint_ieee[63 : 32], 32'd0};

  FPClassify classifyD <- mkFPClassify(11, 53);
  FPClassify classifyS <- mkFPClassify(8, 24);
  UnsafeConvert toS <- mkUnsafeConvert(11, 53, 8, 24);
  classifyD.io_in = in1;
  toS.io_in = in1;
  classifyS.io_in = toS.io_out;

  RecFNToIN conv <- mkRecFNToIN(11, 53, 64);
  RecFNToIN narrow <- mkRecFNToIN(11, 53, 32);
  conv.io_in = in1;
  conv.io_roundingMode = inputs.rm;
  conv.io_signedOut = !inputs.typ[0];
  narrow.io_in = in1;
  narrow.io_roundingMode = inputs.rm;
  narrow.io_signedOut = !inputs.typ[0];

  -- fcvt.w[u]: a 32-bit result out of range takes the 32-bit exception value
  Bool cvtType = inputs.typ[1];
  Bool excSign = in1[64] && !isNaND;
  Bool invalid = conv.io_intExceptionFlags[2] || narrow.io_intExceptionFlags[1];

  Bit#(5) cvtExc = cvtType
    ? {orR(conv.io_intExceptionFlags[2 : 1]), 3'd0, conv.io_intExceptionFlags[0]}
    : {invalid, 3'd0, !invalid && conv.io_intExceptionFlags[0]};

  Bit#(64) toint = inputs.wflags
    ? (inputs.ren2 ? highWord | zeroExtend(orR(~inputs.rm[1 : 0] & {dcmp.io_lt, dcmp.io_eq})) : cvtOut)
    : (inputs.rm[0] ? highWord | zeroExtend(classify_out) : toint_ieee);
  Bool intType = inputs.wflags ? !inputs.ren2 && cvtType : !inputs.rm[0] && inputs.fmt[0];

  method Bool io_out_bits_lt = dcmp.io_lt || (slt(in1, 0) && sge(inputs.in2, 0));
  method Bit#(64) io_out_bits_toint = intType ? toint : signExtend(toint[31 : 0]);
  method Bit#(5) io_out_bits_exc =
    inputs.wflags ? (inputs.ren2 ? dcmp.io_exceptionFlags : cvtExc) : 0;

  rule capture (io_in_valid);
    inputs.ren2 <= io_in_bits.ren2;
    inputs.typeTagOut <= io_in_bits.typeTagOut;
    inputs.wflags <= io_in_bits.wflags;
    inputs.rm <= io_in_bits.rm;
    inputs.typ <= io_in_bits.typ;
    inputs.fmt <= io_in_bits.fmt;
    inputs.in1 <= io_in_bits.in1;
    inputs.in2 <= io_in_bits.in2;
  endrule
  rule results;
    toint_ieee <= tagD ? ieeeD : {ieeeD[31 : 0], ieeeD[31 : 0]};
    classify_out <= tagD ? classifyD.io_out : classifyS.io_out;
    cvtOut <= !cvtType && invalid
      ? {conv.io_out[63 : 32], !inputs.typ[0] == excSign, {31{!excSign}}} : conv.io_out;
  endrule
  schedule conv.schedule ≫ narrow.schedule ≫ results ≫ interfaces ≫ capture;
endmodule

-- rocket-chip's FPToFP (latency 4): a register in, sign injection, fmin/fmax
-- and conversions between S and D, then three result registers
xblue module mkFPToFP;
  input Bool reset;
  input Bool io_in_valid;
  input FPInput io_in_bits except {ldst, wen, ren1, ren3, swap12, swap23, typeTagIn,
    fromint, toint, fastpipe, fma, div, sqrt, fmaCmd, typ, fmt, in3};
  input Bool io_lt;

  Reg#(Bool) in_valid <- mkReg(0);
  Reg#(FPInput) inputs <- mkRegU;
  Reg#(Vector#(3, Bool)) out_valid <- mkReg(0);
  Reg#(Vector#(3, FPResult)) out_bits <- mkRegU;

  Bit#(65) in1 = inputs.in1;
  Bit#(65) in2 = inputs.in2;
  Bit#(65) qNaN = 65'h0E008000000000000;
  Bool isNaN1 = andR(in1[63 : 61]);
  Bool isNaN2 = andR(in2[63 : 61]);
  Bool isSNaN1 = isNaN1 && !in1[51];
  Bool isSNaN2 = isNaN2 && !in2[51];

  -- fsgnj / fmin, fmax / fcvt between formats (widening only canonicalizes NaNs)
  Bool signNum = inputs.rm[1] ? in1[64] ^ in2[64] : inputs.rm[0] ^ in2[64];
  Bool isLHS = isNaN2 || (inputs.rm[0] != io_lt && !isNaN1);
  Bool fcvt = inputs.wflags && !inputs.ren2;
  Bit#(65) fsgnjMux_data = fcvt ? (isNaN1 ? qNaN : in1)
    : (inputs.wflags ? (isNaN1 && isNaN2 ? qNaN : (isLHS ? in1 : in2)) : {signNum, in1[63 : 0]});
  Bit#(5) fsgnjMux_exc = fcvt ? {isSNaN1, 4'd0}
    : (inputs.wflags ? {isSNaN1 || isSNaN2, 4'd0} : 0);

  RecFNToRecFN narrower <- mkRecFNToRecFN(11, 53, 8, 24);
  narrower.io_in = in1;
  narrower.io_roundingMode = inputs.rm;
  narrower.io_detectTininess = True;
  UnsafeConvert toS <- mkUnsafeConvert(11, 53, 8, 24);
  toS.io_in = fsgnjMux_data;

  -- a single result keeps the upper bits of the double
  Bool toSingle = inputs.typeTagOut == 0;
  Bit#(65) data = toSingle ? {fsgnjMux_data[64 : 33], fcvt ? narrower.io_out : toS.io_out} : fsgnjMux_data;
  Bit#(5) exc = fcvt && toSingle ? narrower.io_exceptionFlags : fsgnjMux_exc;

  method Bool io_out_valid = out_valid[2];
  method FPResult io_out_bits = out_bits[2];

  rule capture (io_in_valid);
    inputs.ren2 <= io_in_bits.ren2;
    inputs.typeTagOut <= io_in_bits.typeTagOut;
    inputs.wflags <= io_in_bits.wflags;
    inputs.rm <= io_in_bits.rm;
    inputs.in1 <= io_in_bits.in1;
    inputs.in2 <= io_in_bits.in2;
  endrule
  -- rocket's Pipe: each stage loads when the one before holds a result
  rule results;
    if (in_valid) out_bits[0] <= FPResult { data: data, exc: exc };
    if (out_valid[0]) out_bits[1] <= out_bits[0];
    if (out_valid[1]) out_bits[2] <= out_bits[1];
  endrule
  rule advance;
    in_valid <= io_in_valid;
    out_valid <= vec(in_valid, out_valid[0], out_valid[1]);
  endrule
  rule clear (reset);
    in_valid <= False;
    out_valid <= 0;
  endrule
  schedule narrower.schedule ≫ interfaces ≫ (capture ∥ results ∥ advance) ≫ clear;
endmodule

end Examples.Boom.FPU
