-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.FPU.RecFN
open XBlue

/-
  HardFloat's rounding: RoundAnyRawFNToRecFN(inExpWidth, inSigWidth,
  outExpWidth, outSigWidth, options) rounds a raw float to a recoded one,
  RoundRawFNToRecFN(expWidth, sigWidth) is it with two guard bits, and
  RecFNToRecFN converts between recoded formats.

  Parameters beyond HardFloat's widths:
  * `sigMSB0` — HardFloat's flRoundOpt_sigMSBitAlwaysZero (the input
    significand never needs the shift down by one).
  * `tininess` — how `detectTininess` is given: 0 before rounding, 1 after
    rounding (firtool folded the constant), 2 the `io_detectTininess` port.
  A widening conversion (never over- or underflows, no rounding) takes
  HardFloat's direct path; the static `?:`s below choose it at elaboration.
-/

namespace Examples.Boom.FPU
set_option maxHeartbeats 0
set_option maxRecDepth 100000

xblue module mkRoundAnyRawFNToRecFN#(Integer ie, Integer is, Integer oe, Integer os,
                                      Integer sigMSB0, Integer tininess);
  input Bool io_invalidExc;
  input Bool io_infiniteExc;
  input RawFloat#(ie, is) io_in;
  input Bit#(3) io_roundingMode;
  input Bool io_detectTininess;

  -- values read in several places are held in wires (the emitted SV is a tree)
  Wire#(Bit#(TMax#(TAdd#(oe, 2), TAdd#(TAdd#(ie, 2), TMin#(1, TSub#(ie, TMin#(ie, oe))))))) sAdjustedExp <- mkDWire(0);
  Wire#(Bit#(TAdd#(os, 3))) adjustedSig <- mkDWire(0);
  Wire#(Bit#(TAdd#(os, 3))) roundMask <- mkDWire(0);
  Wire#(Bool) roundPosBit <- mkDWire(0);
  Wire#(Bool) anyRound <- mkDWire(0);
  Wire#(Bool) anyRoundExtra <- mkDWire(0);
  Wire#(Bit#(TAdd#(os, 2))) roundedSig <- mkDWire(0);
  Wire#(Bit#(TAdd#(TMax#(TAdd#(oe, 2), TAdd#(TAdd#(ie, 2), TMin#(1, TSub#(ie, TMin#(ie, oe))))), 1))) sRoundedExp <- mkDWire(0);
  Wire#(Bool) common_totalUnderflow <- mkDWire(0);
  Wire#(Bool) common_overflow <- mkDWire(0);
  Wire#(Bool) pegMaxFiniteMagOut <- mkDWire(0);
  Wire#(Bool) pegMinNonzeroMagOut <- mkDWire(0);
  Wire#(Bool) notNaN_isInfOut <- mkDWire(0);

  Bool near_even   = io_roundingMode == 0;
  Bool minMag      = io_roundingMode == 1;
  Bool min         = io_roundingMode == 2;
  Bool max         = io_roundingMode == 3;
  Bool near_maxMag = io_roundingMode == 4;
  Bool odd         = io_roundingMode == 6;
  Bool roundMagUp = (min && io_in.sign) || (max && !io_in.sign);
  Bool detectTininess = tininess == 2 ? io_detectTininess : (tininess == 1 ? True : False);

  -- `(ie < oe) * (is - sigMSB0 < os) == 1`: HardFloat's direct path. A widening
  -- conversion never over- or underflows, and without extra precision nothing rounds.

  -- ((ie < oe) * (oe + 2) + (1 - (ie < oe)) * (ie + 2 + (oe < ie))) is the top bit of sRoundedExp
  -- (the width of sAdjustedExp, below)

  -- the exponent rebiased to the output format; one bit wider when narrowing
  Bit#(TMax#(TAdd#(oe, 2), TAdd#(TAdd#(ie, 2), TMin#(1, TSub#(ie, TMin#(ie, oe)))))) sAdjustedExp_v =
    ie < oe ? zeroExtend((signExtend(io_in.sExp) + (2 ** oe - 2 ** ie) : Bit#(TAdd#(oe, 1))))
    : (ie == oe ? io_in.sExp : signExtend(io_in.sExp) - (2 ** ie - 2 ** oe));
  -- the significand at output precision plus a round bit and a sticky bit
  Bit#(TAdd#(os, 3)) adjustedSig_v =
    is < os + 3 ? zeroExtend(io_in.sig) << (os - is + 2)
    : {io_in.sig[is : is - os - 1], orR(io_in.sig[is - os - 2 : 0])};
  Bool doShiftSigDown1 = sigMSB0 == 1 ? False : adjustedSig[os + 2];

  Integer outMinNormExp = 2 ** (oe - 1) + 2;
  Integer outMinNonzeroExp = 2 ** (oe - 1) + 3 - os;
  Bit#(TAdd#(os, 3)) roundMask_v =
    ie < oe ? zeroExtend({doShiftSigDown1, 2'b11})
    : {(lowMask(sAdjustedExp[oe : 0], 2 ** (oe - 1) + 1 - os, 2 ** (oe - 1) + 2) : Bit#(TAdd#(os, 1)))
         | zeroExtend(doShiftSigDown1), 2'b11};
  Bit#(TAdd#(os, 3)) shiftedRoundMask = roundMask >> 1;
  Bit#(TAdd#(os, 3)) roundPosMask = ~shiftedRoundMask & roundMask;
  Bool roundPosBit_v = orR(adjustedSig & roundPosMask);
  Bool anyRoundExtra_v = orR(adjustedSig & shiftedRoundMask);
  Bool anyRound_v = roundPosBit || anyRoundExtra;
  Bool roundIncr = ((near_even || near_maxMag) && roundPosBit) || (roundMagUp && anyRound);
  Bit#(TAdd#(os, 2)) roundedSig_v =
    roundIncr
      ? (zeroExtend((adjustedSig | roundMask)[os + 2 : 2]) + 1)
          & ~(near_even && roundPosBit && !anyRoundExtra ? roundMask[os + 2 : 1] : 0)
      : zeroExtend((adjustedSig & ~roundMask)[os + 2 : 2])
          | (odd && anyRound ? roundPosMask[os + 2 : 1] : 0);
  -- roundedSig's top two bits (what the exponent adds) for each choice of
  -- roundIncr, without the increment's carry chain (X + 1 carries out when X is
  -- all ones); a widened exponent then takes roundIncr's choice last
  Bit#(TAdd#(os, 1)) incrIn = (adjustedSig | roundMask)[os + 2 : 2];
  Bit#(2) incrTop = {andR(incrIn), incrIn[os] ^ andR(incrIn[os - 1 : 0])};
  Bit#(2) incrCarries =
    incrTop & ~(near_even && roundPosBit && !anyRoundExtra ? roundMask[os + 2 : os + 1] : 0);
  Bit#(2) keepCarries =
    {1'b0, adjustedSig[os + 2] && !roundMask[os + 2]} | (odd && anyRound ? roundPosMask[os + 2 : os + 1] : 0);
  Bit#(2) roundCarries = roundIncr ? incrCarries : keepCarries;
  Bit#(TAdd#(TMax#(TAdd#(oe, 2), TAdd#(TAdd#(ie, 2), TMin#(1, TSub#(ie, TMin#(ie, oe))))), 1))
    sRoundedExp_v = ie < oe
      -- widening: the carry joins the input exponent before the rebias (only bits
      -- oe..0 are read: a widened exponent never over- or underflows)
      ? zeroExtend(roundIncr ? sAdjustedExp[oe : 0] + zeroExtend(incrCarries)
                             : sAdjustedExp[oe : 0] + zeroExtend(keepCarries))
      : signExtend(sAdjustedExp) + zeroExtend(roundCarries);

  Bit#(TAdd#(oe, 1)) common_expOut =
    (ie < oe) * (is - sigMSB0 < os) == 1 ? sAdjustedExp[oe : 0] + zeroExtend(doShiftSigDown1) : sRoundedExp[oe : 0];
  Bit#(TSub#(os, 1)) common_fractOut =
    (ie < oe) * (is - sigMSB0 < os) == 1 ? (doShiftSigDown1 ? adjustedSig[os + 1 : 3] : adjustedSig[os : 2])
    : (doShiftSigDown1 ? roundedSig[os - 1 : 1] : roundedSig[os - 2 : 0]);
  -- sRoundedExp = sAdjustedExp + c with c = roundedSig >> os in 0..2, so its
  -- range checks compare sAdjustedExp with three thresholds beside the adder
  -- and choose by c (HardFloat compares the sum)
  function Bool sumAtLeast(Integer k) =
    roundCarries[1] ? sge(sAdjustedExp, k - 2)
    : (roundCarries[0] ? sge(sAdjustedExp, k - 1) : sge(sAdjustedExp, k));
  Bool common_overflow_v = ie < oe ? False : sumAtLeast(3 * 2 ** (oe - 1));
  Bool common_totalUnderflow_v = ie < oe ? False : !sumAtLeast(outMinNonzeroExp);
  Bool unboundedRange_roundPosBit = doShiftSigDown1 ? adjustedSig[2] : adjustedSig[1];
  Bool unboundedRange_anyRound = (doShiftSigDown1 && adjustedSig[2]) || orR(adjustedSig[1 : 0]);
  Bool unboundedRange_roundIncr = ((near_even || near_maxMag) && unboundedRange_roundPosBit)
    || (roundMagUp && unboundedRange_anyRound);
  Bool roundCarry = doShiftSigDown1 ? roundedSig[os + 1] : roundedSig[os];
  Bool common_underflow = ie < oe ? False
    : common_totalUnderflow
      || (anyRound && sle(sAdjustedExp[((ie < oe) * (oe + 2) + (1 - (ie < oe)) * (ie + 2 + (oe < ie))) - 1 : oe], 0)
          && (doShiftSigDown1 ? roundMask[3] : roundMask[2])
          && !(detectTininess && !(doShiftSigDown1 ? roundMask[4] : roundMask[3])
               && roundCarry && roundPosBit && unboundedRange_roundIncr));
  Bool common_inexact = (ie < oe) * (is - sigMSB0 < os) == 1 ? False : common_totalUnderflow || anyRound;

  Bool isNaNOut = io_invalidExc || io_in.isNaN;
  Bool notNaN_isSpecialInfOut = io_infiniteExc || io_in.isInf;
  Bool commonCase = !isNaNOut && !notNaN_isSpecialInfOut && !io_in.isZero;
  Bool overflow = commonCase && common_overflow;
  Bool underflow = commonCase && common_underflow;
  Bool inexact = overflow || (commonCase && common_inexact);
  Bool overflow_roundMagUp = near_even || near_maxMag || roundMagUp;
  Bool pegMinNonzeroMagOut_v = commonCase && common_totalUnderflow && (roundMagUp || odd);
  Bool pegMaxFiniteMagOut_v = overflow && !overflow_roundMagUp;
  Bool notNaN_isInfOut_v = notNaN_isSpecialInfOut || (overflow && overflow_roundMagUp);

  Bit#(TAdd#(oe, 1)) expOut =
    (common_expOut
       & ~(io_in.isZero || common_totalUnderflow ? 7 * 2 ** (oe - 2) : 0)
       & ~(pegMinNonzeroMagOut ? 2 ** (oe + 1) - 1 - outMinNonzeroExp : 0)
       & ~(pegMaxFiniteMagOut ? 2 ** (oe - 1) : 0)
       & ~(notNaN_isInfOut ? 2 ** (oe - 2) : 0))
    | (pegMinNonzeroMagOut ? outMinNonzeroExp : 0)
    | (pegMaxFiniteMagOut ? 6 * 2 ** (oe - 2) - 1 : 0)
    | (notNaN_isInfOut ? 6 * 2 ** (oe - 2) : 0)
    | (isNaNOut ? 7 * 2 ** (oe - 2) : 0);
  Bit#(TSub#(os, 1)) fractOut =
    (isNaNOut || io_in.isZero || common_totalUnderflow
       ? (isNaNOut ? 2 ** (os - 2) : 0) : common_fractOut)
    | (pegMaxFiniteMagOut ? 2 ** (os - 1) - 1 : 0);

  method Bit#(TAdd#(TAdd#(oe, os), 1)) io_out = {!isNaNOut && io_in.sign, expOut, fractOut};
  method Bit#(5) io_exceptionFlags = {io_invalidExc, io_infiniteExc, overflow, underflow, inexact};
  rule align;
    sAdjustedExp <= sAdjustedExp_v;
    adjustedSig <= adjustedSig_v;
  endrule
  rule mask;
    roundMask <= roundMask_v;
  endrule
  rule roundBits;
    roundPosBit <= roundPosBit_v;
    anyRoundExtra <= anyRoundExtra_v;
  endrule
  rule anyRounding;
    anyRound <= anyRound_v;
  endrule
  rule round;
    roundedSig <= roundedSig_v;
  endrule
  rule exponent;
    sRoundedExp <= sRoundedExp_v;
  endrule
  rule range;
    common_totalUnderflow <= common_totalUnderflow_v;
    common_overflow <= common_overflow_v;
  endrule
  rule specials;
    pegMaxFiniteMagOut <= pegMaxFiniteMagOut_v;
    pegMinNonzeroMagOut <= pegMinNonzeroMagOut_v;
    notNaN_isInfOut <= notNaN_isInfOut_v;
  endrule
  schedule align ≫ mask ≫ roundBits ≫ anyRounding ≫ round ≫ exponent ≫ range ≫ specials ≫ interfaces;
endmodule

-- the FMA's rounding (tininess after rounding), the divide/sqrt unit's
-- (MSB always zero, tininess before rounding), and the conversions'
xblue module mkRoundAnyRawFNToRecFN_ie8_is26_oe8_os24 =
  RoundAnyRawFNToRecFN mkRoundAnyRawFNToRecFN(8, 26, 8, 24, 0, 1) except {io_infiniteExc, io_detectTininess};
xblue module mkRoundAnyRawFNToRecFN_ie11_is55_oe11_os53 =
  RoundAnyRawFNToRecFN mkRoundAnyRawFNToRecFN(11, 55, 11, 53, 0, 1) except {io_infiniteExc, io_detectTininess};
xblue module mkRoundAnyRawFNToRecFN_ie11_is55_oe11_os53_1 =
  RoundAnyRawFNToRecFN mkRoundAnyRawFNToRecFN(11, 55, 11, 53, 1, 0) except {io_detectTininess};
xblue module mkRoundAnyRawFNToRecFN_ie11_is53_oe8_os24 =
  RoundAnyRawFNToRecFN mkRoundAnyRawFNToRecFN(11, 53, 8, 24, 1, 2) except {io_infiniteExc};
xblue module mkRoundAnyRawFNToRecFN_ie8_is24_oe11_os53 =
  RoundAnyRawFNToRecFN mkRoundAnyRawFNToRecFN(8, 24, 11, 53, 1, 2)
    except {io_infiniteExc, io_roundingMode, io_detectTininess, io_exceptionFlags};

-- RoundRawFNToRecFN(expWidth, sigWidth, options): rounding with two extra
-- significand bits in, the same format out
xblue module mkRoundRawFNToRecFN#(Integer e, Integer s, Integer sigMSB0, Integer tininess);
  input Bool io_invalidExc;
  input Bool io_infiniteExc;
  input RawFloat#(e, TAdd#(s, 2)) io_in;
  input Bit#(3) io_roundingMode;
  input Bool io_detectTininess;

  RoundAnyRawFNToRecFN roundAnyRawFNToRecFN <-
    mkRoundAnyRawFNToRecFN(e, s + 2, e, s, sigMSB0, tininess);
  roundAnyRawFNToRecFN.io_invalidExc = io_invalidExc;
  roundAnyRawFNToRecFN.io_infiniteExc = io_infiniteExc;
  roundAnyRawFNToRecFN.io_in = io_in;
  roundAnyRawFNToRecFN.io_roundingMode = io_roundingMode;
  roundAnyRawFNToRecFN.io_detectTininess = io_detectTininess;

  method Bit#(TAdd#(TAdd#(e, s), 1)) io_out = roundAnyRawFNToRecFN.io_out;
  method Bit#(5) io_exceptionFlags = roundAnyRawFNToRecFN.io_exceptionFlags;
  schedule roundAnyRawFNToRecFN.schedule ≫ interfaces;
endmodule

xblue module mkRoundRawFNToRecFN_e8_s24 =
  RoundRawFNToRecFN mkRoundRawFNToRecFN(8, 24, 0, 1) except {io_infiniteExc, io_detectTininess};
xblue module mkRoundRawFNToRecFN_e11_s53 =
  RoundRawFNToRecFN mkRoundRawFNToRecFN(11, 53, 0, 1) except {io_infiniteExc, io_detectTininess};
xblue module mkRoundRawFNToRecFN_e11_s53_1 =
  RoundRawFNToRecFN mkRoundRawFNToRecFN(11, 53, 1, 0) except {io_detectTininess};

-- RecFNToRecFN(inExpWidth, inSigWidth, outExpWidth, outSigWidth): a
-- conversion between recoded formats through the rounding module
xblue module mkRecFNToRecFN#(Integer ie, Integer is, Integer oe, Integer os);
  input Bit#(TAdd#(TAdd#(ie, is), 1)) io_in;
  input Bit#(3) io_roundingMode;
  input Bool io_detectTininess;

  RawFloatFromRecFN rawIn <- mkRawFloatFromRecFN(ie, is);
  rawIn.io_in = io_in;
  RoundAnyRawFNToRecFN roundAnyRawFNToRecFN <- mkRoundAnyRawFNToRecFN(ie, is, oe, os, 1, 2);
  roundAnyRawFNToRecFN.io_invalidExc = rawIn.isSigNaN;
  roundAnyRawFNToRecFN.io_infiniteExc = False;
  roundAnyRawFNToRecFN.io_in = rawIn.out;
  roundAnyRawFNToRecFN.io_roundingMode = io_roundingMode;
  roundAnyRawFNToRecFN.io_detectTininess = io_detectTininess;

  method Bit#(TAdd#(TAdd#(oe, os), 1)) io_out = roundAnyRawFNToRecFN.io_out;
  method Bit#(5) io_exceptionFlags = roundAnyRawFNToRecFN.io_exceptionFlags;
  schedule roundAnyRawFNToRecFN.schedule ≫ interfaces;
endmodule

-- double to single (FPToFP, the divider's result), single to double (the divider's operands)
xblue module mkRecFNToRecFN_e11_s53_e8_s24 = RecFNToRecFN mkRecFNToRecFN(11, 53, 8, 24);
xblue module mkRecFNToRecFN_1 =
  RecFNToRecFN mkRecFNToRecFN(8, 24, 11, 53) except {io_roundingMode, io_detectTininess, io_exceptionFlags};

end Examples.Boom.FPU
