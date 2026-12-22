-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.FPU.Round
open XBlue

/-
  HardFloat's fused multiply-add, split as rocket-chip pipelines it:
  MulAddRecFNToRaw_preMul(expWidth, sigWidth) decodes the operands and aligns
  the addend, the core multiplies and adds (A * B + C), and
  MulAddRecFNToRaw_postMul normalizes the sum to a raw float with two extra
  significand bits for RoundRawFNToRecFN. MulAddRecFNPipe puts registers
  after the multiply-add and before the rounding (latency 2).

  sigSumWidth = 3 * s + 3 throughout.
-/

namespace Examples.Boom.FPU
set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- HardFloat's MulAddRecFN_interIo(expWidth, sigWidth): preMul to postMul
xblue typedef struct {
  Bool isSigNaNAny; Bool isNaNAOrB; Bool isInfA; Bool isZeroA; Bool isInfB; Bool isZeroB;
  Bool signProd; Bool isNaNC; Bool isInfC; Bool isZeroC;
  Bit#(TAdd#(e, 2)) sExpSum; Bool doSubMags; Bool CIsDominant;
  Bit#(TLog#(TAdd#(s, 1))) CDom_CAlignDist; Bit#(TAdd#(s, 2)) highAlignedSigC;
  Bool bit0AlignedSigC;
} MulAddRecFN_interIo#(numeric type e, numeric type s);

xblue module mkMulAddRecFNToRaw_preMul#(Integer e, Integer s);
  input Bit#(2) io_op;
  input Bit#(TAdd#(TAdd#(e, s), 1)) io_a;
  input Bit#(TAdd#(TAdd#(e, s), 1)) io_b;
  input Bit#(TAdd#(TAdd#(e, s), 1)) io_c;

  RawFloatFromRecFN rawA <- mkRawFloatFromRecFN(e, s);
  RawFloatFromRecFN rawB <- mkRawFloatFromRecFN(e, s);
  RawFloatFromRecFN rawC <- mkRawFloatFromRecFN(e, s);
  rawA.io_in = io_a;
  rawB.io_in = io_b;
  rawC.io_in = io_c;

  Wire#(Bit#(TAdd#(e, 3))) sNatCAlignDist <- mkDWire(0);
  Wire#(Bit#(TLog#(TAdd#(TMul#(3, s), 3)))) CAlignDist <- mkDWire(0);
  Wire#(Bit#(TAdd#(TMul#(3, s), 6))) mainAlignedSigC <- mkDWire(0);
  Wire#(MulAddRecFN_interIo#(e, s)) toPostMul <- mkDWire(0);

  Bool signProd = rawA.out.sign ^ rawB.out.sign ^ io_op[1];
  Bool doSubMags = signProd ^ rawC.out.sign ^ io_op[0];
  -- the product's exponent, aligned so that C lands at sigSumWidth - 1 below it
  Bit#(TAdd#(e, 3)) sExpAlignedProd =
    zeroExtend(rawA.out.sExp) + zeroExtend(rawB.out.sExp) - (2 ** e - s - 3);
  Bit#(TAdd#(e, 2)) posNatCAlignDist = sNatCAlignDist[e + 1 : 0];
  Bool isMinCAlign = rawA.out.isZero || rawB.out.isZero || slt(sNatCAlignDist, 0);
  Bool CIsDominant = !rawC.out.isZero && (isMinCAlign || posNatCAlignDist <= s);
  -- C shifted out entirely contributes only to the sticky bit, by groups of four
  Bool reduced4CExtra =
    orR((orReduceBy4((zeroExtend(rawC.out.sig) : Bit#(TAdd#(s, 4))) << ((2 * s + 2) & 3))
           : Bit#(TDiv#(TAdd#(s, 4), 4)))
        & lowMask((truncate(CAlignDist >> 2) : Bit#(TSub#(TLog#(TAdd#(TMul#(3, s), 3)), 2))),
                  (3 * s + 5) >> 2, (2 * s + 2) >> 2));
  -- alignedSigC, sigSumWidth + 1 bits: the shifted C with its sticky bit
  Bool bit0AlignedSigC = doSubMags ? andR(mainAlignedSigC[2 : 0]) && !reduced4CExtra
                                   : orR(mainAlignedSigC[2 : 0]) || reduced4CExtra;

  rule align;
    sNatCAlignDist <= sExpAlignedProd - zeroExtend(rawC.out.sExp);
  endrule
  rule distance;
    CAlignDist <= isMinCAlign ? 0
      : (posNatCAlignDist < 3 * s + 2 ? truncate(posNatCAlignDist) : 3 * s + 2);
  endrule
  rule shiftC;
    -- HardFloat shifts {doSubMags ? ~sig : sig, fill(doSubMags)} arithmetically;
    -- that is the logical shift of {sig, 0} inverted when subtracting
    mainAlignedSigC <= ({rawC.out.sig, (0 : Bit#(TAdd#(TMul#(2, s), 5)))} >> zeroExtend(CAlignDist))
                       ^ {3 * s + 6{doSubMags}};
  endrule

  -- (output methods are elaborated without the module's Integer parameters
  -- in scope, so anything sliced by them is a value first)
  Bit#(s) mulAddA = rawA.out.sig[s - 1 : 0];
  Bit#(s) mulAddB = rawB.out.sig[s - 1 : 0];
  Bit#(TMul#(2, s)) mulAddC = mainAlignedSigC[2 * s + 2 : 3];
  Bit#(TAdd#(e, 2)) sExpSum = CIsDominant ? rawC.out.sExp : (sExpAlignedProd - s)[e + 1 : 0];
  Bit#(TAdd#(s, 2)) highAlignedSigC = mainAlignedSigC[3 * s + 4 : 2 * s + 3];
  Bit#(TLog#(TAdd#(s, 1))) CDom_CAlignDist = truncate(CAlignDist);

  method Bit#(s) io_mulAddA = mulAddA;
  method Bit#(s) io_mulAddB = mulAddB;
  method Bit#(TMul#(2, s)) io_mulAddC = mulAddC;
  method MulAddRecFN_interIo#(e, s) io_toPostMul = toPostMul;

  rule toPostMulFields;
    toPostMul.isSigNaNAny <= rawA.isSigNaN || rawB.isSigNaN || rawC.isSigNaN;
    toPostMul.isNaNAOrB <= rawA.out.isNaN || rawB.out.isNaN;
    toPostMul.isInfA <= rawA.out.isInf;
    toPostMul.isZeroA <= rawA.out.isZero;
    toPostMul.isInfB <= rawB.out.isInf;
    toPostMul.isZeroB <= rawB.out.isZero;
    toPostMul.signProd <= signProd;
    toPostMul.isNaNC <= rawC.out.isNaN;
    toPostMul.isInfC <= rawC.out.isInf;
    toPostMul.isZeroC <= rawC.out.isZero;
    toPostMul.sExpSum <= sExpSum;
    toPostMul.doSubMags <= doSubMags;
    toPostMul.CIsDominant <= CIsDominant;
    toPostMul.CDom_CAlignDist <= CDom_CAlignDist;
    toPostMul.highAlignedSigC <= highAlignedSigC;
    toPostMul.bit0AlignedSigC <= bit0AlignedSigC;
  endrule
  schedule align ≫ distance ≫ shiftC ≫ toPostMulFields ≫ interfaces;
endmodule

xblue module mkMulAddRecFNToRaw_preMul_e8_s24 = MulAddRecFNToRaw_preMul mkMulAddRecFNToRaw_preMul(8, 24);
xblue module mkMulAddRecFNToRaw_preMul_e11_s53 = MulAddRecFNToRaw_preMul mkMulAddRecFNToRaw_preMul(11, 53);

xblue module mkMulAddRecFNToRaw_postMul#(Integer e, Integer s);
  input MulAddRecFN_interIo#(e, s) io_fromPreMul;
  input Bit#(TAdd#(TMul#(2, s), 1)) io_mulAddResult;
  input Bit#(3) io_roundingMode;

  Wire#(Bit#(TAdd#(TMul#(3, s), 3))) sigSum <- mkDWire(0);
  Wire#(Bit#(TAdd#(TMul#(2, s), 2))) CDom_absSigSum <- mkDWire(0);
  Wire#(Bit#(TAdd#(TMul#(2, s), 3))) notCDom_absSigSum <- mkDWire(0);
  Wire#(Bit#(TLog#(TAdd#(s, 2)))) notCDom_normDistReduced2 <- mkDWire(0);
  Wire#(Bit#(TAdd#(s, 3))) notCDom_sig <- mkDWire(0);

  Bool roundingMode_min = io_roundingMode == 2;
  Bool opSignC = io_fromPreMul.signProd ^ io_fromPreMul.doSubMags;

  -- C dominant: the product only adds sticky bits below C
  Bit#(TAdd#(e, 2)) CDom_sExp = io_fromPreMul.sExpSum - zeroExtend(io_fromPreMul.doSubMags);
  Bool CDom_absSigSumExtra = io_fromPreMul.doSubMags ? orR(~sigSum[s : 1]) : orR(sigSum[s + 1 : 1]);
  Bit#(TAdd#(s, 5)) CDom_mainSig =
    (CDom_absSigSum << zeroExtend(io_fromPreMul.CDom_CAlignDist))[2 * s + 1 : s - 3];
  Bool CDom_reduced4SigExtra =
    orR((orReduceBy4((zeroExtend(CDom_absSigSum[s - 1 : 0]) : Bit#(TAdd#(s, 3))) << (~s & 3))
           : Bit#(TDiv#(TAdd#(s, 3), 4)))
        & lowMask((truncate(io_fromPreMul.CDom_CAlignDist >> 2) : Bit#(TSub#(TLog#(TAdd#(s, 1)), 2))),
                  0, s >> 2));
  Bit#(TAdd#(s, 3)) CDom_sig =
    {CDom_mainSig[s + 4 : 3], orR(CDom_mainSig[2 : 0]) || CDom_reduced4SigExtra || CDom_absSigSumExtra};

  -- otherwise: the magnitude of the sum, normalized two bits at a time
  Bool notCDom_signSigSum = sigSum[2 * s + 3];
  Bit#(TAdd#(s, 2)) notCDom_reduced2AbsSigSum = orReduceBy2(notCDom_absSigSum);
  Bit#(TAdd#(TLog#(TAdd#(s, 2)), 1)) notCDom_nearNormDist = {notCDom_normDistReduced2, 1'b0};
  Bit#(TAdd#(e, 2)) notCDom_sExp = io_fromPreMul.sExpSum - zeroExtend(notCDom_nearNormDist);
  Bit#(TAdd#(s, 5)) notCDom_mainSig =
    ((zeroExtend(notCDom_absSigSum) : Bit#(TAdd#(TMul#(2, s), 4))) << zeroExtend(notCDom_nearNormDist))[2 * s + 3 : s - 1];
  Bool notCDom_reduced4SigExtra =
    orR((orReduceBy2((zeroExtend((truncate(notCDom_reduced2AbsSigSum) : Bit#(TDiv#(TAdd#(s, 1), 2))))
                       : Bit#(TAdd#(TDiv#(TAdd#(s, 1), 2), 1)))
                     << ((s >> 1) & 1))
           : Bit#(TDiv#(TAdd#(TDiv#(TAdd#(s, 1), 2), 1), 2)))
        & lowMask((truncate(notCDom_normDistReduced2 >> 1) : Bit#(TSub#(TLog#(TAdd#(s, 2)), 1))),
                  0, (s + 2) >> 2));
  Bool notCDom_completeCancellation = notCDom_sig[s + 2 : s + 1] == 0;
  Bool notCDom_sign = notCDom_completeCancellation ? roundingMode_min
                                                   : io_fromPreMul.signProd ^ notCDom_signSigSum;

  Bool notNaN_isInfProd = io_fromPreMul.isInfA || io_fromPreMul.isInfB;
  Bool notNaN_isInfOut = notNaN_isInfProd || io_fromPreMul.isInfC;
  Bool notNaN_addZeros = (io_fromPreMul.isZeroA || io_fromPreMul.isZeroB) && io_fromPreMul.isZeroC;

  Bool invalidExc = io_fromPreMul.isSigNaNAny
    || (io_fromPreMul.isInfA && io_fromPreMul.isZeroB)
    || (io_fromPreMul.isZeroA && io_fromPreMul.isInfB)
    || (!io_fromPreMul.isNaNAOrB && notNaN_isInfProd && io_fromPreMul.isInfC && io_fromPreMul.doSubMags);
  Bool sign = (notNaN_isInfProd && io_fromPreMul.signProd)
    || (io_fromPreMul.isInfC && opSignC)
    || (notNaN_addZeros && !roundingMode_min && io_fromPreMul.signProd && opSignC)
    || (notNaN_addZeros && roundingMode_min && (io_fromPreMul.signProd || opSignC))
    || (!notNaN_isInfOut && !notNaN_addZeros
        && (io_fromPreMul.CIsDominant ? opSignC : notCDom_sign));

  rule sum;
    sigSum <= {io_mulAddResult[2 * s] ? io_fromPreMul.highAlignedSigC + 1 : io_fromPreMul.highAlignedSigC,
               io_mulAddResult[2 * s - 1 : 0], io_fromPreMul.bit0AlignedSigC};
  endrule
  rule magnitudes;
    CDom_absSigSum <= io_fromPreMul.doSubMags ? ~sigSum[3 * s + 2 : s + 1]
      : {1'b0, io_fromPreMul.highAlignedSigC[s + 1 : s], sigSum[3 * s : s + 2]};
    notCDom_absSigSum <= notCDom_signSigSum ? ~sigSum[2 * s + 2 : 0]
      : sigSum[2 * s + 2 : 0] + zeroExtend(io_fromPreMul.doSubMags);
  endrule
  rule normDist;
    notCDom_normDistReduced2 <= countLeadingZeros(notCDom_reduced2AbsSigSum);
  endrule
  rule normalize;
    notCDom_sig <= {notCDom_mainSig[s + 4 : 3], orR(notCDom_mainSig[2 : 0]) || notCDom_reduced4SigExtra};
  endrule

  method Bool io_invalidExc = invalidExc;
  Bool isZero = notNaN_addZeros || (!io_fromPreMul.CIsDominant && notCDom_completeCancellation);
  Bit#(TAdd#(e, 2)) sExp = io_fromPreMul.CIsDominant ? CDom_sExp : notCDom_sExp;
  Bit#(TAdd#(s, 3)) sig = io_fromPreMul.CIsDominant ? CDom_sig : notCDom_sig;
  -- fields from the top: isNaN, isInf, isZero, sign, sExp, sig
  method RawFloat#(e, TAdd#(s, 2)) io_rawOut =
    {io_fromPreMul.isNaNAOrB || io_fromPreMul.isNaNC, notNaN_isInfOut, isZero, sign, sExp, sig};
  schedule sum ≫ magnitudes ≫ normDist ≫ normalize ≫ interfaces;
endmodule

xblue module mkMulAddRecFNToRaw_postMul_e8_s24 = MulAddRecFNToRaw_postMul mkMulAddRecFNToRaw_postMul(8, 24);
xblue module mkMulAddRecFNToRaw_postMul_e11_s53 = MulAddRecFNToRaw_postMul mkMulAddRecFNToRaw_postMul(11, 53);

-- MulAddRecFNPipe(latency 2, expWidth, sigWidth): preMul and the multiply-add,
-- a register, postMul, a register, rounding (tininess after rounding)
xblue module mkMulAddRecFNPipe#(Integer e, Integer s);
  input Bool reset;
  input Bool io_validin;
  input Bit#(2) io_op;
  input Bit#(TAdd#(TAdd#(e, s), 1)) io_a;
  input Bit#(TAdd#(TAdd#(e, s), 1)) io_b;
  input Bit#(TAdd#(TAdd#(e, s), 1)) io_c;
  input Bit#(3) io_roundingMode;

  MulAddRecFNToRaw_preMul preMul <- mkMulAddRecFNToRaw_preMul(e, s);
  preMul.io_op = io_op;
  preMul.io_a = io_a;
  preMul.io_b = io_b;
  preMul.io_c = io_c;

  -- stage 0: after the multiply-add
  Reg#(Bool) valid_stage0 <- mkReg(0);
  Reg#(MulAddRecFN_interIo#(e, s)) fromPreMul <- mkRegU;
  Reg#(Bit#(TAdd#(TMul#(2, s), 1))) mulAddResult <- mkRegU;
  Reg#(Bit#(3)) roundingMode_stage0 <- mkRegU;

  MulAddRecFNToRaw_postMul postMul <- mkMulAddRecFNToRaw_postMul(e, s);
  postMul.io_fromPreMul = fromPreMul;
  postMul.io_mulAddResult = mulAddResult;
  postMul.io_roundingMode = roundingMode_stage0;

  -- stage 1: after normalization
  Reg#(Bool) validout <- mkReg(0);
  Reg#(Bool) invalidExc <- mkRegU;
  Reg#(RawFloat#(e, TAdd#(s, 2))) rawOut <- mkRegU;
  Reg#(Bit#(3)) roundingMode_stage1 <- mkRegU;

  RoundRawFNToRecFN round <- mkRoundRawFNToRecFN(e, s, 0, 1);
  round.io_invalidExc = invalidExc;
  round.io_infiniteExc = False;
  round.io_in = rawOut;
  round.io_roundingMode = roundingMode_stage1;
  round.io_detectTininess = True;

  method Bit#(TAdd#(TAdd#(e, s), 1)) io_out = round.io_out;
  method Bit#(5) io_exceptionFlags = round.io_exceptionFlags;
  method Bool io_validout = validout;

  rule multiplyAdd (io_validin);
    fromPreMul <= preMul.io_toPostMul;
    mulAddResult <= zeroExtend((zeroExtend(preMul.io_mulAddA) * zeroExtend(preMul.io_mulAddB) : Bit#(TMul#(2, s))))
                    + zeroExtend(preMul.io_mulAddC);
    roundingMode_stage0 <= io_roundingMode;
  endrule
  rule normalize (valid_stage0);
    invalidExc <= postMul.io_invalidExc;
    rawOut <= postMul.io_rawOut;
    roundingMode_stage1 <= roundingMode_stage0;
  endrule
  rule advance;
    valid_stage0 <= io_validin;
    validout <= valid_stage0;
  endrule
  rule clear (reset);
    valid_stage0 <= False;
    validout <= False;
  endrule
  schedule preMul.schedule ≫ postMul.schedule ≫ round.schedule ≫ interfaces
    ≫ (multiplyAdd ∥ normalize ∥ advance) ≫ clear;
endmodule

xblue module mkMulAddRecFNPipe_l2_e8_s24 = MulAddRecFNPipe mkMulAddRecFNPipe(8, 24);
xblue module mkMulAddRecFNPipe_l2_e11_s53 = MulAddRecFNPipe mkMulAddRecFNPipe(11, 53);

end Examples.Boom.FPU
