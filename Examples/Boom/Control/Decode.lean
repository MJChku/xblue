-- Copyright (c) 2026 Jiahui Ye and Jiacheng Ma. Licensed under the MIT License; see LICENSE.
import Examples.Boom.Control.Common
import Examples.Boom.MicroOp
open XBlue

/-
  BOOM's `DecodeUnit`: one RISC-V instruction (RVC already expanded) in, its
  micro-op out.

  The control signals come from BOOM's decode table (`XDecode`, `X64Decode`,
  `FDecode`, `FDivSqrtDecode`, …) through rocket-chip's `DecodeLogic`, which
  minimizes the table as a PLA: an entry left `X` in the table (and every
  field of an instruction that is in no table) is a don't-care the
  minimizer fills as it likes. A random instruction therefore gets the
  values the minimized PLA gives, so the decoder is written as that PLA's
  table: below, the 174 product terms as instruction patterns, each with the
  instructions it matches, and each control bit as the OR of the patterns
  that set it. (`legal` is the OR of the patterns of the instructions BOOM
  knows; an instruction outside it is illegal.)

  Around the table: immediates and register specifiers are fields of the
  instruction; the exception is the front end's (interrupt, breakpoint,
  fetch fault) or decode's (illegal instruction, FP off, CSR access the CSR
  file refuses, privileged instruction).
-/
namespace Examples.Boom.Control
set_option maxHeartbeats 0
set_option maxRecDepth 100000

-- The decoder's product terms: instruction bit patterns (bit 31 first,
-- `?` free), with the RV64GC instructions each one matches (`*`: in part).
def dec0 : Nat × Nat := bitPat "??????????????????0??????0000011"  -- LB LH LBU LHU
def dec1 : Nat × Nat := bitPat "???????????????????0?????0000011"  -- LB LW LBU LWU
def dec2 : Nat × Nat := bitPat "?????????????????01??????0000111"  -- FLW FLD
def dec3 : Nat × Nat := bitPat "?????????????????01??????0000?11"  -- LW LD FLW FLD
def dec4 : Nat × Nat := bitPat "?????????????????000?????0001111"  -- FENCE
def dec5 : Nat × Nat := bitPat "?????????????????001?????0001111"  -- FENCE.I
def dec6 : Nat × Nat := bitPat "?????????????????00??????0001111"  -- FENCE FENCE.I
def dec7 : Nat × Nat := bitPat "?????????????????000?????0010011"  -- ADDI
def dec8 : Nat × Nat := bitPat "000000???????????001?????0010011"  -- SLLI
def dec9 : Nat × Nat := bitPat "?????????????????01??????0010011"  -- SLTI SLTIU
def dec10 : Nat × Nat := bitPat "?????????????????100?????0010011"  -- XORI
def dec11 : Nat × Nat := bitPat "0?0000???????????101?????0010011"  -- SRLI SRAI
def dec12 : Nat × Nat := bitPat "?????????????????11??????0010011"  -- ORI ANDI
def dec13 : Nat × Nat := bitPat "000000????????????01?????0010011"  -- SLLI SRLI
def dec14 : Nat × Nat := bitPat "??????????????????11?????0010011"  -- SLTIU ANDI
def dec15 : Nat × Nat := bitPat "??????????????????1??????0010011"  -- SLTI SLTIU ORI ANDI
def dec16 : Nat × Nat := bitPat "???????????????????0?????0010011"  -- ADDI SLTI XORI ORI
def dec17 : Nat × Nat := bitPat "?????????????????????????0010111"  -- AUIPC
def dec18 : Nat × Nat := bitPat "?????????????????000?????0011011"  -- ADDIW
def dec19 : Nat × Nat := bitPat "0?00000??????????101?????0011011"  -- SRLIW SRAIW
def dec20 : Nat × Nat := bitPat "0000000???????????01?????0011011"  -- SLLIW SRLIW
def dec21 : Nat × Nat := bitPat "?????????????????000?????001?011"  -- ADDI ADDIW
def dec22 : Nat × Nat := bitPat "??????????????????10?????00?0011"  -- LW LWU SLTI ORI
def dec23 : Nat × Nat := bitPat "???????????????????0?????00?0011"  -- LB LW LBU LWU ADDI SLTI XORI +1
def dec24 : Nat × Nat := bitPat "?????????????????0???????0100011"  -- SB SH SW SD
def dec25 : Nat × Nat := bitPat "?????????????????01??????0100111"  -- FSW FSD
def dec26 : Nat × Nat := bitPat "?????????????????01??????0100?11"  -- SW SD FSW FSD
def dec27 : Nat × Nat := bitPat "00010??00000?????01??????0101111"  -- LR.W LR.D
def dec28 : Nat × Nat := bitPat "00011????????????01??????0101111"  -- SC.W SC.D
def dec29 : Nat × Nat := bitPat "000?1????????????01??????0101111"  -- SC.W AMOSWAP.W SC.D AMOSWAP.D
def dec30 : Nat × Nat := bitPat "1??00????????????01??????0101111"  -- AMOMIN.W AMOMAX.W AMOMINU.W AMOMAXU.W AMOMIN.D AMOMAX.D AMOMINU.D +1
def dec31 : Nat × Nat := bitPat "?1?00????????????01??????0101111"  -- AMOAND.W AMOOR.W AMOMINU.W AMOMAXU.W AMOAND.D AMOOR.D AMOMINU.D +1
def dec32 : Nat × Nat := bitPat "??100????????????01??????0101111"  -- AMOXOR.W AMOAND.W AMOMAX.W AMOMAXU.W AMOXOR.D AMOAND.D AMOMAX.D +1
def dec33 : Nat × Nat := bitPat "???00????????????01??????0101111"  -- AMOADD.W AMOXOR.W AMOAND.W AMOOR.W AMOMIN.W AMOMAX.W AMOMINU.W +9
def dec34 : Nat × Nat := bitPat "00010??00000?????????????0101111"  -- LR.W LR.D
def dec35 : Nat × Nat := bitPat "0100000??????????000?????0110011"  -- SUB
def dec36 : Nat × Nat := bitPat "0000001??????????001?????0110011"  -- MULH
def dec37 : Nat × Nat := bitPat "0000000??????????00??????0110011"  -- ADD SLL
def dec38 : Nat × Nat := bitPat "000000???????????010?????0110011"  -- SLT MULHSU
def dec39 : Nat × Nat := bitPat "0000001??????????01??????0110011"  -- MULHSU MULHU
def dec40 : Nat × Nat := bitPat "0000001??????????0???????0110011"  -- MUL MULH MULHSU MULHU
def dec41 : Nat × Nat := bitPat "0?00000??????????101?????0110011"  -- SRL SRA
def dec42 : Nat × Nat := bitPat "0000000??????????1?0?????0110011"  -- XOR OR
def dec43 : Nat × Nat := bitPat "0000000??????????1?1?????0110011"  -- SRL AND
def dec44 : Nat × Nat := bitPat "0000001??????????1???????0110011"  -- DIV DIVU REM REMU
def dec45 : Nat × Nat := bitPat "000000???????????1???????0110011"  -- XOR SRL OR AND DIV DIVU REM +1
def dec46 : Nat × Nat := bitPat "0000000???????????00?????0110011"  -- ADD XOR
def dec47 : Nat × Nat := bitPat "0000001???????????11?????0110011"  -- MULHU REMU
def dec48 : Nat × Nat := bitPat "000000????????????1??????0110011"  -- SLT SLTU OR AND MULHSU MULHU REM +1
def dec49 : Nat × Nat := bitPat "0000000????????????1?????0110011"  -- SLL SLTU SRL AND
def dec50 : Nat × Nat := bitPat "0000000??????????????????0110011"  -- ADD SLL SLT SLTU XOR SRL OR +1
def dec51 : Nat × Nat := bitPat "0000001??????????????????0110011"  -- MUL MULH MULHSU MULHU DIV DIVU REM +1
def dec52 : Nat × Nat := bitPat "000000???????????????????0110011"  -- ADD SLL SLT SLTU XOR SRL OR +9
def dec53 : Nat × Nat := bitPat "?????????????????????????0110111"  -- LUI
def dec54 : Nat × Nat := bitPat "000000???????????000?????0111011"  -- ADDW MULW
def dec55 : Nat × Nat := bitPat "0100000??????????000?????0111011"  -- SUBW
def dec56 : Nat × Nat := bitPat "0?00000??????????000?????0111011"  -- ADDW SUBW
def dec57 : Nat × Nat := bitPat "0?00000??????????101?????0111011"  -- SRLW SRAW
def dec58 : Nat × Nat := bitPat "0000001??????????10??????0111011"  -- DIVW DIVUW
def dec59 : Nat × Nat := bitPat "0000001??????????111?????0111011"  -- REMUW
def dec60 : Nat × Nat := bitPat "0000001??????????1?0?????0111011"  -- DIVW REMW
def dec61 : Nat × Nat := bitPat "0000000???????????01?????0111011"  -- SLLW SRLW
def dec62 : Nat × Nat := bitPat "0000001??????????000?????011?011"  -- MUL MULW
def dec63 : Nat × Nat := bitPat "000000???????????000?????011?011"  -- ADD MUL ADDW MULW
def dec64 : Nat × Nat := bitPat "0?00000??????????000?????011?011"  -- ADD SUB ADDW SUBW
def dec65 : Nat × Nat := bitPat "0000000??????????00??????011?011"  -- ADD SLL ADDW SLLW
def dec66 : Nat × Nat := bitPat "000000???????????101?????011?011"  -- SRL DIVU SRLW DIVUW
def dec67 : Nat × Nat := bitPat "0?00000??????????101?????011?011"  -- SRL SRA SRLW SRAW
def dec68 : Nat × Nat := bitPat "0000001??????????10??????011?011"  -- DIV DIVU DIVW DIVUW
def dec69 : Nat × Nat := bitPat "0000001??????????110?????011?011"  -- REM REMW
def dec70 : Nat × Nat := bitPat "0000001??????????1?0?????011?011"  -- DIV REM DIVW REMW
def dec71 : Nat × Nat := bitPat "0000001??????????1???????011?011"  -- DIV DIVU REM REMU DIVW DIVUW REMW +1
def dec72 : Nat × Nat := bitPat "0000001???????????00?????011?011"  -- MUL DIV MULW DIVW
def dec73 : Nat × Nat := bitPat "?????????????????0???????0?00011"  -- LB LH LW LD SB SH SW +1
def dec74 : Nat × Nat := bitPat "?????????????????010?????0?00111"  -- FLW FSW
def dec75 : Nat × Nat := bitPat "?????????????????01??????0?00111"  -- FLW FLD FSW FSD
def dec76 : Nat × Nat := bitPat "?????????????????01??????0?00?11"  -- LW LD SW SD FLW FLD FSW +1
def dec77 : Nat × Nat := bitPat "000000????????????01?????0?10011"  -- SLLI SRLI SLL SRL MULH DIVU
def dec78 : Nat × Nat := bitPat "?????????????????????????0?10111"  -- LUI AUIPC
def dec79 : Nat × Nat := bitPat "0000000??????????001?????0?11011"  -- SLLIW SLLW
def dec80 : Nat × Nat := bitPat "0?00000??????????101?????0?11011"  -- SRLIW SRAIW SRLW SRAW
def dec81 : Nat × Nat := bitPat "0000000???????????01?????0?11011"  -- SLLIW SRLIW SLLW SRLW
def dec82 : Nat × Nat := bitPat "?????0???????????????????1000011"  -- FMADD.S FMADD.D
def dec83 : Nat × Nat := bitPat "?????00??????????????????1000?11"  -- FMADD.S FMSUB.S
def dec84 : Nat × Nat := bitPat "?????01??????????????????1001011"  -- FNMSUB.D
def dec85 : Nat × Nat := bitPat "?????0???????????????????1001011"  -- FNMSUB.S FNMSUB.D
def dec86 : Nat × Nat := bitPat "?????0???????????????????1001111"  -- FNMADD.S FNMADD.D
def dec87 : Nat × Nat := bitPat "?????00??????????????????100?111"  -- FMSUB.S FNMADD.S
def dec88 : Nat × Nat := bitPat "?????0???????????????????100?111"  -- FMSUB.S FNMADD.S FMSUB.D FNMADD.D
def dec89 : Nat × Nat := bitPat "?????00??????????????????100??11"  -- FMADD.S FMSUB.S FNMSUB.S FNMADD.S
def dec90 : Nat × Nat := bitPat "?????01??????????????????100??11"  -- FMADD.D FMSUB.D FNMSUB.D FNMADD.D
def dec91 : Nat × Nat := bitPat "?????0???????????????????100??11"  -- FMADD.S FMSUB.S FNMSUB.S FNMADD.S FMADD.D FMSUB.D FNMSUB.D +1
def dec92 : Nat × Nat := bitPat "?????????????????????????100??11"  -- FMADD.S FMSUB.S FNMSUB.S FNMADD.S FMADD.D FMSUB.D FNMSUB.D +1
def dec93 : Nat × Nat := bitPat "111100?00000?????000?????1010011"  -- FMV.W.X FMV.D.X
def dec94 : Nat × Nat := bitPat "111?00000000?????000?????1010011"  -- FMV.X.W FMV.W.X
def dec95 : Nat × Nat := bitPat "111?00100000?????000?????1010011"  -- FMV.X.D FMV.D.X
def dec96 : Nat × Nat := bitPat "111?00?00000?????000?????1010011"  -- FMV.X.W FMV.X.D FMV.W.X FMV.D.X
def dec97 : Nat × Nat := bitPat "111000?00000?????001?????1010011"  -- FCLASS.S FCLASS.D
def dec98 : Nat × Nat := bitPat "001000???????????00??????1010011"  -- FSGNJ.S FSGNJN.S FSGNJ.D FSGNJN.D
def dec99 : Nat × Nat := bitPat "001010???????????00??????1010011"  -- FMIN.S FMAX.S FMIN.D FMAX.D
def dec100 : Nat × Nat := bitPat "0010?00??????????00??????1010011"  -- FSGNJ.S FSGNJN.S FMIN.S FMAX.S
def dec101 : Nat × Nat := bitPat "0010?01??????????00??????1010011"  -- FSGNJ.D FSGNJN.D FMIN.D FMAX.D
def dec102 : Nat × Nat := bitPat "0010?0???????????00??????1010011"  -- FSGNJ.S FSGNJN.S FMIN.S FMAX.S FSGNJ.D FSGNJN.D FMIN.D +1
def dec103 : Nat × Nat := bitPat "101000???????????00??????1010011"  -- FLT.S FLE.S FLT.D FLE.D
def dec104 : Nat × Nat := bitPat "111000000000?????00??????1010011"  -- FCLASS.S FMV.X.W
def dec105 : Nat × Nat := bitPat "111000100000?????00??????1010011"  -- FCLASS.D FMV.X.D
def dec106 : Nat × Nat := bitPat "111000?00000?????00??????1010011"  -- FCLASS.S FCLASS.D FMV.X.W FMV.X.D
def dec107 : Nat × Nat := bitPat "?010000??????????00??????1010011"  -- FSGNJ.S FSGNJN.S FLT.S FLE.S
def dec108 : Nat × Nat := bitPat "?010001??????????00??????1010011"  -- FSGNJ.D FSGNJN.D FLT.D FLE.D
def dec109 : Nat × Nat := bitPat "?01000???????????00??????1010011"  -- FSGNJ.S FSGNJN.S FLT.S FLE.S FSGNJ.D FSGNJN.D FLT.D +1
def dec110 : Nat × Nat := bitPat "001000???????????0?0?????1010011"  -- FSGNJ.S FSGNJX.S FSGNJ.D FSGNJX.D
def dec111 : Nat × Nat := bitPat "101000???????????0?0?????1010011"  -- FEQ.S FLE.S FEQ.D FLE.D
def dec112 : Nat × Nat := bitPat "?010000??????????0?0?????1010011"  -- FSGNJ.S FSGNJX.S FEQ.S FLE.S
def dec113 : Nat × Nat := bitPat "?010001??????????0?0?????1010011"  -- FSGNJ.D FSGNJX.D FEQ.D FLE.D
def dec114 : Nat × Nat := bitPat "?01000???????????0?0?????1010011"  -- FSGNJ.S FSGNJX.S FEQ.S FLE.S FSGNJ.D FSGNJX.D FEQ.D +1
def dec115 : Nat × Nat := bitPat "0000000??????????????????1010011"  -- FADD.S
def dec116 : Nat × Nat := bitPat "000000???????????????????1010011"  -- FADD.S FADD.D
def dec117 : Nat × Nat := bitPat "0000101??????????????????1010011"  -- FSUB.D
def dec118 : Nat × Nat := bitPat "000010???????????????????1010011"  -- FSUB.S FSUB.D
def dec119 : Nat × Nat := bitPat "0000?01??????????????????1010011"  -- FADD.D FSUB.D
def dec120 : Nat × Nat := bitPat "0000?0???????????????????1010011"  -- FADD.S FSUB.S FADD.D FSUB.D
def dec121 : Nat × Nat := bitPat "000100???????????????????1010011"  -- FMUL.S FMUL.D
def dec122 : Nat × Nat := bitPat "000110???????????????????1010011"  -- FDIV.S FDIV.D
def dec123 : Nat × Nat := bitPat "0001?00??????????????????1010011"  -- FMUL.S FDIV.S
def dec124 : Nat × Nat := bitPat "0001?01??????????????????1010011"  -- FMUL.D FDIV.D
def dec125 : Nat × Nat := bitPat "000?000??????????????????1010011"  -- FADD.S FMUL.S
def dec126 : Nat × Nat := bitPat "000?00???????????????????1010011"  -- FADD.S FMUL.S FADD.D FMUL.D
def dec127 : Nat × Nat := bitPat "000?101??????????????????1010011"  -- FSUB.D FDIV.D
def dec128 : Nat × Nat := bitPat "000??00??????????????????1010011"  -- FADD.S FSUB.S FMUL.S FDIV.S
def dec129 : Nat × Nat := bitPat "000??0???????????????????1010011"  -- FADD.S FSUB.S FMUL.S FDIV.S FADD.D FSUB.D FMUL.D +1
def dec130 : Nat × Nat := bitPat "010000000001?????????????1010011"  -- FCVT.S.D
def dec131 : Nat × Nat := bitPat "010000100000?????????????1010011"  -- FCVT.D.S
def dec132 : Nat × Nat := bitPat "010110000000?????????????1010011"  -- FSQRT.S
def dec133 : Nat × Nat := bitPat "010110100000?????????????1010011"  -- FSQRT.D
def dec134 : Nat × Nat := bitPat "010110?00000?????????????1010011"  -- FSQRT.S FSQRT.D
def dec135 : Nat × Nat := bitPat "110000?000???????????????1010011"  -- FCVT.W.S FCVT.WU.S FCVT.L.S FCVT.LU.S FCVT.W.D FCVT.WU.D FCVT.L.D +1
def dec136 : Nat × Nat := bitPat "110100?000???????????????1010011"  -- FCVT.S.W FCVT.S.WU FCVT.S.L FCVT.S.LU FCVT.D.W FCVT.D.WU FCVT.D.L +1
def dec137 : Nat × Nat := bitPat "110?000000???????????????1010011"  -- FCVT.W.S FCVT.S.W FCVT.WU.S FCVT.S.WU FCVT.L.S FCVT.S.L FCVT.LU.S +1
def dec138 : Nat × Nat := bitPat "110?001000???????????????1010011"  -- FCVT.W.D FCVT.D.W FCVT.WU.D FCVT.D.WU FCVT.L.D FCVT.D.L FCVT.LU.D +1
def dec139 : Nat × Nat := bitPat "110?00?000???????????????1010011"  -- FCVT.W.S FCVT.S.W FCVT.WU.S FCVT.S.WU FCVT.L.S FCVT.S.L FCVT.LU.S +9
def dec140 : Nat × Nat := bitPat "11??00?00000?????????????1010011"  -- FCLASS.S FCVT.W.S FCVT.S.W FCLASS.D FCVT.W.D FCVT.D.W FMV.X.W +3
def dec141 : Nat × Nat := bitPat "?10000000001?????????????1010011"  -- FCVT.WU.S FCVT.S.D
def dec142 : Nat × Nat := bitPat "?10000100000?????????????1010011"  -- FCVT.W.D FCVT.D.S
def dec143 : Nat × Nat := bitPat "?????????????????001?????1100011"  -- BNE
def dec144 : Nat × Nat := bitPat "?????????????????11??????1100011"  -- BLTU BGEU
def dec145 : Nat × Nat := bitPat "?????????????????1?0?????1100011"  -- BLT BLTU
def dec146 : Nat × Nat := bitPat "?????????????????1?1?????1100011"  -- BGE BGEU
def dec147 : Nat × Nat := bitPat "?????????????????1???????1100011"  -- BLT BGE BLTU BGEU
def dec148 : Nat × Nat := bitPat "??????????????????0??????1100011"  -- BEQ BNE BLT BGE
def dec149 : Nat × Nat := bitPat "?????????????????000?????1100111"  -- JALR
def dec150 : Nat × Nat := bitPat "?????????????????000?????1100?11"  -- JALR BEQ
def dec151 : Nat × Nat := bitPat "?????????????????????????1101111"  -- JAL
def dec152 : Nat × Nat := bitPat "00000000000?00000000000001110011"  -- ECALL EBREAK
def dec153 : Nat × Nat := bitPat "00010000010100000000000001110011"  -- WFI
def dec154 : Nat × Nat := bitPat "0001001??????????000000001110011"  -- SFENCE.VMA
def dec155 : Nat × Nat := bitPat "0001001??????????000??0001110011"  -- SFENCE.VMA
def dec156 : Nat × Nat := bitPat "00?10000001000000000000001110011"  -- MRET SRET
def dec157 : Nat × Nat := bitPat "01111011001000000000000001110011"  -- DRET
def dec158 : Nat × Nat := bitPat "?????????????????001?????1110011"  -- CSRRW
def dec159 : Nat × Nat := bitPat "0001001??????????00???0001110011"  -- SFENCE.VMA CSRRW*
def dec160 : Nat × Nat := bitPat "?????????????????010?????1110011"  -- CSRRS
def dec161 : Nat × Nat := bitPat "?????????????????11??????1110011"  -- CSRRSI CSRRCI
def dec162 : Nat × Nat := bitPat "?????????????????1?1?????1110011"  -- CSRRWI CSRRCI
def dec163 : Nat × Nat := bitPat "??????????????????10?????1110011"  -- CSRRS CSRRSI
def dec164 : Nat × Nat := bitPat "??????????????????11?????1110011"  -- CSRRC CSRRCI
def dec165 : Nat × Nat := bitPat "??????????????????1??????1110011"  -- CSRRS CSRRC CSRRSI CSRRCI
def dec166 : Nat × Nat := bitPat "???????????????????1?????1110011"  -- CSRRW CSRRC CSRRWI CSRRCI
def dec167 : Nat × Nat := bitPat "0001001???????????????0001110011"  -- SFENCE.VMA CSRRW* CSRRS* CSRRC* CSRRWI* CSRRSI* CSRRCI*
def dec168 : Nat × Nat := bitPat "00000000000?0000000000000111???1"  -- ECALL EBREAK
def dec169 : Nat × Nat := bitPat "00?1000000100000000000000111???1"  -- MRET SRET
def dec170 : Nat × Nat := bitPat "0001000001010000000000000111????"  -- WFI
def dec171 : Nat × Nat := bitPat "0111101100100000000000000111????"  -- DRET
def dec172 : Nat × Nat := bitPat "?????????????????001?????11?0011"  -- BNE CSRRW
def dec173 : Nat × Nat := bitPat "??????????????????01?????11?0011"  -- BNE BGE CSRRW CSRRWI

xblue module mkDecodeUnit;
  input MicroOp io_enq_uop except {
    debug_tsrc, xcpt_ma_if, fp_single, fp_val, frs3_en, lrs2_rtype, lrs1_rtype, dst_rtype,
    ldst_val, lrs3, lrs2, lrs1, ldst, ldst_is_rs1, flush_on_commit, is_unique, is_sys_pc2epc,
    uses_stq, uses_ldq, is_amo, is_fencei, is_fence, mem_signed, mem_size, mem_cmd, bypassable,
    exc_cause, exception, stale_pdst, ppred_busy, prs3_busy, prs2_busy, prs1_busy, ppred, prs3,
    prs2, prs1, pdst, rxq_idx, stq_idx, ldq_idx, rob_idx, csr_addr, imm_packed, br_tag, br_mask,
    is_jal, is_jalr, is_br, iw_p2_poisoned, iw_p1_poisoned, iw_state, ctrl_is_std, ctrl_is_sta,
    ctrl_is_load, ctrl_csr_cmd, ctrl_fcn_dw, ctrl_op_fcn, ctrl_imm_sel, ctrl_op2_sel,
    ctrl_op1_sel, ctrl_br_type, fu_code, iq_type, uopc};
  input Bool     io_csr_decode_fp_illegal;
  input Bool     io_csr_decode_read_illegal;
  input Bool     io_csr_decode_write_illegal;
  input Bool     io_csr_decode_write_flush;
  input Bool     io_csr_decode_system_illegal;
  input Bool     io_interrupt;
  input Bit#(64) io_interrupt_cause;

  Bit#(32) inst = io_enq_uop.inst;

  -- which patterns the instruction matches
  Bool p0 = fits(inst, dec0);
  Bool p1 = fits(inst, dec1);
  Bool p2 = fits(inst, dec2);
  Bool p3 = fits(inst, dec3);
  Bool p4 = fits(inst, dec4);
  Bool p5 = fits(inst, dec5);
  Bool p6 = fits(inst, dec6);
  Bool p7 = fits(inst, dec7);
  Bool p8 = fits(inst, dec8);
  Bool p9 = fits(inst, dec9);
  Bool p10 = fits(inst, dec10);
  Bool p11 = fits(inst, dec11);
  Bool p12 = fits(inst, dec12);
  Bool p13 = fits(inst, dec13);
  Bool p14 = fits(inst, dec14);
  Bool p15 = fits(inst, dec15);
  Bool p16 = fits(inst, dec16);
  Bool p17 = fits(inst, dec17);
  Bool p18 = fits(inst, dec18);
  Bool p19 = fits(inst, dec19);
  Bool p20 = fits(inst, dec20);
  Bool p21 = fits(inst, dec21);
  Bool p22 = fits(inst, dec22);
  Bool p23 = fits(inst, dec23);
  Bool p24 = fits(inst, dec24);
  Bool p25 = fits(inst, dec25);
  Bool p26 = fits(inst, dec26);
  Bool p27 = fits(inst, dec27);
  Bool p28 = fits(inst, dec28);
  Bool p29 = fits(inst, dec29);
  Bool p30 = fits(inst, dec30);
  Bool p31 = fits(inst, dec31);
  Bool p32 = fits(inst, dec32);
  Bool p33 = fits(inst, dec33);
  Bool p34 = fits(inst, dec34);
  Bool p35 = fits(inst, dec35);
  Bool p36 = fits(inst, dec36);
  Bool p37 = fits(inst, dec37);
  Bool p38 = fits(inst, dec38);
  Bool p39 = fits(inst, dec39);
  Bool p40 = fits(inst, dec40);
  Bool p41 = fits(inst, dec41);
  Bool p42 = fits(inst, dec42);
  Bool p43 = fits(inst, dec43);
  Bool p44 = fits(inst, dec44);
  Bool p45 = fits(inst, dec45);
  Bool p46 = fits(inst, dec46);
  Bool p47 = fits(inst, dec47);
  Bool p48 = fits(inst, dec48);
  Bool p49 = fits(inst, dec49);
  Bool p50 = fits(inst, dec50);
  Bool p51 = fits(inst, dec51);
  Bool p52 = fits(inst, dec52);
  Bool p53 = fits(inst, dec53);
  Bool p54 = fits(inst, dec54);
  Bool p55 = fits(inst, dec55);
  Bool p56 = fits(inst, dec56);
  Bool p57 = fits(inst, dec57);
  Bool p58 = fits(inst, dec58);
  Bool p59 = fits(inst, dec59);
  Bool p60 = fits(inst, dec60);
  Bool p61 = fits(inst, dec61);
  Bool p62 = fits(inst, dec62);
  Bool p63 = fits(inst, dec63);
  Bool p64 = fits(inst, dec64);
  Bool p65 = fits(inst, dec65);
  Bool p66 = fits(inst, dec66);
  Bool p67 = fits(inst, dec67);
  Bool p68 = fits(inst, dec68);
  Bool p69 = fits(inst, dec69);
  Bool p70 = fits(inst, dec70);
  Bool p71 = fits(inst, dec71);
  Bool p72 = fits(inst, dec72);
  Bool p73 = fits(inst, dec73);
  Bool p74 = fits(inst, dec74);
  Bool p75 = fits(inst, dec75);
  Bool p76 = fits(inst, dec76);
  Bool p77 = fits(inst, dec77);
  Bool p78 = fits(inst, dec78);
  Bool p79 = fits(inst, dec79);
  Bool p80 = fits(inst, dec80);
  Bool p81 = fits(inst, dec81);
  Bool p82 = fits(inst, dec82);
  Bool p83 = fits(inst, dec83);
  Bool p84 = fits(inst, dec84);
  Bool p85 = fits(inst, dec85);
  Bool p86 = fits(inst, dec86);
  Bool p87 = fits(inst, dec87);
  Bool p88 = fits(inst, dec88);
  Bool p89 = fits(inst, dec89);
  Bool p90 = fits(inst, dec90);
  Bool p91 = fits(inst, dec91);
  Bool p92 = fits(inst, dec92);
  Bool p93 = fits(inst, dec93);
  Bool p94 = fits(inst, dec94);
  Bool p95 = fits(inst, dec95);
  Bool p96 = fits(inst, dec96);
  Bool p97 = fits(inst, dec97);
  Bool p98 = fits(inst, dec98);
  Bool p99 = fits(inst, dec99);
  Bool p100 = fits(inst, dec100);
  Bool p101 = fits(inst, dec101);
  Bool p102 = fits(inst, dec102);
  Bool p103 = fits(inst, dec103);
  Bool p104 = fits(inst, dec104);
  Bool p105 = fits(inst, dec105);
  Bool p106 = fits(inst, dec106);
  Bool p107 = fits(inst, dec107);
  Bool p108 = fits(inst, dec108);
  Bool p109 = fits(inst, dec109);
  Bool p110 = fits(inst, dec110);
  Bool p111 = fits(inst, dec111);
  Bool p112 = fits(inst, dec112);
  Bool p113 = fits(inst, dec113);
  Bool p114 = fits(inst, dec114);
  Bool p115 = fits(inst, dec115);
  Bool p116 = fits(inst, dec116);
  Bool p117 = fits(inst, dec117);
  Bool p118 = fits(inst, dec118);
  Bool p119 = fits(inst, dec119);
  Bool p120 = fits(inst, dec120);
  Bool p121 = fits(inst, dec121);
  Bool p122 = fits(inst, dec122);
  Bool p123 = fits(inst, dec123);
  Bool p124 = fits(inst, dec124);
  Bool p125 = fits(inst, dec125);
  Bool p126 = fits(inst, dec126);
  Bool p127 = fits(inst, dec127);
  Bool p128 = fits(inst, dec128);
  Bool p129 = fits(inst, dec129);
  Bool p130 = fits(inst, dec130);
  Bool p131 = fits(inst, dec131);
  Bool p132 = fits(inst, dec132);
  Bool p133 = fits(inst, dec133);
  Bool p134 = fits(inst, dec134);
  Bool p135 = fits(inst, dec135);
  Bool p136 = fits(inst, dec136);
  Bool p137 = fits(inst, dec137);
  Bool p138 = fits(inst, dec138);
  Bool p139 = fits(inst, dec139);
  Bool p140 = fits(inst, dec140);
  Bool p141 = fits(inst, dec141);
  Bool p142 = fits(inst, dec142);
  Bool p143 = fits(inst, dec143);
  Bool p144 = fits(inst, dec144);
  Bool p145 = fits(inst, dec145);
  Bool p146 = fits(inst, dec146);
  Bool p147 = fits(inst, dec147);
  Bool p148 = fits(inst, dec148);
  Bool p149 = fits(inst, dec149);
  Bool p150 = fits(inst, dec150);
  Bool p151 = fits(inst, dec151);
  Bool p152 = fits(inst, dec152);
  Bool p153 = fits(inst, dec153);
  Bool p154 = fits(inst, dec154);
  Bool p155 = fits(inst, dec155);
  Bool p156 = fits(inst, dec156);
  Bool p157 = fits(inst, dec157);
  Bool p158 = fits(inst, dec158);
  Bool p159 = fits(inst, dec159);
  Bool p160 = fits(inst, dec160);
  Bool p161 = fits(inst, dec161);
  Bool p162 = fits(inst, dec162);
  Bool p163 = fits(inst, dec163);
  Bool p164 = fits(inst, dec164);
  Bool p165 = fits(inst, dec165);
  Bool p166 = fits(inst, dec166);
  Bool p167 = fits(inst, dec167);
  Bool p168 = fits(inst, dec168);
  Bool p169 = fits(inst, dec169);
  Bool p170 = fits(inst, dec170);
  Bool p171 = fits(inst, dec171);
  Bool p172 = fits(inst, dec172);
  Bool p173 = fits(inst, dec173);

  -- each control bit is the OR of the patterns that set it (most significant bit first)
  Bit#(7) uopc = {
    (p29 || p33 || p59 || p92 || p102 || p109 || p114 || p129 || p134 || p139 || p140 || p141 || p142 || p155 || p168 || p169 || p170 || p171),
    (p4 || p17 || p18 || p51 || p56 || p68 || p70 || p72 || p80 || p81 || p85 || p90 || p122 || p134 || p149 || p151 || p155 || p161 || p162 || p164 || p168 || p169 || p170 || p171),
    (p35 || p45 || p48 || p51 || p66 || p67 || p70 || p72 || p80 || p83 || p87 || p97 || p99 || p103 || p111 || p120 || p126 || p147 || p148 || p160 || p172),
    (p4 || p9 || p10 || p11 || p13 || p18 || p44 || p54 || p56 || p65 || p68 || p70 || p79 || p83 || p87 || p98 || p110 || p118 || p119 || p121 || p133 || p139 || p141 || p142 || p147 || p148 || p159 || p160 || p168 || p169 || p170 || p171 || p172),
    (p7 || p11 || p12 || p40 || p41 || p42 || p47 || p56 || p58 || p60 || p65 || p78 || p79 || p83 || p84 || p87 || p96 || p99 || p115 || p122 || p124 || p132 || p139 || p145 || p149 || p151 || p158 || p160),
    (p4 || p8 || p12 || p14 || p17 || p18 || p24 || p26 || p29 || p33 || p37 || p39 || p41 || p49 || p66 || p69 || p81 || p88 || p106 || p116 || p127 || p132 || p135 || p141 || p142 || p146 || p149 || p158 || p159 || p161 || p163 || p168 || p169 || p171),
    (p0 || p3 || p13 || p17 || p21 || p22 || p29 || p33 || p34 || p36 || p38 || p43 || p46 || p55 || p57 || p61 || p70 || p82 || p86 || p95 || p101 || p105 || p108 || p113 || p117 || p123 || p125 || p132 || p138 || p142 || p143 || p144 || p151 || p155 || p160 || p162 || p170)};
  Bit#(2) dst_type = {
    !(p0 || p3 || p11 || p15 || p21 || p23 || p27 || p29 || p33 || p52 || p63 || p64 || p67 || p71 || p77 || p78 || p80 || p81 || p91 || p96 || p102 || p106 || p109 || p114 || p129 || p134 || p139 || p141 || p142 || p149 || p151 || p165 || p166),
    (p2 || p91 || p93 || p102 || p110 || p129 || p130 || p131 || p134 || p136)};
  Bit#(3) imm_sel = {
    p151,
    (p78 || p147 || p148),
    (p24 || p26 || p78)};
  Bit#(5) mem_cmd = {
    p167,
    p33,
    (p29 || p30 || p34 || p167),
    (p28 || p31 || p34),
    (p24 || p26 || p28 || p32)};
  Bit#(3) csr_cmd = {
    (p165 || p166 || p168 || p169 || p170 || p171),
    p165,
    p166};
  Bit#(3) iq_type = {
    (p25 || p91 || p102 || p106 || p109 || p114 || p129 || p134 || p135 || p141 || p142),
    (p0 || p1 || p27 || p29 || p33 || p73 || p76 || p154),
    !(p0 || p1 || p27 || p29 || p33 || p73 || p76 || p91 || p102 || p106 || p109 || p114 || p129 || p134 || p135 || p141 || p142 || p154)};
  Bit#(10) fu_code = {
    (p25 || p103 || p106 || p111 || p135),
    (p93 || p136),
    (p122 || p134),
    (p92 || p102 || p110 || p120 || p126 || p130 || p131),
    (p165 || p166 || p168 || p169 || p170 || p171),
    p71,
    (p40 || p62),
    (p0 || p1 || p4 || p29 || p33 || p34 || p73 || p76 || p155),
    (p17 || p149 || p151),
    (p11 || p13 || p15 || p16 || p21 || p50 || p53 || p64 || p67 || p80 || p81 || p147 || p148)};
  Bit#(2) rs1_type = {
    (p6 || p78 || p151 || p161 || p162 || p168 || p169 || p170 || p171),
    (p92 || p102 || p106 || p109 || p114 || p129 || p134 || p135 || p141 || p142 || p161 || p162)};
  Bit#(2) rs2_type = {
    (p0 || p3 || p6 || p11 || p13 || p15 || p19 || p20 || p21 || p23 || p34 || p78 || p134 || p139 || p140 || p141 || p142 || p149 || p151 || p165 || p166 || p168 || p169 || p170 || p171),
    (p25 || p92 || p102 || p109 || p114 || p129)};
  Bool is_br = (p147 || p148);
  Bool bypassable = (p11 || p13 || p15 || p16 || p21 || p50 || p53 || p64 || p67 || p80 || p81);
  Bool is_fence = p4;
  Bool is_fencei = p5;
  Bool is_amo = (p29 || p33);
  Bool uses_ldq = (p0 || p1 || p3 || p34);
  Bool uses_stq = (p4 || p24 || p26 || p29 || p33);
  Bool is_sys_pc2epc = p152;
  Bool is_unique = (p6 || p27 || p29 || p33 || p152 || p153 || p154 || p156 || p157 || p165 || p166);
  Bool frs3_en = p92;
  Bool fp_val = (p75 || p91 || p96 || p102 || p106 || p109 || p114 || p129 || p134 || p139 || p141 || p142);
  Bool fp_single = (p74 || p89 || p94 || p100 || p104 || p107 || p112 || p128 || p132 || p137 || p141);
  Bool flush = (p6 || p29 || p33 || p34 || p165 || p166 || p167 || p168 || p169 || p170 || p171);
  Bool legal = (p0 || p6 || p11 || p15 || p21 || p23 || p27 || p29 || p33 || p52 || p63 || p64 || p67 || p71 || p73 || p76 || p77 || p78 || p80 || p81 || p91 || p96 || p102 || p106 || p109 || p114 || p129 || p134 || p139 || p141 || p142 || p147 || p150 || p151 || p152 || p153 || p154 || p156 || p157 || p165 || p173);

  -- CSR access: rw, rs, rc (6, 7 read; rs/rc with rs1 = x0 only read)
  Bit#(5) rs1 = inst[19:15];
  Bool csr_en  = csr_cmd == 6 || csr_cmd == 7 || csr_cmd == 5;
  Bool csr_ren = (csr_cmd == 6 || csr_cmd == 7) && rs1 == 0;
  Bool interrupt = io_interrupt && !io_enq_uop.is_sfb;
  Bool illegal = !legal
    || (fp_val && io_csr_decode_fp_illegal)
    || (csr_en && (io_csr_decode_read_illegal || (!csr_ren && io_csr_decode_write_illegal)))
    || ((uopc == 7'h6b || csr_cmd == 4) && io_csr_decode_system_illegal);   -- SFENCE.VMA, privileged
  Bool exception = interrupt || io_enq_uop.bp_debug_if || io_enq_uop.bp_xcpt_if
    || io_enq_uop.xcpt_pf_if || io_enq_uop.xcpt_ae_if || illegal;
  -- cause: interrupt, then debug breakpoint 14, breakpoint 3, fetch page fault 12,
  -- fetch access fault 1, illegal instruction 2
  Bit#(64) cause = interrupt ? io_interrupt_cause
    : io_enq_uop.bp_debug_if ? 14 : io_enq_uop.bp_xcpt_if ? 3 : io_enq_uop.xcpt_pf_if ? 12
    : io_enq_uop.xcpt_ae_if ? 1 : 2;
  -- I and S/B immediates (imm_sel 2 is S, 1 is B) put different bits in [24:20]
  Bit#(20) imm_packed = {inst[31:25], imm_sel == 2 || imm_sel == 1 ? inst[11:7] : inst[24:20], inst[19:12]};
  -- SFENCE.VMA (and its BOOM micro-op) carries rs1 != 0, rs2 != 0 in the size
  Bit#(2) mem_size = mem_cmd == 5'h14 || mem_cmd == 5'h5 ? {inst[24:20] != 0, rs1 != 0} : inst[13:12];

  method MicroOp io_deq_uop = MicroOp {
    uopc: uopc, inst: inst, debug_inst: io_enq_uop.debug_inst, is_rvc: io_enq_uop.is_rvc,
    debug_pc: io_enq_uop.debug_pc, iq_type: iq_type, fu_code: fu_code,
    is_br: is_br, is_jalr: uopc == 7'h26, is_jal: uopc == 7'h25, is_sfb: io_enq_uop.is_sfb,
    ftq_idx: io_enq_uop.ftq_idx, edge_inst: io_enq_uop.edge_inst, pc_lob: io_enq_uop.pc_lob,
    taken: io_enq_uop.taken, imm_packed: imm_packed, exception: exception, exc_cause: cause,
    bypassable: bypassable, mem_cmd: mem_cmd, mem_size: mem_size, mem_signed: !inst[14],
    is_fence: is_fence, is_fencei: is_fencei, is_amo: is_amo, uses_ldq: uses_ldq, uses_stq: uses_stq,
    is_sys_pc2epc: is_sys_pc2epc, is_unique: is_unique,
    flush_on_commit: flush || (csr_en && !csr_ren && io_csr_decode_write_flush),
    ldst: zeroExtend(inst[11:7]), lrs1: zeroExtend(rs1), lrs2: zeroExtend(inst[24:20]),
    lrs3: zeroExtend(inst[31:27]),
    -- no destination: type 2 (none), or x0 as an integer destination
    ldst_val: dst_type != 2 && !(inst[11:7] == 0 && dst_type == 0),
    dst_rtype: dst_type, lrs1_rtype: rs1_type, lrs2_rtype: rs2_type,
    frs3_en: frs3_en, fp_val: fp_val, fp_single: fp_single,
    xcpt_pf_if: io_enq_uop.xcpt_pf_if, xcpt_ae_if: io_enq_uop.xcpt_ae_if,
    bp_debug_if: io_enq_uop.bp_debug_if, bp_xcpt_if: io_enq_uop.bp_xcpt_if,
    debug_fsrc: io_enq_uop.debug_fsrc } except {
    debug_tsrc, xcpt_ma_if, ldst_is_rs1, stale_pdst, ppred_busy, prs3_busy, prs2_busy,
    prs1_busy, ppred, prs3, prs2, prs1, pdst, rxq_idx, stq_idx, ldq_idx, rob_idx, csr_addr,
    br_tag, br_mask, iw_p2_poisoned, iw_p1_poisoned, iw_state, ctrl_is_std, ctrl_is_sta,
    ctrl_is_load, ctrl_csr_cmd, ctrl_fcn_dw, ctrl_op_fcn, ctrl_imm_sel, ctrl_op2_sel,
    ctrl_op1_sel, ctrl_br_type};
  method Bit#(32) io_csr_decode_inst = inst;
  schedule interfaces;
endmodule

end Examples.Boom.Control
