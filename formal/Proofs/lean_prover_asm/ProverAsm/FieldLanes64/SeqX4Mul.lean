module

public import ProverAsm.FieldLanes64.SeqEBase

/-!
# An inlined four-lane `F192` product of the pinned assembly, on Kraken's semantics

`mulProg`, `Mul for F192x4` (`x4.rs`: `F192x4::mul_unreduced`, then `Mixed4::reduce`, three
`reduce_halves256`) inlined in `lean_vm_core::gkr::vertical::folds`, run by Kraken's
`Directives.interp` from any state: the six coefficient registers of the factors loaded from the
stack, Karatsuba's six products for the even lanes (`vpclmulqdq $0x00`) and the odd ones (`$0x11`),
each folded, `G_SPILL_256` loaded from `.LCPI400_1`, and the three reduced coefficient registers
stored back to the stack (`mul_spec`). Lane by lane they are `E`'s products
(`FieldLanes.F192x4.get_mul`).
-/

namespace ProverAsm.FieldLanes64.SeqX4Mul

open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldLanes
  ProverAsm.FieldLanes64.Seq ProverAsm.FieldLanes64.SeqE ProverAsm.FieldLanes64.SeqX4
  ProverAsm.FieldLanes64.SeqEBase Kraken.Stack

@[expose] public section

/-- `lean_vm_core::gkr::vertical::folds`, lines 159313 to 159382 of the pinned
`prover-x86v3clmul.s`: `F192x4::mul` of `a` (coefficients at `2144`, `2176`, `2208(%rsp)`) and `b`
(at `2336`, `2368`, `2400(%rsp)`), the product's registers stored at `64`, `32`, `128(%rsp)`. -/
def mulProg : Program := ⸨prog|
  vmovdqa 2144(%rsp), %ymm1
  vmovdqa 2176(%rsp), %ymm2
  vmovdqa 2208(%rsp), %ymm3
  vmovdqa 2336(%rsp), %ymm4
  vmovdqa 2368(%rsp), %ymm5
  vmovdqa 2400(%rsp), %ymm6
  vpclmulqdq $0, %ymm4, %ymm1, %ymm0
  vpxor %ymm2, %ymm3, %ymm7
  vpxor %ymm5, %ymm6, %ymm8
  vpclmulqdq $0, %ymm8, %ymm7, %ymm9
  vpxor %ymm0, %ymm9, %ymm9
  vpclmulqdq $0, %ymm5, %ymm2, %ymm10
  vpclmulqdq $0, %ymm6, %ymm3, %ymm11
  vpxor %ymm10, %ymm11, %ymm11
  vpxor %ymm9, %ymm11, %ymm11
  vpxor %ymm1, %ymm2, %ymm12
  vpxor %ymm4, %ymm5, %ymm13
  vpclmulqdq $0, %ymm13, %ymm12, %ymm14
  vpxor %ymm14, %ymm9, %ymm9
  vpxor %ymm0, %ymm10, %ymm0
  vpxor %ymm1, %ymm3, %ymm10
  vpxor %ymm4, %ymm6, %ymm14
  vpclmulqdq $0, %ymm14, %ymm10, %ymm15
  vpxor %ymm0, %ymm15, %ymm0
  vpclmulqdq $17, %ymm13, %ymm12, %ymm12
  vpclmulqdq $17, %ymm14, %ymm10, %ymm10
  vpclmulqdq $17, %ymm8, %ymm7, %ymm7
  vpclmulqdq $17, %ymm4, %ymm1, %ymm8
  vpxor %ymm7, %ymm8, %ymm7
  vpclmulqdq $17, %ymm5, %ymm2, %ymm13
  vpclmulqdq $17, %ymm6, %ymm3, %ymm14
  vpxor %ymm13, %ymm14, %ymm14
  vpxor %ymm7, %ymm14, %ymm14
  vpxor %ymm7, %ymm12, %ymm7
  vpxor %ymm13, %ymm8, %ymm8
  vpxor %ymm10, %ymm8, %ymm8
  vpunpcklqdq %ymm14, %ymm11, %ymm10
  vpunpckhqdq %ymm14, %ymm11, %ymm11
  vpsrlq $60, %ymm11, %ymm12
  vmovdqa .LCPI400_1(%rip), %ymm13
  vpshufb %ymm12, %ymm13, %ymm12
  vpxor %ymm12, %ymm10, %ymm10
  vpaddq %ymm11, %ymm11, %ymm12
  vpxor %ymm11, %ymm12, %ymm11
  vpsllq $3, %ymm11, %ymm12
  vpxor %ymm12, %ymm10, %ymm10
  vpxor %ymm11, %ymm10, %ymm10
  vmovdqa %ymm10, 64(%rsp)
  vpunpcklqdq %ymm7, %ymm9, %ymm10
  vpunpckhqdq %ymm7, %ymm9, %ymm7
  vpsrlq $60, %ymm7, %ymm9
  vpshufb %ymm9, %ymm13, %ymm9
  vpxor %ymm9, %ymm10, %ymm9
  vpaddq %ymm7, %ymm7, %ymm10
  vpxor %ymm7, %ymm10, %ymm7
  vpsllq $3, %ymm7, %ymm10
  vpxor %ymm10, %ymm9, %ymm9
  vpxor %ymm7, %ymm9, %ymm7
  vmovdqa %ymm7, 32(%rsp)
  vpunpcklqdq %ymm8, %ymm0, %ymm7
  vpunpckhqdq %ymm8, %ymm0, %ymm0
  vpsrlq $60, %ymm0, %ymm8
  vpshufb %ymm8, %ymm13, %ymm8
  vpxor %ymm7, %ymm8, %ymm7
  vpaddq %ymm0, %ymm0, %ymm8
  vpxor %ymm0, %ymm8, %ymm0
  vpsllq $3, %ymm0, %ymm8
  vpxor %ymm7, %ymm8, %ymm7
  vpxor %ymm0, %ymm7, %ymm0
  vmovdqa %ymm0, 128(%rsp)⸩

theorem zeroExtend_64_self (x : BitVec 64) : BitVec.zeroExtend 64 x = x := BitVec.setWidth_eq x

/-- `vpaddq x, x`: each qword doubled, `x << 1`. -/
theorem packedBinOp_add_self (x : BitVec 256) (h : LaneWidth.W64.bits < AvxWidth.W256.bits) :
    BitVec.packedBinOp (simdW := .W256) .W64 (fun x1 x2 ↦ x1 + x2) x x h =
      BitVec.mapLanes (simdW := .W256) .W64 (· <<< 1) x h := by
  apply eq_of_lane_eq 64 4
  intro i hi
  rw [lane_packedBinOp (simdW := .W256) .W64 _ _ _ _ i hi,
    lane_mapLanes (simdW := .W256) .W64 _ _ _ i hi, add_self_eq_shiftLeft_one]

/-- The `xor` shape of `reduceLanes256` (`P = H << 1`, `f` the shift by 3), in the two orders the
tier schedules. -/
theorem reduce_shape (L G H P : BitVec 256) (h : LaneWidth.W64.bits < AvxWidth.W256.bits) :
    ((L ^^^ G) ^^^ BitVec.mapLanes (simdW := .W256) .W64 (· <<< 3) (P ^^^ H) h) ^^^ (P ^^^ H) =
      (L ^^^ (H ^^^ P)) ^^^
        (G ^^^ BitVec.mapLanes (simdW := .W256) .W64 (· <<< 3) (H ^^^ P) h) := by
  rw [BitVec.xor_comm P H]
  ac_rfl

theorem reduce_shape' (L G H P : BitVec 256) (h : LaneWidth.W64.bits < AvxWidth.W256.bits) :
    (BitVec.mapLanes (simdW := .W256) .W64 (· <<< 3) (P ^^^ H) h ^^^ (G ^^^ L)) ^^^ (P ^^^ H) =
      (L ^^^ (H ^^^ P)) ^^^
        (G ^^^ BitVec.mapLanes (simdW := .W256) .W64 (· <<< 3) (H ^^^ P) h) := by
  rw [BitVec.xor_comm P H]
  ac_rfl

/-- `reduce_halves256` as the tier schedules it: `lo ^ g(spill)`, then `z << 3`, then `z`, with
`z = (hi + hi) ^ hi`. -/
theorem reduceHalves256_asm (e o : BitVec 256) (h1 h2 h3 h4) :
    ((BitVec.unpack (w := .W256) .W64 false e o h1 ^^^
          BitVec.shuffleBytes (w := .W256) (gSpillTable .W256)
            (BitVec.mapLanes (simdW := .W256) .W64 (fun x ↦ x >>> 60)
              (BitVec.unpack (w := .W256) .W64 true e o h1) h2)) ^^^
        BitVec.mapLanes (simdW := .W256) .W64 (fun x ↦ x <<< 3)
          (BitVec.packedBinOp (simdW := .W256) .W64 (fun x1 x2 ↦ x1 + x2)
              (BitVec.unpack (w := .W256) .W64 true e o h1)
              (BitVec.unpack (w := .W256) .W64 true e o h1) h3 ^^^
            BitVec.unpack (w := .W256) .W64 true e o h1) h4) ^^^
      (BitVec.packedBinOp (simdW := .W256) .W64 (fun x1 x2 ↦ x1 + x2)
          (BitVec.unpack (w := .W256) .W64 true e o h1)
          (BitVec.unpack (w := .W256) .W64 true e o h1) h3 ^^^
        BitVec.unpack (w := .W256) .W64 true e o h1) =
      reduceHalves (w := .W256) e o := by
  rw [packedBinOp_add_self, reduceHalves, reduceLanes]
  exact reduce_shape _ _ _ _ h4

/-- `reduceHalves256_asm` with the other `xor` order of the third coefficient. -/
theorem reduceHalves256_asm' (e o : BitVec 256) (h1 h2 h3 h4) :
    (BitVec.mapLanes (simdW := .W256) .W64 (fun x ↦ x <<< 3)
          (BitVec.packedBinOp (simdW := .W256) .W64 (fun x1 x2 ↦ x1 + x2)
              (BitVec.unpack (w := .W256) .W64 true e o h1)
              (BitVec.unpack (w := .W256) .W64 true e o h1) h3 ^^^
            BitVec.unpack (w := .W256) .W64 true e o h1) h4 ^^^
        (BitVec.shuffleBytes (w := .W256) (gSpillTable .W256)
            (BitVec.mapLanes (simdW := .W256) .W64 (fun x ↦ x >>> 60)
              (BitVec.unpack (w := .W256) .W64 true e o h1) h2) ^^^
          BitVec.unpack (w := .W256) .W64 false e o h1)) ^^^
      (BitVec.packedBinOp (simdW := .W256) .W64 (fun x1 x2 ↦ x1 + x2)
          (BitVec.unpack (w := .W256) .W64 true e o h1)
          (BitVec.unpack (w := .W256) .W64 true e o h1) h3 ^^^
        BitVec.unpack (w := .W256) .W64 true e o h1) =
      reduceHalves (w := .W256) e o := by
  rw [packedBinOp_add_self, reduceHalves, reduceLanes]
  exact reduce_shape' _ _ _ _ h4

/-- **The product's three registers**: `F192x4.mul ⟨a⟩ ⟨b⟩`, lane `i` of which is `E`'s product of
lanes `i` (`F192x4.get_mul`). -/
theorem mul_spec [Kraken.Labels] (n : Fin 70 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (a b : Fin 3 → BitVec 256)
    (R : Mem 64 → Prop)
    (hal : s.regs.rsp.toBitVec.toNat % 32 = 0)
    (ha0 : Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 2144) 32 = some ((a 0).toNat : Int))
    (ha1 : Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 2176) 32 = some ((a 1).toNat : Int))
    (ha2 : Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 2208) 32 = some ((a 2).toNat : Int))
    (hb0 : Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 2336) 32 = some ((b 0).toNat : Int))
    (hb1 : Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 2368) 32 = some ((b 1).toNat : Int))
    (hb2 : Mem.loadInt s.dmem (s.regs.rsp.toBitVec + 2400) 32 = some ((b 2).toNat : Int))
    (ht : Mem.loadInt s.dmem (Kraken.label! ".LCPI400_1").toBitVec 32 = some ((gSpillTable .W256).toNat : Int))
    (htal : isAligned 32 (Kraken.label! ".LCPI400_1").toBitVec = true)
    (hmem : s.dmem =⋆ Owned 32 (s.regs.rsp.toBitVec + 64) ⋆
      (Owned 32 (s.regs.rsp.toBitVec + 32) ⋆ (Owned 32 (s.regs.rsp.toBitVec + 128) ⋆ R)))
    (hpost : ∀ (z : RegZmms) (v : Fin 3 → BitVec 256), v = (F192x4.mul ⟨a⟩ ⟨b⟩).regs →
      (∀ r : RegMm, r ≠ .mm0 → r ≠ .mm1 → r ≠ .mm2 → r ≠ .mm3 → r ≠ .mm4 → r ≠ .mm5 →
        r ≠ .mm6 → r ≠ .mm7 → r ≠ .mm8 → r ≠ .mm9 → r ≠ .mm10 → r ≠ .mm11 → r ≠ .mm12 →
        r ≠ .mm13 → r ≠ .mm14 → r ≠ .mm15 → z.get512 r = s.zmms.get512 r) →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)
        { s with
          zmms := z
          dmem := Mem.storeInt (Mem.storeInt (Mem.storeInt s.dmem (s.regs.rsp.toBitVec + 64) 32
            (v 0).toInt) (s.regs.rsp.toBitVec + 32) 32 (v 1).toInt) (s.regs.rsp.toBitVec + 128) 32
            (v 2).toInt }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk mulProg (List.ofFn n)) s pc ret).All post := by
  have hal2144 : isAligned 32 (s.regs.rsp.toBitVec + 2144) = true := isAligned_add _ 2144 hal rfl
  have hal2176 : isAligned 32 (s.regs.rsp.toBitVec + 2176) = true := isAligned_add _ 2176 hal rfl
  have hal2208 : isAligned 32 (s.regs.rsp.toBitVec + 2208) = true := isAligned_add _ 2208 hal rfl
  have hal2336 : isAligned 32 (s.regs.rsp.toBitVec + 2336) = true := isAligned_add _ 2336 hal rfl
  have hal2368 : isAligned 32 (s.regs.rsp.toBitVec + 2368) = true := isAligned_add _ 2368 hal rfl
  have hal2400 : isAligned 32 (s.regs.rsp.toBitVec + 2400) = true := isAligned_add _ 2400 hal rfl
  have hal32 : isAligned 32 (s.regs.rsp.toBitVec + 32) = true := isAligned_add _ 32 hal rfl
  have hal64 : isAligned 32 (s.regs.rsp.toBitVec + 64) = true := isAligned_add _ 64 hal rfl
  have hal128 : isAligned 32 (s.regs.rsp.toBitVec + 128) = true := isAligned_add _ 128 hal rfl
  -- The result slots stay owned through the stores, each brought to the front in turn.
  have hm1 : ∀ v, Mem.storeInt s.dmem (s.regs.rsp.toBitVec + 64) 32 v =⋆
      Owned 32 (s.regs.rsp.toBitVec + 32) ⋆
        (Owned 32 (s.regs.rsp.toBitVec + 64) ⋆ (Owned 32 (s.regs.rsp.toBitVec + 128) ⋆ R)) :=
    fun v ↦ by
      rw [Std.ExtHashMap.sep_comm_l]
      exact owned_storeInt hmem v
  have hm2 : ∀ v v', Mem.storeInt (Mem.storeInt s.dmem (s.regs.rsp.toBitVec + 64) 32 v)
      (s.regs.rsp.toBitVec + 32) 32 v' =⋆
      Owned 32 (s.regs.rsp.toBitVec + 128) ⋆
        (Owned 32 (s.regs.rsp.toBitVec + 32) ⋆ (Owned 32 (s.regs.rsp.toBitVec + 64) ⋆ R)) :=
    fun v v' ↦ by
      rw [Std.ExtHashMap.sep_comm_l,
        Std.ExtHashMap.sep_comm_l (Owned 32 (s.regs.rsp.toBitVec + 128))]
      exact owned_storeInt (hm1 v) v'
  simp only [mulProg, List.ofFn_succ, List.ofFn_zero, List.zipWith_cons_cons, List.zipWith_nil_left]
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil] at hpost
  iterate 48
    rw [Directives.interp]
    simp only [Directive.interp, Instr.interp, Kraken.Effects.All, AvxOperation.interp,
      AvxRegOrMem.interp, MachineData.setAvx, MachineData.setAvxReg, MachineData.loadAvx,
      Kraken.Effects.All_require_read_access, AvxShiftCount.interp, RegZmms.get, RegZmms.set,
      RegZmms.get512, RegZmms.set512, AvxReg.base, ConstExpr.interp!, AvxWidth.bits,
      AvxWidth.bytes, Width.bits, AddrExpr.interp, Reg64s.get64, BitVec.toAddressSize,
      BitVec.signed, take_64_self, addr_disp', addr_rip, Int64.toBitVec_ofNat,
      hal2144, hal2176,
      hal2208, hal2336, hal2368, hal2400, ha0, ha1, ha2, hb0, hb1, hb2, ht, htal, Bool.not_true,
      Bool.and_false, Bool.false_eq_true, ite_false, ofInt_toNat, take_zeroExtend_256,
      zeroExtend_64_self,
      imm_0_take, imm_17_take, take_3_8, take_60_8, show 60 < 64 from by decide,
      show 3 < 64 from by decide, ite_true, Width.toLaneWidth]
  refine All_storeAvx' hal64 (isSome_loadInt_of_owned hmem) ?_
  iterate 11
    rw [Directives.interp]
    simp only [Directive.interp, Instr.interp, Kraken.Effects.All, AvxOperation.interp,
      AvxRegOrMem.interp, MachineData.setAvx, MachineData.setAvxReg, AvxShiftCount.interp,
      RegZmms.get, RegZmms.set, RegZmms.get512, RegZmms.set512, AvxReg.base, ConstExpr.interp!,
      AvxWidth.bits, Width.bits, AddrExpr.interp, Reg64s.get64, BitVec.toAddressSize,
      BitVec.signed, take_64_self, addr_disp', Int64.toBitVec_ofNat,
      take_zeroExtend_256, take_3_8, take_60_8, show 60 < 64 from by decide,
      show 3 < 64 from by decide, ite_true, Width.toLaneWidth]
  refine All_storeAvx' hal32 (isSome_loadInt_of_owned (hm1 _)) ?_
  iterate 11
    rw [Directives.interp]
    simp only [Directive.interp, Instr.interp, Kraken.Effects.All, AvxOperation.interp,
      AvxRegOrMem.interp, MachineData.setAvx, MachineData.setAvxReg, AvxShiftCount.interp,
      RegZmms.get, RegZmms.set, RegZmms.get512, RegZmms.set512, AvxReg.base, ConstExpr.interp!,
      AvxWidth.bits, Width.bits, AddrExpr.interp, Reg64s.get64, BitVec.toAddressSize,
      BitVec.signed, take_64_self, addr_disp', Int64.toBitVec_ofNat,
      take_zeroExtend_256, take_3_8, take_60_8, show 60 < 64 from by decide,
      show 3 < 64 from by decide, ite_true, Width.toLaneWidth]
  refine All_storeAvx' hal128 (isSome_loadInt_of_owned (hm2 _ _)) ?_
  rw [Directives.interp]
  refine hpost _ ![_, _, _] ?_ ?_
  · funext k
    fin_cases k <;>
      simp only [F192x4.mul, Mixed4.reduce, F192x4.mulUnreduced, karatsuba, fold, clmul,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, BitVec.xor_comm (a 1) (a 0), BitVec.xor_comm (a 2) (a 0),
        BitVec.xor_comm (a 2) (a 1), BitVec.xor_comm (b 1) (b 0), BitVec.xor_comm (b 2) (b 0),
        BitVec.xor_comm (b 2) (b 1)]
    all_goals
      first
        | refine (reduceHalves256_asm _ _ _ _ _ _).trans ?_
        | refine (reduceHalves256_asm' _ _ _ _ _ _).trans ?_
      refine congrArg₂ (reduceHalves (w := .W256)) ?_ ?_
    all_goals ac_rfl
  · intro r h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    cases r <;> first | exact absurd rfl ‹_› | (simp only [RegZmms.get512]; exact rfl)

end

end ProverAsm.FieldLanes64.SeqX4Mul
