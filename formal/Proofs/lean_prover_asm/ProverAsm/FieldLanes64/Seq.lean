module

public import ProverAsm.FieldLanes64.Mul
public import Kraken.X64.OmniSemantics
public import Kraken.X64.Parser

/-!
# Two inlined `F64` products of the pinned assembly, on Kraken's semantics

Two straight-line sequences of `prover-x86v3clmul.s`, as Kraken programs, run by Kraken's
`Directives.interp` from any register state (any layout sizes, any position):

- `scalarMulProg`, `x86_64::mul` inlined in `lean_vm_core::cpu::prove_execution` (block
  `.LBB325_63`, the multiply step of a square-and-multiply loop): `rax ← rax · r11` in `K`, with
  `xmm0 = 0x1B` and `xmm1` the `SPILL` table (`.LCPI325_0`, loaded before the loop);
- `lanesMulProg`, `F64x4::mul` inlined in `lean_vm_core::leaf::LeafBlock::fill` (the four
  products before `.LBB382_44`): `ymm4 ← ymm4 · ymm0` lane by lane, with `ymm5` the `G_SPILL_256`
  table.

The tables are hypotheses on the registers they were loaded into: the bytes loaded equal
`Field.spillTable` and `gSpillTable .W256`. Each run ends in the continuation with every general
register, flag and memory byte unchanged except the destination (`scalarMul_spec`, `lanesMul_spec`).
-/

namespace ProverAsm.FieldLanes64.Seq

open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes

@[expose] public section

/-! ## Word lemmas -/

theorem take_zeroExtend {n m : Nat} (x : BitVec n) (h : n ≤ m) : (x.zeroExtend m).take n = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [BitVec.take, hk, show k < m by omega]

theorem take_eq_setWidth {n m : Nat} (x : BitVec n) : x.take m = x.setWidth m := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [BitVec.take, hk]

theorem lane_zeroExtend_zero (a : BitVec 64) : (a.zeroExtend 128).lane 64 0 = a := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [getLsbD_lane, hk, decide_true, Bool.true_and, Nat.mul_zero, Nat.zero_add,
    BitVec.getLsbD_setWidth, show k < 128 by omega]

/-- Byte `j < 8` of the low qword of a word is its byte `j`. -/
theorem lane_setWidth_64 {n : Nat} (x : BitVec n) (j : Nat) (hj : j < 8) :
    (x.setWidth 64).lane 8 j = x.lane 8 j := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [getLsbD_lane, hk, decide_true, Bool.true_and, BitVec.getLsbD_setWidth,
    show 8 * j + k < 64 by omega]

/-- Byte `j < 8` of `t >> 64` is byte `8 + j` of `t`. -/
theorem lane_shiftRight_64 (t : BitVec 128) (j : Nat) :
    (t >>> 64).lane 8 j = t.lane 8 (8 + j) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [getLsbD_lane, hk, decide_true, Bool.true_and, BitVec.getLsbD_ushiftRight]
  congr 1
  omega

/-- Dword `i` of `pshufd a, imm`. -/
theorem lane_shuffleDwords {w : AvxWidth} (a : BitVec w.bits) (imm : BitVec 8) (i : Nat)
    (hi : i < w.bits / 32) :
    (a.shuffleDwords imm).lane 32 i = a.lane 32 (4 * (i / 4) + (imm.toNat >>> (2 * (i % 4))) % 4) := by
  rw [BitVec.shuffleDwords, lane_ofLanes w .W32 _ _ i hi]

/-- Bytes `0` to `7` of `pshufd t, 238` (`[2, 3, 2, 3]`) are bytes `8` to `15` of `t`. -/
theorem lane_shuffleDwords_238 (t : BitVec 128) (j : Nat) (hj : j < 8) :
    (BitVec.shuffleDwords (w := .W128) t 238#8).lane 8 j = t.lane 8 (8 + j) := by
  have hd : (BitVec.shuffleDwords (w := .W128) t 238#8).lane 8 j =
      ((BitVec.shuffleDwords (w := .W128) t 238#8).lane (8 * 4) (j / 4)).lane 8 (j % 4) := by
    rw [lane_lane _ 8 4 _ _ (Nat.mod_lt _ (by omega)), Nat.div_add_mod]
  rw [hd, show 8 * 4 = 32 from rfl, lane_shuffleDwords t _ _ (by simp only [AvxWidth.bits]; omega)]
  have h2 : 4 * (j / 4 / 4) + ((238#8 : BitVec 8).toNat >>> (2 * (j / 4 % 4))) % 4 = 2 + j / 4 := by
    rcases (show j / 4 = 0 ∨ j / 4 = 1 by omega) with h | h <;> rw [h] <;> rfl
  rw [h2, show 32 = 8 * 4 from rfl, lane_lane _ 8 4 _ _ (Nat.mod_lt _ (by omega))]
  congr 1
  omega

/-- The low qword of `pshufb`'s lookup reads only the index's low qword: indexing by
`pshufd t, 238` or by `t >> 64` gives the same low qword. -/
theorem setWidth_shuffleBytes_238 (tab t : BitVec 128) :
    (BitVec.shuffleBytes (w := .W128) tab (BitVec.shuffleDwords (w := .W128) t 238#8)).setWidth 64 =
      (BitVec.shuffleBytes (w := .W128) tab (t >>> 64)).setWidth 64 := by
  apply eq_of_lane_eq 8 8
  intro j hj
  rw [lane_setWidth_64 _ j hj, lane_setWidth_64 _ j hj,
    lane_shuffleBytes (w := .W128) _ _ j (by simp only [AvxWidth.bits]; omega),
    lane_shuffleBytes (w := .W128) _ _ j (by simp only [AvxWidth.bits]; omega),
    lane_shuffleDwords_238 t j hj, lane_shiftRight_64 t j]

/-- The low qword of `xmm0 = 0x1B`. -/
theorem lane_0x1B : (0x1B#128).lane 64 0 = 0x1B#64 := by decide

/-! ## `x86_64::mul` in `prove_execution` -/

/-- `lean_vm_core::cpu::prove_execution`, block `.LBB325_63` (lines 100688 to 100696 of the pinned
`prover-x86v3clmul.s`): `x86_64::mul` of `rax` and `r11`, the product to `rax`. -/
def scalarMulProg : Program := ⸨prog|
  vmovq %rax, %xmm2
  vmovq %r11, %xmm3
  vpclmulqdq $0, %xmm3, %xmm2, %xmm2
  vpclmulqdq $1, %xmm0, %xmm2, %xmm3
  vpshufd $238, %xmm3, %xmm4
  vpshufb %xmm4, %xmm1, %xmm4
  vpxor %xmm3, %xmm2, %xmm2
  vpxor %xmm4, %xmm2, %xmm2
  vmovq %xmm2, %rax⸩

/-- The value `scalarMulProg` leaves in `rax`, as Kraken computes it, is `K`'s product. -/
theorem scalarMul_value (a b : BitVec 64) :
    ((BitVec.clmulQwords (w := .W128) (a.zeroExtend 128) (b.zeroExtend 128) 0#8 ^^^
        BitVec.clmulQwords (w := .W128)
          (BitVec.clmulQwords (w := .W128) (a.zeroExtend 128) (b.zeroExtend 128) 0#8) 0x1B#128 1#8) ^^^
      BitVec.shuffleBytes (w := .W128) Field.spillTable
        (BitVec.shuffleDwords (w := .W128)
          (BitVec.clmulQwords (w := .W128)
            (BitVec.clmulQwords (w := .W128) (a.zeroExtend 128) (b.zeroExtend 128) 0#8) 0x1B#128 1#8)
          238#8)).take 64 =
      (K.ofLane (UInt64.ofBitVec a) * K.ofLane (UInt64.ofBitVec b)).lane.toBitVec := by
  have hp : BitVec.clmulQwords (w := .W128) (a.zeroExtend 128) (b.zeroExtend 128) 0#8 =
      BitVec.clmul a b := by
    rw [clmulQwords_w128_00, lane_zeroExtend_zero, lane_zeroExtend_zero]
  have ht : BitVec.clmulQwords (w := .W128) (BitVec.clmul a b) 0x1B#128 1#8 =
      BitVec.clmul ((BitVec.clmul a b >>> 64).setWidth 64) 0x1B#64 := by
    rw [clmulQwords_w128_01, lane_0x1B, Field.lane_one]
  have hlow : ∀ x y : BitVec 128, (x ^^^ y).setWidth 64 = x.setWidth 64 ^^^ y.setWidth 64 :=
    fun x y ↦ by
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp [hk]
  rw [hp, ht, take_eq_setWidth, hlow, setWidth_shuffleBytes_238, ← hlow]
  exact Field.reduceClmul_clmul (K.ofLane (UInt64.ofBitVec a)) (K.ofLane (UInt64.ofBitVec b))

/-- A loaded value, read back as the bits it holds: a site's memory hypotheses state a load as `x.toNat` (the bytes
`Mem.loadInt` reads, unsigned), and the semantics reads it with `BitVec.ofInt`. -/
theorem ofInt_toNat {w : Nat} (x : BitVec w) : BitVec.ofInt w (x.toNat : Int) = x := by
  rw [BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- A 128-bit value widened to a register and read back. -/
theorem take_zeroExtend_128 (x : BitVec 128) : (BitVec.zeroExtend 512 x).take 128 = x :=
  take_zeroExtend x (by decide)

theorem take_zeroExtend_256 (x : BitVec 256) : (BitVec.zeroExtend 512 x).take 256 = x :=
  take_zeroExtend x (by decide)

theorem imm_0 : (Int64.toBitVec 0).take 8 = 0#8 := rfl
theorem imm_1 : (Int64.toBitVec 1).take 8 = 1#8 := rfl
theorem imm_17 : (Int64.toBitVec 17).take 8 = 17#8 := rfl
theorem imm_238 : (Int64.toBitVec 238).take 8 = 238#8 := rfl
theorem imm_3 : ((Int64.toBitVec 3).take 8).toNat = 3 := rfl
theorem imm_60 : ((Int64.toBitVec 60).take 8).toNat = 60 := rfl

/-- **`x86_64::mul` in `prove_execution`, on Kraken's semantics.** With `xmm0 = 0x1B` and the
`SPILL` table in `xmm1`, the nine instructions (of any sizes `n0`, ..., `n8`, from any position
`pc`) end in the continuation with `rax` the `K` product of `rax` and `r11`, the other general
registers, the flags, the memory and the vector registers other than the temporaries `xmm2`,
`xmm3`, `xmm4` unchanged. -/
theorem scalarMul_spec [Kraken.Labels] (n0 n1 n2 n3 n4 n5 n6 n7 n8 : Nat) (s : MachineData)
    (pc : Int64) (ret : Int64 → MachineData → Effects) (post : MachineState → Prop)
    (h0 : s.zmms.get (⸨reg| %xmm0 ⸩) = 0x1B#128)
    (h1 : s.zmms.get (⸨reg| %xmm1 ⸩) = Field.spillTable)
    (hpost : ∀ z : RegZmms,
      (∀ r : RegMm, r ≠ .mm2 → r ≠ .mm3 → r ≠ .mm4 → z.get512 r = s.zmms.get512 r) →
      (ret (pc + .ofNat n0 + .ofNat n1 + .ofNat n2 + .ofNat n3 + .ofNat n4 + .ofNat n5 + .ofNat n6 +
          .ofNat n7 + .ofNat n8)
        { s with
          regs := s.regs.set (⸨reg| %rax ⸩)
            (K.ofLane (UInt64.ofBitVec (s.regs.get (⸨reg| %rax ⸩))) *
              K.ofLane (UInt64.ofBitVec (s.regs.get (⸨reg| %r11 ⸩)))).lane.toBitVec
          zmms := z }).All post) :
    (Directives.interp
      (List.zipWith Kraken.Sized.mk scalarMulProg [n0, n1, n2, n3, n4, n5, n6, n7, n8]) s pc
      ret).All post := by
  simp only [RegZmms.get, RegZmms.get512, AvxReg.base] at h0 h1
  simp only [scalarMulProg, List.zipWith_cons_cons, List.zipWith_nil_left, Directives.interp,
    Directive.interp, Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvx, MachineData.setAvxReg, MachineData.set, MachineData.setReg, RegOrMem.interp]
  simp only [RegZmms.get, RegZmms.set, RegZmms.get512, RegZmms.set512, AvxReg.base, h0, h1,
    ConstExpr.interp!, AvxWidth.bits]
  simp only [take_zeroExtend_128, imm_0, imm_1, imm_238, Width.bits]
  convert hpost _ ?_ using 4
  all_goals first
    | exact scalarMul_value _ _
    | intro r h2 h3 h4
      cases r <;> simp only [RegZmms.get512] <;> first | contradiction | exact rfl

/-! ## `F64x4::mul` in `LeafBlock::fill` -/

/-- `lean_vm_core::leaf::LeafBlock::fill`, the four products before `.LBB382_44` (lines 139095 to
139106 of the pinned `prover-x86v3clmul.s`): `F64x4::mul` of `ymm4` and `ymm0`, the products to
`ymm4`. -/
def lanesMulProg : Program := ⸨prog|
  vpclmulqdq $0, %ymm0, %ymm4, %ymm1
  vpclmulqdq $17, %ymm0, %ymm4, %ymm4
  vpunpcklqdq %ymm4, %ymm1, %ymm6
  vpunpckhqdq %ymm4, %ymm1, %ymm1
  vpsrlq $60, %ymm1, %ymm4
  vpshufb %ymm4, %ymm5, %ymm4
  vpxor %ymm4, %ymm6, %ymm4
  vpaddq %ymm1, %ymm1, %ymm6
  vpxor %ymm1, %ymm6, %ymm1
  vpsllq $3, %ymm1, %ymm6
  vpxor %ymm6, %ymm4, %ymm4
  vpxor %ymm1, %ymm4, %ymm4⸩

/-- `x + x = x << 1`, the form `vpaddq` takes for the doubling. -/
theorem add_self_eq_shiftLeft_one (x : BitVec 64) : x + x = x <<< 1 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
  congr 1
  omega

/-- The value `lanesMulProg` leaves in `ymm4`, as Kraken computes it, is `F64x4::mul`. -/
theorem lanesMul_value (a b : BitVec 256) :
    ((BitVec.unpack (w := .W256) .W64 false (a.clmulQwords b 0#8) (a.clmulQwords b 17#8) ^^^
          BitVec.shuffleBytes (gSpillTable .W256) (BitVec.mapLanes .W64 (fun x ↦ x >>> 60)
            (BitVec.unpack (w := .W256) .W64 true (a.clmulQwords b 0#8) (a.clmulQwords b 17#8)))) ^^^
        BitVec.mapLanes .W64 (fun x ↦ x <<< 3)
          (BitVec.packedBinOp .W64 (fun x1 x2 ↦ x1 + x2)
              (BitVec.unpack (w := .W256) .W64 true (a.clmulQwords b 0#8) (a.clmulQwords b 17#8))
              (BitVec.unpack (w := .W256) .W64 true (a.clmulQwords b 0#8) (a.clmulQwords b 17#8)) ^^^
            BitVec.unpack (w := .W256) .W64 true (a.clmulQwords b 0#8) (a.clmulQwords b 17#8))) ^^^
      (BitVec.packedBinOp .W64 (fun x1 x2 ↦ x1 + x2)
          (BitVec.unpack (w := .W256) .W64 true (a.clmulQwords b 0#8) (a.clmulQwords b 17#8))
          (BitVec.unpack (w := .W256) .W64 true (a.clmulQwords b 0#8) (a.clmulQwords b 17#8)) ^^^
        BitVec.unpack (w := .W256) .W64 true (a.clmulQwords b 0#8) (a.clmulQwords b 17#8)) =
      mul (w := .W256) a b := by
  apply eq_of_lane_eq 64 4
  intro i hi
  have hi' : i < AvxWidth.W256.bits / 64 := hi
  rw [mul, reduceHalves, lane_reduceLanes _ _ i hi']
  simp only [lane_xor, lane_mapLanes .W64 _ _ _ i hi', lane_packedBinOp .W64 _ _ _ _ i hi',
    lane_gSpill _ i hi', LaneWidth.bits, reduceLane, add_self_eq_shiftLeft_one,
    BitVec.shiftLeft_xor_distrib]
  ac_rfl

/-- **`F64x4::mul` in `LeafBlock::fill`, on Kraken's semantics.** With the `G_SPILL_256` table in
`ymm5`, the twelve instructions (of any sizes, from any position `pc`) end in the continuation with
lane `i` of `ymm4` the `K` product of lanes `i` of `ymm4` and `ymm0`, the general registers, the
flags, the memory and the vector registers other than `ymm4` and the temporaries `ymm1`, `ymm6`
unchanged. -/
theorem lanesMul_spec [Kraken.Labels] (n0 n1 n2 n3 n4 n5 n6 n7 n8 n9 n10 n11 : Nat)
    (s : MachineData) (pc : Int64) (ret : Int64 → MachineData → Effects)
    (post : MachineState → Prop)
    (h5 : s.zmms.get (⸨reg| %ymm5 ⸩) = gSpillTable .W256)
    (hpost : ∀ z : RegZmms,
      (∀ r : RegMm, r ≠ .mm1 → r ≠ .mm4 → r ≠ .mm6 → z.get512 r = s.zmms.get512 r) →
      (∀ i < 4, (z.get (⸨reg| %ymm4 ⸩)).lane 64 i =
        (K.ofLane (UInt64.ofBitVec ((s.zmms.get (⸨reg| %ymm4 ⸩)).lane 64 i)) *
          K.ofLane (UInt64.ofBitVec ((s.zmms.get (⸨reg| %ymm0 ⸩)).lane 64 i))).lane.toBitVec) →
      (ret (pc + .ofNat n0 + .ofNat n1 + .ofNat n2 + .ofNat n3 + .ofNat n4 + .ofNat n5 + .ofNat n6 +
          .ofNat n7 + .ofNat n8 + .ofNat n9 + .ofNat n10 + .ofNat n11)
        { s with zmms := z }).All post) :
    (Directives.interp
      (List.zipWith Kraken.Sized.mk lanesMulProg [n0, n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11])
      s pc ret).All post := by
  simp only [RegZmms.get, RegZmms.get512, AvxReg.base, AvxWidth.bits] at h5
  simp only [lanesMulProg, List.zipWith_cons_cons, List.zipWith_nil_left, Directives.interp,
    Directive.interp, Instr.interp, Kraken.Effects.All, AvxOperation.interp, AvxRegOrMem.interp,
    MachineData.setAvx, MachineData.setAvxReg, AvxShiftCount.interp]
  simp only [RegZmms.get, RegZmms.set, RegZmms.get512, RegZmms.set512, AvxReg.base, h5,
    ConstExpr.interp!, AvxWidth.bits, take_zeroExtend_256, imm_0, imm_17, imm_3, imm_60, Width.bits,
    Width.toLaneWidth, show 60 < 64 from by decide, show 3 < 64 from by decide, ite_true]
  refine hpost _ (fun r h1 h4 h6 ↦ ?_) fun i hi ↦ ?_
  · cases r <;> simp only [RegZmms.get512] <;> first | contradiction | exact rfl
  simp only [RegZmms.get, RegZmms.get512, AvxReg.base, AvxWidth.bits, take_zeroExtend_256]
  exact (congrArg (BitVec.lane 64 i) (lanesMul_value _ _)).trans (lane_mul_w256 _ _ i hi)

end

end ProverAsm.FieldLanes64.Seq
