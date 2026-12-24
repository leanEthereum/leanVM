module

public import ProverAsm.FieldLanes64.Seq
public import ProverAsm.FieldE.Equiv

open Kraken.X64 (Operation)

/-!
# An inlined `F192` product of the pinned assembly, on Kraken's semantics

`mulProg`, the product `F192 * F192` (`x86_64::mul_unreduced`, then `x86_64::reduce`) inlined in
`keccak_gkr::prover::prove_layer`, block `.LBB228_207`, run by Kraken's `Directives.interp` from
any register state. The first factor is `[c0, c1]` in `xmm1` and `c2` in `rdx`; the second is held
in the three operand registers of `x86_64::karatsuba`, `xmm8 = [b0, b1]`,
`xmm9 = [b2, b0 ^ b1]`, `xmm10 = [b0 ^ b2, b1 ^ b2]`, loaded before the loop; `xmm7` holds
`G_SPILL_256`'s first 16 bytes (`.LCPI228_3`). The product's limbs end in `xmm1` (`c0`, `c1`) and
`rdx` (`c2`): their `E` word is the product of the factors' (`mul_spec`).
-/

namespace ProverAsm.FieldLanes64.SeqE

open Kraken.X64 Kraken.X64.Parser LeanVM.Parameters ProverAsm.Lanes ProverAsm.FieldE
  ProverAsm.FieldLanes64.Seq

@[expose] public section

/-- `keccak_gkr::prover::prove_layer`, block `.LBB228_207`, lines 59909 to 59948 of the pinned
`prover-x86v3clmul.s`: `[xmm1, rdx] ← [xmm1, rdx] · b` in `F192`, `b` in `xmm8`, `xmm9`,
`xmm10`. -/
def mulProg : Program := ⸨prog|
  vpbroadcastq %xmm1, %xmm2
  vpxor %xmm1, %xmm2, %xmm2
  vpinsrq $0, %rdx, %xmm2, %xmm3
  vmovq %rdx, %xmm4
  vpbroadcastq %xmm4, %xmm4
  vpxor %xmm4, %xmm1, %xmm4
  vpclmulqdq $0, %xmm8, %xmm1, %xmm5
  vpclmulqdq $17, %xmm8, %xmm1, %xmm1
  vpclmulqdq $0, %xmm10, %xmm4, %xmm6
  vpclmulqdq $17, %xmm10, %xmm4, %xmm4
  vpclmulqdq $0, %xmm9, %xmm3, %xmm3
  vpclmulqdq $17, %xmm9, %xmm2, %xmm2
  vpxor %xmm5, %xmm4, %xmm4
  vpxor %xmm1, %xmm3, %xmm3
  vpxor %xmm4, %xmm3, %xmm3
  vpxor %xmm4, %xmm2, %xmm2
  vpxor %xmm1, %xmm5, %xmm1
  vpxor %xmm6, %xmm1, %xmm4
  vpunpcklqdq %xmm2, %xmm3, %xmm1
  vpunpckhqdq %xmm2, %xmm3, %xmm2
  vpsrlq $60, %xmm2, %xmm3
  vpshufb %xmm3, %xmm7, %xmm3
  vpxor %xmm3, %xmm1, %xmm1
  vpaddq %xmm2, %xmm2, %xmm3
  vpxor %xmm2, %xmm3, %xmm2
  vpsllq $3, %xmm2, %xmm3
  vpxor %xmm3, %xmm1, %xmm1
  vpxor %xmm2, %xmm1, %xmm1
  vpsrlq $60, %xmm4, %xmm2
  vpshufd $238, %xmm2, %xmm2
  vpshufb %xmm2, %xmm7, %xmm2
  vpextrq $1, %xmm4, %rdx
  leaq (%rdx,%rdx), %rsi
  xorq %rdx, %rsi
  leaq (,%rsi,8), %rdi
  vmovq %xmm2, %r8
  vmovq %xmm4, %rdx
  xorq %r8, %rdx
  xorq %rdi, %rdx
  xorq %rsi, %rdx⸩

/-! ## Word lemmas -/

theorem take_drop_zero (x : BitVec 64) : (x.drop 0).take 64 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [BitVec.take, BitVec.drop, hk]

theorem drop_zero_64 (x : BitVec 64) : x.drop 0 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [BitVec.drop, hk]

theorem take_64_pair (lo hi : BitVec 64) : (pair lo hi).take 64 = lo := by
  have h := lane_pair_zero lo hi
  rw [BitVec.lane, Nat.mul_zero] at h
  exact h

theorem take_64_eq_lane (d : BitVec 128) : d.take 64 = d.lane 64 0 := by
  rw [← pair_lanes d, take_64_pair, lane_pair_zero]

theorem take_64_zeroExtend (x : BitVec 64) : (x.zeroExtend 128).take 64 = x :=
  take_zeroExtend x (by decide)

theorem shuffleDwords_238_pair (x y : BitVec 64) :
    BitVec.shuffleDwords (w := .W128) (pair x y) 238#8 = pair y y := by
  apply eq_of_lane_eq 32 4
  intro i hi
  rw [lane_shuffleDwords _ _ i (by simp only [AvxWidth.bits]; omega)]
  have h2 : 4 * (i / 4) + ((238#8 : BitVec 8).toNat >>> (2 * (i % 4))) % 4 = 2 + i % 2 := by
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with h | h | h | h <;> subst h <;> rfl
  rw [h2]
  have hp : ∀ (u v : BitVec 64) (k : Nat), k < 2 →
      (pair u v).lane 32 k = u.lane 32 k ∧ (pair u v).lane 32 (2 + k) = v.lane 32 k := by
    intro u v k hk
    refine ⟨?_, ?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro m hm <;>
      simp only [getLsbD_lane, hm, decide_true, Bool.true_and, getLsbD_pair] <;>
      split <;> first | omega | (congr 1; omega) | congr 1
  rcases (show i < 2 ∨ 2 ≤ i by omega) with h | h
  · rw [(hp x y _ (Nat.mod_lt _ (by omega))).2, (hp y y _ h).1, Nat.mod_eq_of_lt h]
  · obtain ⟨k, rfl⟩ : ∃ k, i = 2 + k := ⟨i - 2, by omega⟩
    rw [(hp x y _ (Nat.mod_lt _ (by omega))).2, (hp y y _ (by omega)).2,
      show (2 + k) % 2 = k by omega]

theorem packedBinOp_pair (op : BitVec 64 → BitVec 64 → BitVec 64) (a0 a1 b0 b1 : BitVec 64)
    (h : LaneWidth.W64.bits < AvxWidth.W128.bits) :
    BitVec.packedBinOp (simdW := .W128) .W64 op (pair a0 a1) (pair b0 b1) h =
      pair (op a0 b0) (op a1 b1) := by
  rw [BitVec.packedBinOp, Lanes.toBitVec, ofLanes_W64]
  simp only [Lanes.zipWith, Lanes.get_ofFn_W64, toLanes_W64_get, lane_pair_zero, lane_pair_one]

theorem toNat_ushiftRight_60 (h : BitVec 64) : (h >>> 60).toNat < 16 := by
  have := h.isLt
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  omega

theorem shuffleBytes_gSpill_60 (h0 h1 : BitVec 64) :
    BitVec.shuffleBytes (w := .W128) FieldE.gSpill (pair (h0 >>> 60) (h1 >>> 60)) =
      pair (gSpillOf (h0 >>> 60)) (gSpillOf (h1 >>> 60)) :=
  shuffleBytes_gSpill _ _ (toNat_ushiftRight_60 h0) (toNat_ushiftRight_60 h1)

/-- `lea (%r, %r), %d`: `r + r`, read as `r << 1`. -/
theorem lea_double (x : BitVec 64) :
    BitVec.ofInt 64 (x.toInt + x.toInt * 1 + (0 : Int64).toInt) = x <<< 1 := by
  rw [Int64.toInt_zero, Int.add_zero, Int.mul_one, BitVec.ofInt_add, BitVec.ofInt_toInt]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one]
  congr 1
  omega

/-- `lea (, %r, 8), %d`: `r · 8`, read as `r << 3`. -/
theorem lea_times8 (x : BitVec 64) :
    BitVec.ofInt 64 (x.toInt * 8 + (0 : Int64).toInt) = x <<< 3 := by
  rw [Int64.toInt_zero, Int.add_zero, BitVec.ofInt_mul, BitVec.ofInt_toInt]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofInt]
  rfl

theorem take_64_self (x : BitVec 64) : x.take 64 = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [BitVec.take, hk]

/-- The scalar half of `x86_64::reduce`'s lookup: `pshufd $238` of the top nibbles, then `pshufb`,
then the low qword, is `g(spill)` of the high qword's top nibble. -/
theorem spill_high (d : BitVec 128) :
    (BitVec.shuffleBytes (w := .W128) FieldE.gSpill
      (BitVec.shuffleDwords (w := .W128)
        (BitVec.mapLanes (simdW := .W128) .W64 (fun x ↦ x >>> 60) d) 238#8)).take 64 =
      gSpillOf (d.lane 64 1 >>> 60) := by
  rw [← pair_lanes d, mapLanes_pair, shuffleDwords_238_pair, shuffleBytes_gSpill_60, take_64_pair,
    lane_pair_one]

/-- One qword of the vector reduction is `gf2_64::reduce`'s body. -/
theorem reduce_body (l h : BitVec 64) :
    l ^^^ gSpillOf (h >>> 60) ^^^ (h + h ^^^ h) <<< 3 ^^^ (h + h ^^^ h) =
      Field.reduceHalves l h := by
  have hu : ∀ (x : BitVec 64) (i j : Nat), x >>> i >>> j = x >>> (i + j) := fun x i j ↦ by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, Nat.shiftRight_add]
  simp only [gSpillOf, Field.reduceHalves, hu, add_self_eq_shiftLeft_one,
    BitVec.shiftLeft_xor_distrib, ← BitVec.shiftLeft_add]
  ac_rfl

/-- `reduce_body`, the doubling `h + h` read as `h << 1`, as `vpaddq` and `lea` leave it. -/
theorem reduce_body' (l h : BitVec 64) :
    l ^^^ gSpillOf (h >>> 60) ^^^ (h <<< 1 ^^^ h) <<< 3 ^^^ (h <<< 1 ^^^ h) =
      Field.reduceHalves l h := by
  rw [← reduce_body, add_self_eq_shiftLeft_one]

theorem imm_1_toNat : ((Int64.toBitVec 1).take 8).toNat = 1 := rfl
theorem toNat_0_8 : (0#8).toNat = 0 := rfl
theorem getLsbD_0_0 : (0#8).getLsbD 0 = false := rfl
theorem getLsbD_0_4 : (0#8).getLsbD 4 = false := rfl
theorem getLsbD_17_0 : (17#8).getLsbD 0 = true := rfl
theorem getLsbD_17_4 : (17#8).getLsbD 4 = true := rfl

/-- **The `F192` product in `prove_layer`, on Kraken's semantics.** With the first factor `a` in
`xmm1` (`c0`, `c1`) and `rdx` (`c2`), the second factor `b` in `x86_64::karatsuba`'s operand
registers `xmm8`, `xmm9`, `xmm10`, and `G_SPILL_256`'s first 16 bytes in `xmm7`, the forty
instructions (of any sizes `n i`, from any position `pc`) end in the continuation with the `E` word
of `xmm1`'s qwords and `rdx` the product of `a`'s and `b`'s, the general registers other than
`rdx`, `rsi`, `rdi`, `r8`, the vector registers other than `xmm1` to `xmm6`, and the memory
unchanged, and the flags arbitrary. -/
theorem mul_spec [Kraken.Labels] (n : Fin 40 → Nat) (s : MachineData) (pc : Int64)
    (ret : Int64 → MachineData → Effects) (post : MachineState → Prop) (a b : F192)
    (h1 : s.zmms.get (⸨reg| %xmm1 ⸩) = pair a.c0 a.c1) (hdx : s.regs.get (⸨reg| %rdx ⸩) = a.c2)
    (h7 : s.zmms.get (⸨reg| %xmm7 ⸩) = FieldE.gSpill)
    (h8 : s.zmms.get (⸨reg| %xmm8 ⸩) = pair b.c0 b.c1)
    (h9 : s.zmms.get (⸨reg| %xmm9 ⸩) = pair b.c2 (b.c0 ^^^ b.c1))
    (h10 : s.zmms.get (⸨reg| %xmm10 ⸩) = pair (b.c0 ^^^ b.c2) (b.c1 ^^^ b.c2))
    (hpost : ∀ (regs : Reg64s) (z : RegZmms) (st : StatusFlags),
      (∀ r : Reg64, r ≠ .rdx → r ≠ .rsi → r ≠ .rdi → r ≠ .r8 → regs.get64 r = s.regs.get64 r) →
      (∀ r : RegMm, r ≠ .mm1 → r ≠ .mm2 → r ≠ .mm3 → r ≠ .mm4 → r ≠ .mm5 → r ≠ .mm6 →
        z.get512 r = s.zmms.get512 r) →
      F192.toE ⟨(z.get (⸨reg| %xmm1 ⸩)).lane 64 0, (z.get (⸨reg| %xmm1 ⸩)).lane 64 1,
        regs.get (⸨reg| %rdx ⸩)⟩ = a.toE * b.toE →
      (ret ((List.ofFn n).foldl (fun p k ↦ p + .ofNat k) pc)
        { s with regs, zmms := z, status := st }).All post) :
    (Directives.interp (List.zipWith Kraken.Sized.mk mulProg (List.ofFn n)) s pc ret).All post := by
  simp only [RegZmms.get, RegZmms.get512, AvxReg.base, AvxWidth.bits, Reg64s.get, Reg64s.get64,
    Reg.base, Reg.offset, Width.bits, take_drop_zero] at h1 hdx h7 h8 h9 h10
  simp only [mulProg, List.ofFn_succ, List.ofFn_zero, List.zipWith_cons_cons, List.zipWith_nil_left]
  iterate 40
    intros
    rw [Directives.interp]
    simp only [Directive.interp, Instr.interp, Kraken.Effects.All, AvxOperation.interp,
      AvxRegOrMem.interp, MachineData.setAvx, MachineData.setAvxReg, AvxShiftCount.interp,
      Operation.interp, RegOrMem.interp, Operand.interp, MachineData.set, MachineData.setReg,
      AvxRegOrMem.interpLow, RegZmms.get, RegZmms.set, RegZmms.get512, RegZmms.set512,
      AvxReg.base, ConstExpr.interp!, AvxWidth.bits, Width.bits, AddrExpr.interp, Reg64s.get,
      Reg64s.set, Reg64s.get64, Reg64s.set64, Reg.base, Reg.offset, h1, hdx, h7, h8, h9, h10,
      take_zeroExtend_128, UInt64.toBitVec_ofBitVec, BitVec.setWidth_eq,
      take_64_pair, take_64_zeroExtend, Width.toLaneWidth, ofLanes_W64, BitVec.cast_eq, xor_pair,
      imm_0, imm_17, imm_3, imm_60, imm_238, imm_1_toNat, clmulQwords_pair,
      getLsbD_0_0, getLsbD_0_4, getLsbD_17_0, getLsbD_17_4, ite_true, ite_false,
      Bool.false_eq_true, unpack_lo_pair, unpack_hi_pair, show 60 < 64 from by decide,
      show 3 < 64 from by decide, mapLanes_pair, packedBinOp_pair, shuffleBytes_gSpill_60,
      lane_pair_zero, lane_pair_one, BitVec.toAddressSize, BitVec.signed,
      lea_double, lea_times8, take_64_self, Nat.reduceDiv, Nat.reduceMod, Width.bytes,
      Nat.cast_one, Nat.cast_ofNat, Int.zero_add, drop_zero_64, spill_high, toNat_0_8,
      beq_self_eq_true, Nat.zero_mod]
  intros
  rw [Directives.interp]
  simp only [List.ofFn_succ, List.ofFn_zero, List.foldl_cons, List.foldl_nil] at hpost
  refine hpost _ _ _ ?_ ?_ ?_
  · intro r h1 h2 h3 h4
    cases r <;> first | contradiction | rfl
  · intro r h1 h2 h3 h4 h5 h6
    cases r <;> simp only [RegZmms.get512] <;> first | contradiction | exact rfl
  simp only [Reg64s.get, Reg64s.get64, Reg.base, Reg.offset, Width.bits, UInt64.toBitVec_ofBitVec,
    drop_zero_64, take_64_self, RegZmms.get, RegZmms.get512, AvxReg.base, AvxWidth.bits,
    take_zeroExtend_128, lane_pair_zero, lane_pair_one]
  rw [← toE_mul]
  congr 1
  clear hpost h1 h7 h8 h9 h10 hdx
  simp only [FieldE.mul, F192Unreduced.reduce_eq, mulUnreduced_eq, reduce_eq_lanes, F192.mk.injEq,
    take_64_eq_lane, add_self_eq_shiftLeft_one, reduce_body']
  refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> simp only [lane_xor] <;> ac_rfl

end

end ProverAsm.FieldLanes64.SeqE
