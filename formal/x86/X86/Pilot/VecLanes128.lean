module

public import X86.Pilot.VecLanes

/-!
# Lanes of 128-bit vectors

`VecLanes`' per-lane lemmas on XMM operands: XOR, shifts, `VPADDQ`, the unpacks, and the `G_SPILL` lookup
(`shuf_lane128`, `shuf128` with the table any operand holding its bytes).
-/

namespace X86.Pilot.VecLanes

open X86.Sym

@[expose] public section

theorem w128 {k : Nat} (hk : k < 2) : 64 * k + 64 ≤ AvxWidth.W128.bits := by simp [AvxWidth.bits]; omega

/-- `VecLanes.shuf_lane` on 128 bits. -/
theorem shuf_lane128 (T H : BitVec 128) (hT : ∀ i < 16, T.extractLsb' (8 * i) 8 = BitVec.ofNat 8 (gB (i % 16)))
    {k : Nat} (hk : k < 2) :
    (T.shuffleBytes (H.mapLanes 64 fun v => if 60 < 64 then v >>> 60 else 0#64)).extractLsb' (64 * k) 64 =
      BitVec.ofNat 64 (gB (H.extractLsb' (64 * k) 64 >>> 60).toNat) := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [BitVec.getLsbD_extractLsb']
  simp only [hj, decide_true, Bool.true_and]
  unfold BitVec.shuffleBytes
  rw [getLsbD_ofLanes _ (by decide) (by omega) (by omega)]
  have hi : (64 * k + j) / 8 = 8 * k + j / 8 := by omega
  have hr : (64 * k + j) % 8 = j % 8 := by omega
  rw [hi, hr]
  have hidx : (H.mapLanes 64 fun v => if 60 < 64 then v >>> 60 else 0#64).lane 8 (8 * k + j / 8) =
      if j / 8 = 0 then BitVec.ofNat 8 (H.extractLsb' (64 * k) 64 >>> 60).toNat else 0#8 := by
    rw [BitVec.lane, show 8 * (8 * k + j / 8) = 64 * k + 8 * (j / 8) by omega,
      ← BitVec.extractLsb'_extractLsb' _ _ _ 64 _ (by omega)]
    unfold BitVec.mapLanes
    rw [BitVec.extractLsb'_ofLanes64_at _ _ (by omega) (by omega), show 64 * k / 64 = k by omega]
    simp only [BitVec.lane, Nat.reduceLT, ↓reduceIte]
    rw [shr60_byte]
  have hn : (H.extractLsb' (64 * k) 64 >>> 60).toNat < 16 := by
    have := (H.extractLsb' (64 * k) 64).isLt
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; omega
  simp only []
  rw [hidx]
  generalize (H.extractLsb' (64 * k) 64 >>> 60).toNat = n at hn ⊢
  by_cases hb : j / 8 = 0
  · simp only [hb, ↓reduceIte, Nat.add_zero]
    have hm : (BitVec.ofNat 8 n).msb = false := by
      rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]; simp only [decide_eq_false_iff_not]; omega
    rw [hm, BitVec.toNat_ofNat]
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.lane]
    rw [Nat.mod_eq_of_lt (show n < 2 ^ 8 by omega), hT _ (by omega),
      show (16 * ((8 * k) / 16) + n % 16) % 16 = n by omega, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
      Nat.mod_eq_of_lt (show j < 8 by omega)]
    simp [show j < 8 by omega, hj]
  · simp only [hb, ↓reduceIte, BitVec.msb_zero, Bool.false_eq_true, BitVec.toNat_zero, Nat.zero_mod, Nat.add_zero,
      BitVec.lane]
    rw [hT _ (by omega), show 16 * ((8 * k + j / 8) / 16) % 16 = 0 by omega, gB_zero, BitVec.getLsbD_ofNat,
      BitVec.getLsbD_ofNat, Nat.zero_testBit,
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (gB_lt _) (Nat.pow_le_pow_right (by decide) (by omega) :
        2 ^ 8 ≤ 2 ^ j))]
    simp

section
variable [Labels] (E : Env)

theorem xor128 (x y : VSym) {k : Nat} (hk : k < 2) :
    ((VSym.bin .xor .W128 x y).eval E).extractLsb' (64 * k) 64 =
      (x.eval E).extractLsb' (64 * k) 64 ^^^ (y.eval E).extractLsb' (64 * k) 64 := by
  simp only [VSym.eval, VBin.apply, lane_vext, BitVec.extractLsb'_xor]
  rw [lane_vlow _ _ _ (w128 hk), lane_vlow _ _ _ (w128 hk)]

theorem shl128 (x : VSym) {k : Nat} (hk : k < 2) :
    ((VSym.un (.shlq 3) .W128 x).eval E).extractLsb' (64 * k) 64 = (x.eval E).extractLsb' (64 * k) 64 <<< 3 := by
  simp only [VSym.eval, VUn.apply, lane_vext, BitVec.mapLanes]
  rw [BitVec.extractLsb'_ofLanes64_at _ _ (by omega) (by simp [AvxWidth.bits]; omega)]
  simp only [Nat.reduceLT, ↓reduceIte, BitVec.lane, show 64 * (64 * k / 64) = 64 * k by omega]
  rw [lane_vlow _ _ _ (w128 hk)]

theorem add128 (x : VSym) {k : Nat} (hk : k < 2) :
    ((VSym.bin .addq .W128 x x).eval E).extractLsb' (64 * k) 64 =
      (x.eval E).extractLsb' (64 * k) 64 + (x.eval E).extractLsb' (64 * k) 64 := by
  simp only [VSym.eval, VBin.apply, lane_vext]
  rw [BitVec.extractLsb'_packedBinOp64_at _ _ _ _ (by omega) (by simp [AvxWidth.bits]; omega),
    lane_vlow _ _ _ (w128 hk)]

/-- A `G_SPILL` lookup on 128 bits: `T` holds the table's bytes in its low 128 bits. -/
theorem shuf128 (T X : VSym)
    (hT : ∀ i < 16, (vlow .W128 (T.eval E)).extractLsb' (8 * i) 8 = BitVec.ofNat 8 (gB (i % 16)))
    {k : Nat} (hk : k < 2) :
    ((VSym.bin .shuffleBytes .W128 T (.un (.shrq 60) .W128 X)).eval E).extractLsb' (64 * k) 64 =
      BitVec.ofNat 64 (gB ((X.eval E).extractLsb' (64 * k) 64 >>> 60).toNat) := by
  simp only [VSym.eval, VBin.apply, VUn.apply, lane_vext, vlow_vext]
  rw [shuf_lane128 _ _ hT hk, lane_vlow _ _ _ (w128 hk)]

theorem unlo128 (x y : VSym) {k : Nat} (hk : k < 2) :
    ((VSym.bin (.unpack 64 false) .W128 x y).eval E).extractLsb' (64 * k) 64 =
      if k = 0 then (x.eval E).extractLsb' 0 64 else (y.eval E).extractLsb' 0 64 := by
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  all_goals simp only [VSym.eval, VBin.apply]
  all_goals generalize x.eval E = X
  all_goals generalize y.eval E = Y
  all_goals lane_simp

theorem unhi128 (x y : VSym) {k : Nat} (hk : k < 2) :
    ((VSym.bin (.unpack 64 true) .W128 x y).eval E).extractLsb' (64 * k) 64 =
      if k = 0 then (x.eval E).extractLsb' 64 64 else (y.eval E).extractLsb' 64 64 := by
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  all_goals simp only [VSym.eval, VBin.apply]
  all_goals generalize x.eval E = X
  all_goals generalize y.eval E = Y
  all_goals lane_simp

end

end

end X86.Pilot.VecLanes
