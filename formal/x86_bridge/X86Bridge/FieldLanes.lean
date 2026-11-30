module

public import X86Bridge.FieldMul
public import X86.Model.Lanes

/-!
# `lanes::mul`, the vector product in `E`: the x86 model is `formal/`'s

`X86.Model.mulF128 g a b` is `lanes::mul` (`crates/stable_prover/primitives/src/field/lanes/x86.rs`) on 128-bit
registers, `g` the 16-byte table `G_SPILL` it loads. With the table's bytes (`GSpill`), each 64-bit lane of the
product is the coefficient of `LayerMulAdd.mulE` (`mulF128_lane`): the unreduced Karatsuba coefficients are
`MulUnreduced.karD0`, `karD1` (`d0_eq`, `d1_eq`), and the reduction through the table is `ReduceMap.red64`
(`VecLanes.red_vec`). Hence the product is `E`'s (`mulF128_toE`). The table's value in the binary satisfies `GSpill`
(`gSpill_ok`).
-/

@[expose] public section

namespace X86Bridge.Field

open LeanVM.Parameters
open X86.Model (V mulF128 clmul shuffle4E slli64 srli64 slli128_8 unpacklo unpackhi shuffleEpi8)
open X86.Pilot.LayerMulAdd (mulE shuf_lane128)
open X86.Pilot.VecLanes (gB red_vec)
open X86.Pilot.MulUnreduced (karD0 karD1 kar lo_shl1 hi_shl1)

/-- The bytes of `G_SPILL`: byte `n` is the spill of a top nibble `n`. -/
def GSpill (g : V) : Prop := ∀ i < 16, g.extractLsb' (8 * i) 8 = BitVec.ofNat 8 (gB (i % 16))

/-- `G_SPILL` as the binary holds it, its two words. -/
def gSpill : V := BitVec.ofNat 64 X86.Pilot.VecLanes.G1 ++ BitVec.ofNat 64 X86.Pilot.VecLanes.G0

theorem gSpill_ok : GSpill gSpill := by
  unfold GSpill gSpill
  decide +kernel

/-! ## Lanes -/

theorem lane_slli (n : Nat) (hn : n < 64) (x : V) {k : Nat} (hk : k < 2) :
    (slli64 n x).extractLsb' (64 * k) 64 = x.extractLsb' (64 * k) 64 <<< n := by
  unfold slli64 BitVec.mapLanes
  rw [BitVec.extractLsb'_ofLanes64_at _ _ (by omega) (by omega)]
  simp only [hn, ↓reduceIte, BitVec.lane, show 64 * (64 * k / 64) = 64 * k by omega]

theorem lane_unlo (x y : V) {k : Nat} (hk : k < 2) :
    (unpacklo x y).extractLsb' (64 * k) 64 = if k = 0 then x.extractLsb' 0 64 else y.extractLsb' 0 64 := by
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  all_goals simp only [unpacklo]
  all_goals lane_simp

theorem lane_unhi (x y : V) {k : Nat} (hk : k < 2) :
    (unpackhi x y).extractLsb' (64 * k) 64 = if k = 0 then x.extractLsb' 64 64 else y.extractLsb' 64 64 := by
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  all_goals simp only [unpackhi]
  all_goals lane_simp

/-- The spill: the table at the top nibble of each lane. -/
theorem lane_spill (g H : V) (hg : GSpill g) {k : Nat} (hk : k < 2) :
    (shuffleEpi8 g (srli64 60 H)).extractLsb' (64 * k) 64 =
      BitVec.ofNat 64 (gB (H.extractLsb' (64 * k) 64 >>> 60).toNat) :=
  shuf_lane128 g H hg hk

/-! ## The unreduced coefficients -/

/-- `p0 + p1` is `karD0`. -/
theorem d0_eq (a b : V) : clmul 0x00 a b ^^^ clmul 0x11 a b =
    karD0 (a.extractLsb' 0 64) (a.extractLsb' 64 64) (b.extractLsb' 0 64) (b.extractLsb' 64 64) := by
  apply BitVec.eq_of_lanes128
  all_goals simp only [clmul, karD0]
  all_goals lane_simp

/-- `p01 + d0 + x p1` is `karD1`. -/
theorem d1_eq (a b : V) :
    (clmul 0x00 (a ^^^ shuffle4E a) (b ^^^ shuffle4E b) ^^^ (clmul 0x00 a b ^^^ clmul 0x11 a b)) ^^^
      (slli64 1 (clmul 0x11 a b) ||| slli128_8 (srli64 63 (clmul 0x11 a b))) =
    karD1 (a.extractLsb' 0 64) (a.extractLsb' 64 64) (b.extractLsb' 0 64) (b.extractLsb' 64 64) := by
  apply BitVec.eq_of_lanes128
  all_goals simp only [clmul, karD1, karD0, shuffle4E, slli64, srli64, slli128_8]
  all_goals lane_simp
  · rw [lo_shl1, BitVec.or_zero]
  · rw [hi_shl1]

/-! ## The product -/

theorem red_lanes (lo h : BitVec 64) :
    (lo ^^^ (h ^^^ h <<< 1)) ^^^ ((h ^^^ h <<< 1) <<< 3 ^^^ BitVec.ofNat 64 (gB (h >>> 60).toNat)) =
      X86.Pilot.ReduceMap.red64 lo h := by
  rw [red_vec, BitVec.add_self_eq_shiftLeft]
  ac_rfl

/-- **Lane `k` of `lanes::mul` is the product's coefficient `k`.** -/
theorem mulF128_lane (g a b : V) (hg : GSpill g) {k : Nat} (hk : k < 2) :
    (mulF128 g a b).extractLsb' (64 * k) 64 =
      mulE (a.extractLsb' 0 64) (a.extractLsb' 64 64) (b.extractLsb' 0 64) (b.extractLsb' 64 64) k := by
  unfold mulF128
  dsimp only
  rw [d1_eq a b, d0_eq a b, BitVec.extractLsb'_xor, BitVec.extractLsb'_xor, BitVec.extractLsb'_xor,
    BitVec.extractLsb'_xor, lane_spill g _ hg hk, lane_slli 3 (by decide) _ hk, BitVec.extractLsb'_xor,
    lane_slli 1 (by decide) _ hk, lane_unlo _ _ hk, lane_unhi _ _ hk, red_lanes]
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · rw [ite_eq_left rfl, ite_eq_left rfl, mulE, kar, ite_eq_left rfl]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), mulE, kar, ite_eq_right (by decide)]

/-- **`lanes::mul` is the product in `E`**: its two words are the product's limbs. -/
theorem mulF128_toE (g a b : V) (hg : GSpill g) :
    E.ofLimbs (BF64.ofBitVec ((mulF128 g a b).extractLsb' 0 64)) (BF64.ofBitVec ((mulF128 g a b).extractLsb' 64 64)) =
      E.ofLimbs (BF64.ofBitVec (a.extractLsb' 0 64)) (BF64.ofBitVec (a.extractLsb' 64 64)) *
        E.ofLimbs (BF64.ofBitVec (b.extractLsb' 0 64)) (BF64.ofBitVec (b.extractLsb' 64 64)) := by
  have h0 := mulF128_lane g a b hg (k := 0) (by decide)
  have h1 := mulF128_lane g a b hg (k := 1) (by decide)
  rw [Nat.mul_zero] at h0
  rw [Nat.mul_one] at h1
  rw [h0, h1]
  exact mulE_toE _ _ _ _

end X86Bridge.Field

end
