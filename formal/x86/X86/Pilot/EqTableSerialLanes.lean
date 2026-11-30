module

public import X86.Pilot.EqTableSerialModel
public import X86.Model.Lanes

/-!
# `lanes::mul` is `mulEl`: the model of `field::mul` and `eq_table_serial`'s inline product agree

With the table `G_SPILL` (`GSpill`), lane `k` of `X86.Model.mulF128 g a b` is `LayerMulAdd.mulE`'s coefficient `k`
(`mulF128_lane`), so an element pair's product is `mulEl` (`mulF128_toV`). The proof is
`formal/x86_bridge`'s `X86Bridge.Field.mulF128_lane`, restated here for `eq_table_serial`'s contract.
-/

namespace X86.Pilot.EqTableSerial

open X86
open X86.Model (V mulF128 clmul shuffle4E slli64 srli64 slli128_8 unpacklo unpackhi shuffleEpi8 pair)
open X86.Pilot.LayerMulAdd (mulE mulP pxor shuf_lane128)
open X86.Pilot.VecLanes (gB red_vec)
open X86.Pilot.MulUnreduced (karD0 karD1 kar lo_shl1 hi_shl1)

@[expose] public section

/-- The bytes of `G_SPILL`: byte `n` is the spill of a top nibble `n`. -/
def GSpill (g : V) : Prop := ∀ i < 16, g.extractLsb' (8 * i) 8 = BitVec.ofNat 8 (gB (i % 16))

/-- `G_SPILL` as the binary holds it. -/
def gSpill : V := BitVec.ofNat 64 X86.Pilot.VecLanes.G1 ++ BitVec.ofNat 64 X86.Pilot.VecLanes.G0

theorem gSpill_ok : GSpill gSpill := by
  unfold GSpill gSpill
  decide +kernel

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

theorem lane_spill (g H : V) (hg : GSpill g) {k : Nat} (hk : k < 2) :
    (shuffleEpi8 g (srli64 60 H)).extractLsb' (64 * k) 64 =
      BitVec.ofNat 64 (gB (H.extractLsb' (64 * k) 64 >>> 60).toNat) :=
  shuf_lane128 g H hg hk

theorem d0_eqV (a b : V) : clmul 0x00 a b ^^^ clmul 0x11 a b =
    karD0 (a.extractLsb' 0 64) (a.extractLsb' 64 64) (b.extractLsb' 0 64) (b.extractLsb' 64 64) := by
  apply BitVec.eq_of_lanes128
  all_goals simp only [clmul, karD0]
  all_goals lane_simp

theorem d1_eqV (a b : V) :
    (clmul 0x00 (a ^^^ shuffle4E a) (b ^^^ shuffle4E b) ^^^ (clmul 0x00 a b ^^^ clmul 0x11 a b)) ^^^
      (slli64 1 (clmul 0x11 a b) ||| slli128_8 (srli64 63 (clmul 0x11 a b))) =
    karD1 (a.extractLsb' 0 64) (a.extractLsb' 64 64) (b.extractLsb' 0 64) (b.extractLsb' 64 64) := by
  apply BitVec.eq_of_lanes128
  all_goals simp only [clmul, karD1, karD0, shuffle4E, slli64, srli64, slli128_8]
  all_goals lane_simp
  · rw [lo_shl1, BitVec.or_zero]
  · rw [hi_shl1]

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
  rw [d1_eqV a b, d0_eqV a b, BitVec.extractLsb'_xor, BitVec.extractLsb'_xor, BitVec.extractLsb'_xor,
    BitVec.extractLsb'_xor, lane_spill g _ hg hk, lane_slli 3 (by decide) _ hk, BitVec.extractLsb'_xor,
    lane_slli 1 (by decide) _ hk, lane_unlo _ _ hk, lane_unhi _ _ hk, red_lanes]
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · rw [ite_eq_left rfl, ite_eq_left rfl, mulE, kar, ite_eq_left rfl]
  · rw [ite_eq_right (by decide), ite_eq_right (by decide), mulE, kar, ite_eq_right (by decide)]

/-- An element as a 128-bit value, high word first. -/
def toV (p : El) : V := pair p.2 p.1

theorem toV_lo (p : El) : (toV p).extractLsb' 0 64 = p.1 := BitVec.extractLsb'_append64_lo _ _
theorem toV_hi (p : El) : (toV p).extractLsb' 64 64 = p.2 := BitVec.extractLsb'_append64_hi _ _

/-- **The product**: `lanes::mul` of two elements is `mulEl`. -/
theorem mulF128_toV (g : V) (hg : GSpill g) (a b : El) : mulF128 g (toV a) (toV b) = toV (mulEl a b) := by
  apply BitVec.eq_of_lanes128
  · have h := mulF128_lane g (toV a) (toV b) hg (k := 0) (by decide)
    rw [Nat.mul_zero] at h
    rw [h, toV_lo, toV_lo, toV_hi, toV_hi, toV_lo]
    rfl
  · have h := mulF128_lane g (toV a) (toV b) hg (k := 1) (by decide)
    rw [Nat.mul_one] at h
    rw [h, toV_lo, toV_lo, toV_hi, toV_hi, toV_hi]
    rfl

theorem toV_xor (a b : El) : toV (pxor a b) = toV a ^^^ toV b := by
  apply BitVec.eq_of_lanes128
  · rw [BitVec.extractLsb'_xor, toV_lo, toV_lo, toV_lo]
    rfl
  · rw [BitVec.extractLsb'_xor, toV_hi, toV_hi, toV_hi]
    rfl

end

end X86.Pilot.EqTableSerial
