module

public import Elf.X64.Sym.Lanes
public import Spec.Keccak
import ProverAsm.Heavy

/-!
# The bit lengths of four words, by bytes

`layout_of` computes `table_log_heights` of the first four row counts with vector instructions: the number of leading
zeros of each half byte from a table, then of each byte, word, double word and quadword from its two halves. `lz d v` is
the number of leading zeros of the `d`-bit value `v`. `lz_pair` gives it for a value from its two halves, `layer8` to
`layer32` do so for each lane of the vectors, and `quad_lz` is the whole computation.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Body

open NativeRustcX64 NativeRustcX64.Sym
open LeanVM (bitLength)

@[expose] public section

/-- The leading zeros of `v` as a value of `d` bits. -/
def lz (d v : Nat) : Nat := d - bitLength v

/-- The table of the leading zeros of a half byte, twice. -/
def nibT : BitVec 256 := 0x0000000000000000010101010202030400000000000000000101010102020304#256

/-- The mask of the low half of each byte. -/
def nibF : BitVec 256 := 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f#256

/-- `0xff…` in each lane of `x` that is zero. -/
def eqz (n : LaneWidth) (h : n.bits < 256) (x : BitVec 256) : BitVec 256 :=
  BitVec.packedBinOp (simdW := .W256) n (fun x y ↦ if x == y then .allOnes _ else 0) x 0 h

/-- The high half byte of each byte. -/
def hiNib (x : BitVec 256) : BitVec 256 := (BitVec.mapLanes (simdW := .W256) .W16 (· >>> 4) x (by decide)) &&& nibF

/-- The leading zeros of each byte. -/
def lzB (x : BitVec 256) : BitVec 256 :=
  BitVec.packedBinOp (simdW := .W256) .W8 (· + ·)
    ((BitVec.shuffleBytes (w := .W256) nibT x) &&& eqz .W8 (by decide) (hiNib x))
    (BitVec.shuffleBytes (w := .W256) nibT (hiNib x)) (by decide)

/-- The leading zeros of each word, from those of its bytes. -/
def lzW (x r : BitVec 256) : BitVec 256 :=
  BitVec.packedBinOp (simdW := .W256) .W16 (· + ·) (BitVec.mapLanes (simdW := .W256) .W16 (· >>> 8) r (by decide))
    (r &&& BitVec.mapLanes (simdW := .W256) .W16 (· >>> 8) (eqz .W8 (by decide) x) (by decide)) (by decide)

/-- The leading zeros of each double word, from those of its words. -/
def lzD (x r : BitVec 256) : BitVec 256 :=
  BitVec.packedBinOp (simdW := .W256) .W32 (· + ·) (BitVec.mapLanes (simdW := .W256) .W32 (· >>> 16) r (by decide))
    (r &&& BitVec.mapLanes (simdW := .W256) .W32 (· >>> 16) (eqz .W16 (by decide) x) (by decide)) (by decide)

/-- The leading zeros of each double word of `x`. -/
def lz32 (x : BitVec 256) : BitVec 256 := lzD x (lzW x (lzB x))

/-- The high part of the last sum. -/
def lzHi (x : BitVec 256) : BitVec 256 := BitVec.mapLanes (simdW := .W256) .W64 (· >>> 32) (lz32 x) (by decide)

/-- The low part of the last sum, kept where the high double word is zero. -/
def lzLo (x : BitVec 256) : BitVec 256 :=
  lz32 x &&& BitVec.mapLanes (simdW := .W256) .W64 (· >>> 32) (eqz .W32 (by decide) x) (by decide)

end

public section

theorem bitLength_le {d v : Nat} (h : v < 2 ^ d) : bitLength v ≤ d := by
  unfold bitLength
  split
  · exact Nat.zero_le _
  · rename_i h0
    exact (Nat.log2_lt h0).mpr h

/-- **The leading zeros of a value from its halves.** -/
theorem lz_pair {d hi lo : Nat} (hhi : hi < 2 ^ d) (hlo : lo < 2 ^ d) :
    lz (d + d) (hi * 2 ^ d + lo) = lz d hi + if hi = 0 then lz d lo else 0 := by
  have h1 := bitLength_le hhi
  have h2 := bitLength_le hlo
  unfold lz
  by_cases h0 : hi = 0
  · subst h0
    have hz : bitLength 0 = 0 := rfl
    rw [ite_eq_left rfl, Nat.zero_mul, Nat.zero_add, hz]
    omega
  · rw [ite_eq_right h0]
    have hp : 0 < 2 ^ d := Nat.two_pow_pos d
    have hne : hi * 2 ^ d + lo ≠ 0 := by
      have := Nat.mul_pos (Nat.pos_of_ne_zero h0) hp
      omega
    have hl : Nat.log2 (hi * 2 ^ d + lo) = Nat.log2 hi + d := by
      apply Nat.le_antisymm
      · refine Nat.le_of_lt_succ ((Nat.log2_lt hne).mpr ?_)
        have h3 : hi + 1 ≤ 2 ^ (Nat.log2 hi + 1) := Nat.lt_log2_self
        have h4 := Nat.mul_le_mul_right (2 ^ d) h3
        rw [← Nat.pow_add, Nat.add_mul, Nat.one_mul] at h4
        rw [show (Nat.log2 hi + d).succ = Nat.log2 hi + 1 + d by omega]
        omega
      · refine (Nat.le_log2 hne).mpr ?_
        have := Nat.mul_le_mul_right (2 ^ d) (Nat.log2_self_le h0)
        rw [← Nat.pow_add] at this
        omega
    have e1 : bitLength (hi * 2 ^ d + lo) = Nat.log2 hi + d + 1 := by
      unfold bitLength
      rw [ite_eq_right hne, hl]
    have e2 : bitLength hi = Nat.log2 hi + 1 := by
      unfold bitLength
      rw [ite_eq_right h0]
    rw [e1, e2]
    omega

theorem append_toNat {d : Nat} (a b : BitVec d) : (a ++ b).toNat = a.toNat * 2 ^ d + b.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt b.isLt, Nat.shiftLeft_eq]

/-- One lane of a layer: the sum of the high half's zeros and, when that half is zero, of the low half's. -/
theorem pair_layer {d : Nat} (hd : 0 < d) {xh xl rh rl e : BitVec d} (hh : rh.toNat = lz d xh.toNat)
    (hl : rl.toNat = lz d xl.toNat) :
    (((rh ++ rl) >>> d) + ((rh ++ rl) &&& (((if xh == 0 then BitVec.allOnes d else 0) ++ e) >>> d))).toNat =
      lz (d + d) (xh ++ xl).toNat := by
  have hs : ∀ a b : BitVec d, ((a ++ b) >>> d).toNat = a.toNat := fun a b ↦ by
    rw [BitVec.toNat_ushiftRight, append_toNat, Nat.shiftRight_eq_div_pow, Nat.add_comm,
      Nat.add_mul_div_right _ _ (Nat.two_pow_pos d), Nat.div_eq_of_lt b.isLt, Nat.zero_add]
  have hm : ((rh ++ rl) &&& (((if xh == 0 then BitVec.allOnes d else 0) ++ e) >>> d)).toNat =
      if xh.toNat = 0 then rl.toNat else 0 := by
    rw [BitVec.toNat_and, hs]
    by_cases h : xh = 0
    · subst h
      rw [ite_eq_left (by simp), ite_eq_left (by simp), BitVec.toNat_allOnes, Nat.and_two_pow_sub_one_eq_mod,
        append_toNat, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt rl.isLt]
    · have h' : xh.toNat ≠ 0 := fun he ↦ h (BitVec.eq_of_toNat_eq he)
      rw [ite_eq_right (by simpa using h), ite_eq_right h']
      simp
  rw [BitVec.toNat_add, hs, hm, append_toNat, lz_pair xh.isLt xl.isLt, ← hh, ← hl]
  refine Nat.mod_eq_of_lt ?_
  have h1 := rh.isLt
  have h2 := rl.isLt
  have h3 : 2 * 2 ^ d ≤ 2 ^ (d + d) := by
    rw [Nat.pow_add]
    refine Nat.mul_le_mul_right _ ?_
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
  split <;> omega

/-- A lane is its two halves. -/
theorem lane_two {w : Nat} (v : BitVec w) (d i : Nat) : v.lane (d + d) i = v.lane d (2 * i + 1) ++ v.lane d (2 * i) :=
    by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hk, decide_true, Bool.true_and]
  have e1 : (d + d) * i = d * (2 * i) := by rw [← Nat.two_mul, Nat.mul_comm 2 d, Nat.mul_assoc]
  by_cases h : k < d
  · simp only [h, decide_true, Bool.true_and, ↓reduceIte, e1]
  · simp only [h, ↓reduceIte, show k - d < d by omega, decide_true, Bool.true_and]
    congr 1
    rw [e1, Nat.mul_add]
    omega

theorem lane_and {w : Nat} (a b : BitVec w) (c i : Nat) : (a &&& b).lane c i = a.lane c i &&& b.lane c i := by
  simp [BitVec.lane, BitVec.extractLsb'_and]

theorem lane_eqz (n : LaneWidth) (h : n.bits < 256) (x : BitVec 256) (i : Nat) (hi : i < 256 / n.bits) :
    (eqz n h x).lane n.bits i = if x.lane n.bits i == 0 then BitVec.allOnes _ else 0 := by
  have := lane_packedBinOp (simdW := .W256) n (fun x y ↦ if x == y then .allOnes _ else 0) x 0 h i hi
  refine this.trans ?_
  have h0 : (0 : BitVec 256).lane n.bits i = 0 := by simp [BitVec.lane]
  rw [show (0 : BitVec AvxWidth.W256.bits).lane n.bits i = 0 from h0]

/-! ## The bytes -/

theorem nibT_lane : ∀ i < 32, ∀ v < 16, nibT.lane 8 (16 * (i / 16) + v) = nibT.lane 8 v := by decide +kernel

theorem lane_shuf (m : BitVec 256) (i : Nat) (hi : i < 32) : (BitVec.shuffleBytes (w := .W256) nibT m).lane 8 i =
    if (m.lane 8 i).msb then 0#8 else nibT.lane 8 ((m.lane 8 i).toNat % 16) := by
  refine (lane_ofLanes .W256 .W8 _ (by decide) i hi).trans ?_
  show (if (m.lane 8 i).msb then 0#8 else nibT.lane 8 (16 * (i / 16) + (m.lane 8 i).toNat % 16)) = _
  rw [nibT_lane i hi _ (Nat.mod_lt _ (by decide))]

theorem nibF_bit : ∀ n < 256, nibF.getLsbD n = decide (n % 8 < 4) := by decide +kernel

theorem lane_hiNib (x : BitVec 256) (i : Nat) (hi : i < 32) : (hiNib x).lane 8 i = x.lane 8 i >>> 4 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have h16 : (BitVec.mapLanes (simdW := .W256) .W16 (· >>> 4) x (by decide)).getLsbD (8 * i + b) =
      (decide (8 * (i % 2) + b + 4 < 16) && x.getLsbD (8 * i + b + 4)) := by
    have h := congrArg (·.getLsbD (8 * (i % 2) + b))
      (lane_mapLanes (simdW := .W256) .W16 (· >>> 4) x (by decide) (i / 2) (show i / 2 < 16 by omega))
    have e1 : 16 * (i / 2) + (8 * (i % 2) + b) = 8 * i + b := by omega
    have e2 : 16 * (i / 2) + (4 + (8 * (i % 2) + b)) = 8 * i + b + 4 := by omega
    simp only [LaneWidth.bits, BitVec.lane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, e1, e2,
      show 8 * (i % 2) + b < 16 by omega, decide_true, Bool.true_and] at h
    rw [h]
    congr 2
    simp only [eq_iff_iff]
    omega
  have hF := nibF_bit (8 * i + b) (by omega)
  rw [show (8 * i + b) % 8 = b by omega] at hF
  have hl : ((hiNib x).lane 8 i).getLsbD b = (hiNib x).getLsbD (8 * i + b) := by
    simp only [BitVec.lane, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
  rw [hl, hiNib, BitVec.getLsbD_and, h16, hF, BitVec.getLsbD_ushiftRight]
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb']
  rw [show 8 * i + (4 + b) = 8 * i + b + 4 by omega]
  by_cases h : b < 4
  · simp [h, show 8 * (i % 2) + b + 4 < 16 by omega, show 4 + b < 8 by omega]
  · simp [h, show ¬ 4 + b < 8 by omega]

theorem byte_table : ∀ n < 256,
    (((if (BitVec.ofNat 8 n).msb then 0#8 else nibT.lane 8 ((BitVec.ofNat 8 n).toNat % 16)) &&&
      (if BitVec.ofNat 8 n >>> 4 == 0 then BitVec.allOnes 8 else 0)) +
      (if (BitVec.ofNat 8 n >>> 4).msb then 0#8 else nibT.lane 8 ((BitVec.ofNat 8 n >>> 4).toNat % 16))).toNat =
    lz 8 (BitVec.ofNat 8 n).toNat := by decide +kernel

/-- **The leading zeros of each byte.** -/
theorem lzB_lane (x : BitVec 256) (i : Nat) (hi : i < 32) : ((lzB x).lane 8 i).toNat = lz 8 (x.lane 8 i).toNat := by
  have h := lane_packedBinOp (simdW := .W256) .W8 (· + ·)
    ((BitVec.shuffleBytes (w := .W256) nibT x) &&& eqz .W8 (by decide) (hiNib x))
    (BitVec.shuffleBytes (w := .W256) nibT (hiNib x)) (by decide) i hi
  refine (congrArg BitVec.toNat h).trans ?_
  show (((BitVec.shuffleBytes (w := .W256) nibT x) &&& eqz .W8 (by decide) (hiNib x)).lane 8 i +
    (BitVec.shuffleBytes (w := .W256) nibT (hiNib x)).lane 8 i).toNat = _
  rw [lane_and, lane_shuf _ _ hi, lane_shuf _ _ hi, show (eqz .W8 (by decide) (hiNib x)).lane 8 i = _ from
    lane_eqz .W8 (by decide) (hiNib x) i hi]
  show ((_ &&& (if (hiNib x).lane 8 i == 0 then BitVec.allOnes 8 else 0)) + _).toNat = _
  rw [lane_hiNib x i hi]
  have := byte_table (x.lane 8 i).toNat (x.lane 8 i).isLt
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-! ## The layers -/

/-- **The leading zeros of each word.** -/
theorem lzW_lane {x r : BitVec 256} (h : ∀ i < 32, (r.lane 8 i).toNat = lz 8 (x.lane 8 i).toNat) (j : Nat)
    (hj : j < 16) :
    ((lzW x r).lane 16 j).toNat = lz 16 (x.lane 16 j).toNat := by
  have h1 := lane_packedBinOp (simdW := .W256) .W16 (· + ·)
    (BitVec.mapLanes (simdW := .W256) .W16 (· >>> 8) r (by decide))
    (r &&& BitVec.mapLanes (simdW := .W256) .W16 (· >>> 8) (eqz .W8 (by decide) x) (by decide)) (by decide) j hj
  refine (congrArg BitVec.toNat h1).trans ?_
  show ((BitVec.mapLanes (simdW := .W256) .W16 (· >>> 8) r (by decide)).lane 16 j +
    (r &&& BitVec.mapLanes (simdW := .W256) .W16 (· >>> 8) (eqz .W8 (by decide) x) (by decide)).lane 16 j).toNat = _
  rw [lane_and, show (BitVec.mapLanes (simdW := .W256) .W16 (· >>> 8) r (by decide)).lane 16 j = r.lane 16 j >>> 8 from
    lane_mapLanes (simdW := .W256) .W16 (· >>> 8) r (by decide) j hj,
    show (BitVec.mapLanes (simdW := .W256) .W16 (· >>> 8) (eqz .W8 (by decide) x) (by decide)).lane 16 j =
      (eqz .W8 (by decide) x).lane 16 j >>> 8 from
    lane_mapLanes (simdW := .W256) .W16 (· >>> 8) _ (by decide) j hj,
    show r.lane 16 j = _ from lane_two r 8 j, show x.lane 16 j = _ from lane_two x 8 j,
    show (eqz .W8 (by decide) x).lane 16 j = _ from lane_two _ 8 j,
    show (eqz .W8 (by decide) x).lane 8 (2 * j + 1) = _ from
      lane_eqz .W8 (by decide) x (2 * j + 1) (show 2 * j + 1 < 32 by omega)]
  exact pair_layer (d := 8) (by decide) (h _ (by omega)) (h _ (by omega))

/-- **The leading zeros of each double word.** -/
theorem lzD_lane {x r : BitVec 256} (h : ∀ i < 16, (r.lane 16 i).toNat = lz 16 (x.lane 16 i).toNat) (j : Nat)
    (hj : j < 8) : ((lzD x r).lane 32 j).toNat = lz 32 (x.lane 32 j).toNat := by
  have h1 := lane_packedBinOp (simdW := .W256) .W32 (· + ·)
    (BitVec.mapLanes (simdW := .W256) .W32 (· >>> 16) r (by decide))
    (r &&& BitVec.mapLanes (simdW := .W256) .W32 (· >>> 16) (eqz .W16 (by decide) x) (by decide)) (by decide) j hj
  refine (congrArg BitVec.toNat h1).trans ?_
  show ((BitVec.mapLanes (simdW := .W256) .W32 (· >>> 16) r (by decide)).lane 32 j +
    (r &&& BitVec.mapLanes (simdW := .W256) .W32 (· >>> 16) (eqz .W16 (by decide) x) (by decide)).lane 32 j).toNat = _
  rw [lane_and, show (BitVec.mapLanes (simdW := .W256) .W32 (· >>> 16) r
      (by decide)).lane 32 j = r.lane 32 j >>> 16 from
    lane_mapLanes (simdW := .W256) .W32 (· >>> 16) r (by decide) j hj,
    show (BitVec.mapLanes (simdW := .W256) .W32 (· >>> 16) (eqz .W16 (by decide) x) (by decide)).lane 32 j =
      (eqz .W16 (by decide) x).lane 32 j >>> 16 from
    lane_mapLanes (simdW := .W256) .W32 (· >>> 16) _ (by decide) j hj,
    show r.lane 32 j = _ from lane_two r 16 j, show x.lane 32 j = _ from lane_two x 16 j,
    show (eqz .W16 (by decide) x).lane 32 j = _ from lane_two _ 16 j,
    show (eqz .W16 (by decide) x).lane 16 (2 * j + 1) = _ from
      lane_eqz .W16 (by decide) x (2 * j + 1) (show 2 * j + 1 < 16 by omega)]
  exact pair_layer (d := 16) (by decide) (h _ (by omega)) (h _ (by omega))

/-- **The leading zeros of each quadword**: the sum of the two vectors that the code adds last. -/
theorem quad_lz (x : BitVec 256) (j : Nat) (hj : j < 4) :
    (lane64 (lzHi x) j + lane64 (lzLo x) j).toNat = lz 64 (lane64 x j).toNat := by
  have h : ∀ i < 8, ((lz32 x).lane 32 i).toNat = lz 32 (x.lane 32 i).toNat :=
    lzD_lane (lzW_lane (lzB_lane x))
  generalize hr : lz32 x = r at h
  show ((lzHi x).lane 64 j + (lzLo x).lane 64 j).toNat = lz 64 (x.lane 64 j).toNat
  rw [lzHi, lzLo, hr, lane_and,
    show (BitVec.mapLanes (simdW := .W256) .W64 (· >>> 32) r (by decide)).lane 64 j = r.lane 64 j >>> 32 from
    lane_mapLanes (simdW := .W256) .W64 (· >>> 32) r (by decide) j hj,
    show (BitVec.mapLanes (simdW := .W256) .W64 (· >>> 32) (eqz .W32 (by decide) x) (by decide)).lane 64 j =
      (eqz .W32 (by decide) x).lane 64 j >>> 32 from
    lane_mapLanes (simdW := .W256) .W64 (· >>> 32) _ (by decide) j hj,
    show r.lane 64 j = _ from lane_two r 32 j, show x.lane 64 j = _ from lane_two x 32 j,
    show (eqz .W32 (by decide) x).lane 64 j = _ from lane_two _ 32 j,
    show (eqz .W32 (by decide) x).lane 32 (2 * j + 1) = _ from
      lane_eqz .W32 (by decide) x (2 * j + 1) (show 2 * j + 1 < 8 by omega)]
  exact pair_layer (d := 32) (by decide) (h _ (by omega)) (h _ (by omega))

/-- A vector is known from its quadwords. -/
theorem ext_lane64 {x y : BitVec 256} (h : ∀ j < 4, lane64 x j = lane64 y j) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have := congrArg (·.getLsbD (i % 64)) (h (i / 64) (by omega))
  simp only [getLsbD_lane64, show i % 64 < 64 by omega, decide_true, Bool.true_and,
    show 64 * (i / 64) + i % 64 = i by omega] at this
  exact this

end

#guard_axioms quad_lz

end ProverAsm.Bus.X64.LayoutOf.Body
