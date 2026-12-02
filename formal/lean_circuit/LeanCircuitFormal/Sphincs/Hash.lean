module

public import LeanCircuitFormal.Sphincs.Vocab
public import LeanCircuitFormal.Hash.Xmss
public import LeanCircuitFormal.Field
public import Statement.LeanSphincs

/-!
# leanSPHINCS bit packing, addresses, and hashes on lanes

Bridges the 64-bit lane representations of `buildSphincsCircuit 4` to `Sphincs` in
`Statement/LeanSphincs.lean`:

1. `packBits` and `spreadK_eq_packBits`: generic correspondence between `spreadK` over boolean
   `K`-cells and bit-packed `UInt64` words.
2. `be32UInt64` / `be64UInt64` and `sphincs_address_toBytes`: every FIPS 205 / leanSPHINCS 32-byte
   `Address` equals four 64-bit lanes built with `be32Bit`, `be64Bit`, and `typeLane`.
3. `addressedHash_lanes` and `keccak256_words_plus_u32`: one-block and multi-block Keccak-256
   correspondence for addressed hashes (`F`, `H`, `T_l`), 68-byte `WOTS_ENC`, and 84-byte `H_msg`.
4. `digest_fors_bits` and `digest_index_bits`: `sigDigestBit` / `sigIndexBit` match
   `Sphincs.digestForsLeaves` and `Sphincs.digestIndex`.
5. `base2bDigits_of_acc`: the `sphincs chains` base-4 accumulators under `k ^^^ 60` match
   `Sphincs.TargetSum.base2bDigits`.
-/

@[expose] public section

namespace LeanCircuitFormal.Sphincs.Hash

open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.KeccakHash (keccak256 wordBytes padBlock rate padFirst padLast)
open LeanCircuit LeanCircuit.Ir LeanCircuit.Compile LeanCircuit.Circuits.Common
open LeanCircuit.Circuits.Sphincs
open LeanCircuitFormal.Hash
open HashSig HashSig.OverPermutation

/-! ## Bit packing (`spreadK` ↔ `UInt64`) -/

/-- Pack `n` booleans `b 0, ..., b (n - 1)` into a `UInt64` at bit positions `pos 0, ..., pos (n - 1)`. -/
def packBits (b : Nat → Bool) (pos : Nat → Nat) : Nat → UInt64
  | 0 => 0
  | n + 1 => packBits b pos n ^^^ (if b n then (1 : UInt64) <<< (pos n).toUInt64 else 0)

theorem spreadK_eq_packBits {bits : Nat → K} {b : Nat → Bool} {pos : Nat → Nat} {n : Nat}
    (hb : ∀ t < n, bits t = if b t then 1 else 0) :
    spreadK bits pos n = word (packBits b pos n) := by
  induction n with
  | zero => simp [spreadK, packBits, word_zero]
  | succ n ih =>
    rw [spreadK, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton]
    have hprev := ih fun t ht ↦ hb t (by omega)
    rw [show ((List.range n).map fun t ↦ bits t * word ((1 : UInt64) <<< (pos t).toUInt64)).sum =
      spreadK bits pos n from rfl, hprev, packBits, word_xor, hb n (by omega)]
    cases b n
    · simp [word_zero]
    · simp

theorem testBit_one_shiftLeft {p j : Nat} (hp : p < 64) (_hj : j < 64) :
    (((1 : UInt64) <<< p.toUInt64).toNat).testBit j = decide (j = p) := by
  have hp64 : p.toUInt64.toNat % 64 = p := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega : p < 2 ^ 64),
      Nat.mod_eq_of_lt hp]
  have hpow : 2 ^ p < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hp
  rw [UInt64.toNat_shiftLeft, hp64, show (1 : UInt64).toNat = 1 from rfl, Nat.shiftLeft_eq,
    Nat.one_mul, Nat.mod_eq_of_lt hpow, Nat.testBit_two_pow]
  by_cases h : p = j
  · subst h; simp
  · simp [h, Ne.symm h]

theorem packBits_testBit {b : Nat → Bool} {pos : Nat → Nat} {n : Nat}
    (hlt : ∀ t < n, pos t < 64)
    (hinj : ∀ t₁ < n, ∀ t₂ < n, pos t₁ = pos t₂ → t₁ = t₂)
    {j : Nat} (hj : j < 64) :
    (packBits b pos n).toNat.testBit j =
      decide (∃ t < n, pos t = j ∧ b t = true) := by
  induction n with
  | zero => simp [packBits]
  | succ n ih =>
    rw [packBits, UInt64.toNat_xor, Nat.testBit_xor,
      ih (fun t ht ↦ hlt t (by omega)) (fun t₁ h₁ t₂ h₂ ↦ hinj t₁ (by omega) t₂ (by omega))]
    by_cases hjn : pos n = j
    · have hno : ¬ ∃ t < n, pos t = j ∧ b t = true := by
        rintro ⟨t, ht, hpt, -⟩
        have := hinj t (by omega) n (by omega) (hpt.trans hjn.symm)
        omega
      simp only [hno, decide_false, Bool.false_xor]
      cases hbn : b n
      · simp only [Bool.false_eq_true, ↓reduceIte, UInt64.toNat_zero, Nat.zero_testBit]
        symm; rw [decide_eq_false_iff_not]
        rintro ⟨t, ht, hpt, hbt⟩
        have htn : t = n := hinj t ht n (by omega) (hpt.trans hjn.symm)
        subst htn; simp [hbn] at hbt
      · rw [ite_eq_left rfl, testBit_one_shiftLeft (hlt n (by omega)) hj, hjn, decide_eq_true rfl]
        symm; rw [decide_eq_true_eq]
        exact ⟨n, by omega, hjn, hbn⟩
    · have hbit : (if b n = true then (1 : UInt64) <<< (pos n).toUInt64 else 0).toNat.testBit j = false := by
        cases b n
        · simp
        · rw [ite_eq_left rfl, testBit_one_shiftLeft (hlt n (by omega)) hj,
            decide_eq_false (Ne.symm hjn)]
      rw [hbit, Bool.xor_false]
      apply decide_eq_decide.mpr
      constructor
      · rintro ⟨t, ht, hpt, hbt⟩; exact ⟨t, by omega, hpt, hbt⟩
      · rintro ⟨t, ht, hpt, hbt⟩
        have hne : t ≠ n := fun he ↦ hjn (he ▸ hpt)
        exact ⟨t, by omega, hpt, hbt⟩

theorem packBits_id_testBit {b : Nat → Bool} {n : Nat} (hn : n ≤ 64) {j : Nat} (hj : j < 64) :
    (packBits b (fun t ↦ t) n).toNat.testBit j = if j < n then b j else false := by
  rw [packBits_testBit (fun t ht ↦ by omega) (fun _ _ _ _ h ↦ h) hj]
  by_cases hjn : j < n
  · simp only [hjn, ↓reduceIte]
    cases hbj : b j
    · rw [decide_eq_false_iff_not]; rintro ⟨t, -, rfl, hbt⟩; simp [hbj] at hbt
    · rw [decide_eq_true_eq]; exact ⟨j, hjn, rfl, hbj⟩
  · simp only [hjn, ↓reduceIte]
    rw [decide_eq_false_iff_not]; rintro ⟨t, ht, rfl, -⟩; omega

/-- Convert a boolean `K`-cell (`x = 0 ∨ x = 1`) into a `Bool`. -/
def kBool (x : K) : Bool := decide (x = 1)

theorem kBool_spec {x : K} (hx : x = 0 ∨ x = 1) : x = if kBool x then 1 else 0 := by
  rcases hx with rfl | rfl
  · simp [kBool]
  · simp [kBool]

theorem packBits_id_eq_word {b : Nat → Bool} {n : Nat} (hn : n ≤ 64) {w : UInt64}
    (heq : word (packBits b (fun t ↦ t) n) = word w) :
    ∀ t < n, b t = w.toNat.testBit t := by
  have hw := word_injective heq
  intro t ht
  have h := congrArg (fun x : UInt64 ↦ x.toNat.testBit t) hw
  rw [packBits_id_testBit hn (by omega), ite_eq_left ht] at h
  exact h

theorem packBits_congr {b₁ b₂ : Nat → Bool} {pos₁ pos₂ : Nat → Nat} {n : Nat}
    (hb : ∀ t < n, b₁ t = b₂ t) (hp : ∀ t < n, pos₁ t = pos₂ t) :
    packBits b₁ pos₁ n = packBits b₂ pos₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [packBits, packBits, ih (fun t ht ↦ hb t (by omega)) (fun t ht ↦ hp t (by omega)),
      hb n (by omega), hp n (by omega)]

theorem packBits_ext {b₁ b₂ : Nat → Bool} {pos₁ pos₂ : Nat → Nat} {n₁ n₂ : Nat}
    (hlt₁ : ∀ t < n₁, pos₁ t < 64) (hinj₁ : ∀ t₁ < n₁, ∀ t₂ < n₁, pos₁ t₁ = pos₁ t₂ → t₁ = t₂)
    (hlt₂ : ∀ t < n₂, pos₂ t < 64) (hinj₂ : ∀ t₁ < n₂, ∀ t₂ < n₂, pos₂ t₁ = pos₂ t₂ → t₁ = t₂)
    (h : ∀ j < 64, (∃ t < n₁, pos₁ t = j ∧ b₁ t = true) ↔ (∃ t < n₂, pos₂ t = j ∧ b₂ t = true)) :
    packBits b₁ pos₁ n₁ = packBits b₂ pos₂ n₂ := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 64
  · rw [packBits_testBit hlt₁ hinj₁ hj, packBits_testBit hlt₂ hinj₂ hj]
    exact decide_eq_decide.mpr (h j hj)
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (UInt64.toNat_lt _) (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (UInt64.toNat_lt _) (Nat.pow_le_pow_right (by decide) (by omega)))]

/-! ## Big-endian 32-bit and 64-bit address words -/

/-- Pack the low 32 bits of `x` in big-endian byte order into the `atPos`-th 32-bit half of a `UInt64`. -/
def be32UInt64 (x atPos : Nat) : UInt64 :=
  packBits (fun t ↦ x.testBit t) (fun t ↦ be32Bit t atPos) 32

/-- Pack the low 64 bits of `x` in big-endian byte order into a `UInt64`. -/
def be64UInt64 (x : Nat) : UInt64 :=
  packBits (fun t ↦ x.testBit t) be64Bit 64

theorem be32Bit_lt {t atPos : Nat} (ht : t < 32) (ha : atPos < 2) : be32Bit t atPos < 64 := by
  unfold be32Bit; omega

theorem be32Bit_inj {atPos : Nat} {t₁ t₂ : Nat} (h₁ : t₁ < 32) (h₂ : t₂ < 32)
    (he : be32Bit t₁ atPos = be32Bit t₂ atPos) : t₁ = t₂ := by
  unfold be32Bit at he; omega

theorem be64Bit_lt {t : Nat} (ht : t < 64) : be64Bit t < 64 := by
  unfold be64Bit; omega

theorem be64Bit_inj {t₁ t₂ : Nat} (h₁ : t₁ < 64) (h₂ : t₂ < 64)
    (he : be64Bit t₁ = be64Bit t₂) : t₁ = t₂ := by
  unfold be64Bit at he; omega

theorem be32UInt64_testBit {x atPos j : Nat} (ha : atPos < 2) (hj : j < 64) :
    (be32UInt64 x atPos).toNat.testBit j =
      if j / 32 = atPos then x.testBit (8 * (3 - j % 32 / 8) + j % 8) else false := by
  rw [be32UInt64, packBits_testBit (fun t ht ↦ be32Bit_lt ht ha) (fun _ h₁ _ h₂ ↦ be32Bit_inj h₁ h₂) hj]
  by_cases hja : j / 32 = atPos
  · simp only [hja, ↓reduceIte]
    let t0 := 8 * (3 - j % 32 / 8) + j % 8
    have ht0 : t0 < 32 := by omega
    have hpos : be32Bit t0 atPos = j := by unfold be32Bit; dsimp [t0]; omega
    cases hxt : x.testBit t0
    · rw [decide_eq_false_iff_not]
      rintro ⟨t, ht, hpt, hbt⟩
      have : t = t0 := be32Bit_inj ht ht0 (hpt.trans hpos.symm)
      subst this; simp [hxt] at hbt
    · rw [decide_eq_true_eq]
      exact ⟨t0, ht0, hpos, hxt⟩
  · simp only [hja, ↓reduceIte]
    rw [decide_eq_false_iff_not]
    rintro ⟨t, ht, hpt, -⟩
    unfold be32Bit at hpt; omega

theorem be64UInt64_testBit {x j : Nat} (hj : j < 64) :
    (be64UInt64 x).toNat.testBit j = x.testBit (8 * (7 - j / 8) + j % 8) := by
  rw [be64UInt64, packBits_testBit (fun t ht ↦ be64Bit_lt ht) (fun _ h₁ _ h₂ ↦ be64Bit_inj h₁ h₂) hj]
  let t0 := 8 * (7 - j / 8) + j % 8
  have ht0 : t0 < 64 := by omega
  have hpos : be64Bit t0 = j := by unfold be64Bit; dsimp [t0]; omega
  cases hxt : x.testBit t0
  · rw [decide_eq_false_iff_not]
    rintro ⟨t, ht, hpt, hbt⟩
    have : t = t0 := be64Bit_inj ht ht0 (hpt.trans hpos.symm)
    subst this; simp [hxt] at hbt
  · rw [decide_eq_true_eq]
    exact ⟨t0, ht0, hpos, hxt⟩

/-- If `x < 2^n` and `n ≤ 32`, packing only the first `n` bits gives `be32UInt64 x atPos`. -/
theorem be32UInt64_of_lt {x atPos n : Nat} (ha : atPos < 2) (hn : n ≤ 32) (hx : x < 2 ^ n) :
    packBits (fun t ↦ x.testBit t) (fun t ↦ be32Bit t atPos) n = be32UInt64 x atPos := by
  apply packBits_ext (fun t ht ↦ be32Bit_lt (by omega) ha) (fun _ h₁ _ h₂ ↦ be32Bit_inj (by omega) (by omega))
    (fun t ht ↦ be32Bit_lt ht ha) (fun _ h₁ _ h₂ ↦ be32Bit_inj h₁ h₂)
  intro j _
  constructor
  · rintro ⟨t, ht, hp, hb⟩; exact ⟨t, by omega, hp, hb⟩
  · rintro ⟨t, ht, hp, hb⟩
    have htn : t < n := by
      by_contra hge
      have hlt : x < 2 ^ t := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow hlt] at hb; cases hb
    exact ⟨t, htn, hp, hb⟩

/-- If `x < 2^n` and `n ≤ 64`, packing only the first `n` bits gives `be64UInt64 x`. -/
theorem be64UInt64_of_lt {x n : Nat} (hn : n ≤ 64) (hx : x < 2 ^ n) :
    packBits (fun t ↦ x.testBit t) be64Bit n = be64UInt64 x := by
  apply packBits_ext (fun t ht ↦ be64Bit_lt (by omega)) (fun _ h₁ _ h₂ ↦ be64Bit_inj (by omega) (by omega))
    (fun t ht ↦ be64Bit_lt ht) (fun _ h₁ _ h₂ ↦ be64Bit_inj h₁ h₂)
  intro j _
  constructor
  · rintro ⟨t, ht, hp, hb⟩; exact ⟨t, by omega, hp, hb⟩
  · rintro ⟨t, ht, hp, hb⟩
    have htn : t < n := by
      by_contra hge
      have hlt : x < 2 ^ t := lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
      rw [Nat.testBit_lt_two_pow hlt] at hb; cases hb
    exact ⟨t, htn, hp, hb⟩

theorem packBits_false (pos : Nat → Nat) (n : Nat) : packBits (fun _ ↦ false) pos n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [packBits, ih]

theorem be32UInt64_zero (atPos : Nat) : be32UInt64 0 atPos = 0 := by
  unfold be32UInt64
  have h : (fun t ↦ (0 : Nat).testBit t) = fun _ ↦ false := funext fun _ ↦ Nat.zero_testBit _
  rw [h, packBits_false]

theorem be32UInt64_small_0 {x : Nat} (hx : x < 256) :
    be32UInt64 x 0 = x.toUInt64 <<< 24 := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 64
  · rw [be32UInt64_testBit (by decide) hj, UInt64.toNat_shiftLeft,
      show (24 : UInt64).toNat % 64 = 24 from rfl,
      toNat_toUInt64_of_lt (by omega), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : x * 2 ^ 24 < 2 ^ 64), Nat.mul_comm x (2 ^ 24),
      Nat.testBit_two_pow_mul]
    by_cases h24 : 24 ≤ j
    · by_cases h32 : j < 32
      · simp only [show j / 32 = 0 by omega, ↓reduceIte, h24, decide_true, Bool.true_and]
        congr 1; omega
      · simp only [show j / 32 ≠ 0 by omega, ↓reduceIte, h24, decide_true, Bool.true_and]
        symm; exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ j - 24)))
    · simp only [show j / 32 = 0 by omega, ↓reduceIte, h24, decide_false, Bool.false_and]
      exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ 8 * (3 - j % 32 / 8) + j % 8)))
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (UInt64.toNat_lt _) (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (UInt64.toNat_lt _) (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem be32UInt64_small_1 {x : Nat} (hx : x < 256) :
    be32UInt64 x 1 = x.toUInt64 <<< 56 := by
  apply UInt64.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < 64
  · rw [be32UInt64_testBit (by decide) hj, UInt64.toNat_shiftLeft,
      show (56 : UInt64).toNat % 64 = 56 from rfl,
      toNat_toUInt64_of_lt (by omega), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : x * 2 ^ 56 < 2 ^ 64), Nat.mul_comm x (2 ^ 56),
      Nat.testBit_two_pow_mul]
    by_cases h56 : 56 ≤ j
    · simp only [show j / 32 = 1 by omega, ↓reduceIte, h56, decide_true, Bool.true_and]
      congr 1; omega
    · by_cases h32 : 32 ≤ j
      · simp only [show j / 32 = 1 by omega, ↓reduceIte, h56, decide_false, Bool.false_and]
        exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ 8 * (3 - j % 32 / 8) + j % 8)))
      · simp [show j / 32 ≠ 1 by omega, h56]
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (UInt64.toNat_lt _) (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (UInt64.toNat_lt _) (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem uint8_eq_of_testBit {a b : UInt8}
    (h : ∀ k < 8, a.toNat.testBit k = b.toNat.testBit k) : a = b := by
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 8
  · exact h k hk
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (UInt8.toNat_lt _) (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (UInt8.toNat_lt _) (Nat.pow_le_pow_right (by decide) (by omega)))]

private theorem wordBytes_getElem_testBit (w : UInt64) {i k : Nat} (hi : i < 8) (hk : k < 8) :
    ((wordBytes w)[i]'(by rw [wordBytes_length]; exact hi)).toNat.testBit k =
      w.toNat.testBit (8 * i + k) := by
  have hget : (wordBytes w)[i]'(by rw [wordBytes_length]; exact hi) = (w >>> (8 * i).toUInt64).toUInt8 := by
    simp [wordBytes]
  rw [hget, toNat_byte w i hi, Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and,
    Nat.testBit_div_two_pow, Nat.add_comm]

private theorem bigEndianBytes_getElem_testBit (m : Nat) (v : BitVec (8 * m)) {i k : Nat}
    (hi : i < m) (hk : k < 8) :
    ((Sphincs.bigEndianBytes m v)[i]'(by simp [Sphincs.bigEndianBytes, hi])).toNat.testBit k =
      v.toNat.testBit (8 * (m - 1 - i) + k) := by
  simp only [Sphincs.bigEndianBytes, List.getElem_ofFn, UInt8.toNat_ofBitVec,
    BitVec.extractLsb'_toNat, Nat.testBit_mod_two_pow, hk, decide_true, Bool.true_and,
    Nat.shiftRight_eq_div_pow, Nat.testBit_div_two_pow, Nat.add_comm]

theorem wordBytes_be32_pair (x y : Nat) :
    wordBytes (be32UInt64 x 0 ^^^ be32UInt64 y 1) =
      Sphincs.bigEndianBytes 4 (BitVec.ofNat 32 x) ++ Sphincs.bigEndianBytes 4 (BitVec.ofNat 32 y) := by
  apply List.ext_getElem (by simp [wordBytes_length, Sphincs.bigEndianBytes])
  intro i hi1 hi2
  rw [wordBytes_length] at hi1
  apply uint8_eq_of_testBit
  intro k hk
  rw [wordBytes_getElem_testBit _ hi1 hk, UInt64.toNat_xor, Nat.testBit_xor,
    be32UInt64_testBit (by decide) (by omega), be32UInt64_testBit (by decide) (by omega)]
  by_cases h4 : i < 4
  · rw [List.getElem_append_left (by simp [Sphincs.bigEndianBytes, h4]),
      bigEndianBytes_getElem_testBit 4 _ h4 hk]
    simp only [show (8 * i + k) / 32 = 0 by omega, ↓reduceIte, Nat.zero_ne_one, Bool.xor_false,
      BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, show 8 * (4 - 1 - i) + k < 32 by omega,
      decide_true, Bool.true_and]
    congr 1; omega
  · rw [List.getElem_append_right (by simp [Sphincs.bigEndianBytes]; omega)]
    have hlen : (Sphincs.bigEndianBytes 4 (BitVec.ofNat 32 x)).length = 4 := by
      simp [Sphincs.bigEndianBytes]
    simp only [hlen]
    rw [bigEndianBytes_getElem_testBit 4 _ (by omega) hk]
    simp only [show (8 * i + k) / 32 = 1 by omega, Nat.one_ne_zero, ↓reduceIte, Bool.false_xor,
      BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, show 8 * (4 - 1 - (i - 4)) + k < 32 by omega,
      decide_true, Bool.true_and]
    congr 1; omega

theorem wordBytes_be64 (x : Nat) :
    wordBytes (be64UInt64 x) = Sphincs.bigEndianBytes 8 (BitVec.ofNat 64 x) := by
  apply List.ext_getElem (by simp [wordBytes_length, Sphincs.bigEndianBytes])
  intro i hi1 hi2
  rw [wordBytes_length] at hi1
  apply uint8_eq_of_testBit
  intro k hk
  rw [wordBytes_getElem_testBit _ hi1 hk, be64UInt64_testBit (by omega),
    bigEndianBytes_getElem_testBit 8 _ hi1 hk, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow,
    decide_eq_true (by omega), Bool.true_and]
  congr 1; omega

/-- **Master address lemma**: every `Sphincs.makeAddress` is four 64-bit lanes. -/
theorem sphincs_address_toBytes (layer tree : Nat) (t : Sphincs.AddressType)
    (kp cH hI : Nat) :
    (Sphincs.makeAddress layer tree t kp cH hI).toBytes =
      wordsBytes [be32UInt64 layer 0, be64UInt64 tree,
        be32UInt64 t.word 0 ^^^ be32UInt64 kp 1,
        be32UInt64 cH 0 ^^^ be32UInt64 hI 1] := by
  simp only [Sphincs.makeAddress, Sphincs.Address.toBytes, wordsBytes, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]
  have h0 : be32UInt64 layer 0 = be32UInt64 layer 0 ^^^ be32UInt64 0 1 := by
    rw [be32UInt64_zero, UInt64.xor_zero]
  rw [h0, wordBytes_be32_pair, wordBytes_be64, wordBytes_be32_pair, wordBytes_be32_pair]
  simp only [List.append_assoc]
  rfl

/-! ## Addressed hashes and non-8-aligned one-block hashes -/

theorem addressedHash_lanes {pp : UInt64 × UInt64} {addr : Sphincs.Address} {payload : HashInput}
    {a0 a1 a2 a3 : UInt64} {ws : List UInt64}
    (ha : addr.toBytes = wordsBytes [a0, a1, a2, a3]) (hp : payload = wordsBytes ws) :
    Sphincs.Verification.addressedHash (m := Id) keccakF1600 (digW pp) addr payload =
      digW (h16 ([pp.1, pp.2, a0, a1, a2, a3] ++ ws)) := by
  have hin : Sphincs.addressedHashInput (digW pp) addr payload =
      wordsBytes ([pp.1, pp.2, a0, a1, a2, a3] ++ ws) := by
    simp only [Sphincs.addressedHashInput, hasherInput, littleEndianBytes_digW, ha, hp,
      ← wordsBytes_append, List.cons_append, List.nil_append]
  show truncateHash (keccakHash (m := Id) keccakF1600 (Sphincs.addressedHashInput (digW pp) addr payload)) = _
  rw [truncateHash_keccakHash, hin, keccak256_wordsBytes, h16, digestOf_get0, digestOf_get1]

/-- One-block Keccak-256 of `8 * ws.length + 4` bytes (`ws.length ≤ 15`), matching the circuit's
lane layout (`u ^^^ (1 <<< 32)` at lane `ws.length` and `PAD_LAST` at lane `16`). -/
theorem keccak256_words_plus_u32 {ws : List UInt64} (hlen : ws.length ≤ 15) {u : UInt64}
    (hu : u.toNat < 2 ^ 32) :
    keccak256 (wordsBytes ws ++ (wordBytes u).take 4) =
      digestOf (keccakF1600 (Vector.ofFn fun l : Fin 25 ↦
        if l.val < ws.length then ws.getD l.val 0
        else if l.val = ws.length then u ^^^ ((1 : UInt64) <<< 32)
        else if l.val = 16 then PAD_LAST
        else 0)) := by
  let padded : List UInt64 := (List.range 17).map fun l ↦
    if l < ws.length then ws.getD l 0
    else if l = ws.length then u ^^^ ((1 : UInt64) <<< 32)
    else if l = 16 then PAD_LAST
    else 0
  have hlenB : (wordsBytes ws ++ (wordBytes u).take 4).length = 8 * ws.length + 4 := by
    rw [List.length_append, length_wordsBytes, List.length_take, wordBytes_length]; omega
  have hpadEq : padBlock (wordsBytes ws ++ (wordBytes u).take 4) = wordsBytes padded := by
    apply List.ext_getElem (by
      rw [length_wordsBytes, List.length_map, List.length_range]
      simp only [padBlock, rate, List.length_modify, List.length_append, List.length_replicate, hlenB]
      omega)
    intro j hj1 hj2
    have hj136 : j < 136 := by
      rw [length_wordsBytes, List.length_map, List.length_range] at hj2; omega
    obtain ⟨q, k, hk, rfl⟩ : ∃ q k, k < 8 ∧ j = 8 * q + k := ⟨j / 8, j % 8, by omega, by omega⟩
    rw [getElem_wordsBytes _ _ hj2]
    have hq17 : q < 17 := by omega
    have hpq : padded[(8 * q + k) / 8]'(by simp [padded]; omega) =
        if q < ws.length then ws.getD q 0
        else if q = ws.length then u ^^^ ((1 : UInt64) <<< 32)
        else if q = 16 then PAD_LAST
        else 0 := by
      simp [padded, show (8 * q + k) / 8 = q by omega]
    rw [hpq, show (8 * q + k) % 8 = k by omega]
    -- Evaluate LHS `padBlock` at byte `8 * q + k`
    simp only [padBlock, rate, padFirst, padLast, hlenB]
    rw [List.getElem_modify, List.getElem_modify]
    have hbase : ((wordsBytes ws ++ (wordBytes u).take 4) ++ List.replicate (136 - (8 * ws.length + 4)) 0)[8 * q + k]'(by
        rw [List.length_append, hlenB, List.length_replicate]; omega) =
        if q < ws.length then (ws.getD q 0 >>> (8 * k).toUInt64).toUInt8
        else if q = ws.length ∧ k < 4 then (u >>> (8 * k).toUInt64).toUInt8
        else 0 := by
      by_cases h1 : q < ws.length
      · rw [List.getElem_append_left (by rw [hlenB]; omega),
          List.getElem_append_left (by rw [length_wordsBytes]; omega),
          getElem_wordsBytes _ _ (by rw [length_wordsBytes]; omega)]
        simp [h1, show (8 * q + k) / 8 = q by omega, show (8 * q + k) % 8 = k by omega,
          List.getD_eq_getElem?_getD]
      · by_cases h2 : q = ws.length ∧ k < 4
        · rw [List.getElem_append_left (by rw [hlenB]; omega),
            List.getElem_append_right (by rw [length_wordsBytes]; omega),
            List.getElem_take]
          simp only [↓reduceIte, h2, and_self, length_wordsBytes]
          simp [wordBytes, show 8 * ws.length + k - 8 * ws.length = k by omega]
        · rw [List.getElem_append_right (by rw [hlenB]; omega), List.getElem_replicate]
          simp [h1, h2]
    rw [hbase]
    have hu_hi : ∀ k' < 8, 4 ≤ k' → (u >>> (8 * k').toUInt64).toUInt8 = 0 := by
      intro k' hk' h4
      apply UInt8.toNat_inj.mp
      rw [toNat_byte u k' hk', UInt8.toNat_zero,
        Nat.div_eq_of_lt (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega))), Nat.zero_mod]
    have hbit32 : ∀ k' < 8, (((1 : UInt64) <<< 32) >>> (8 * k').toUInt64).toUInt8 =
        if k' = 4 then 1 else 0 := by
      intro k' hk'; interval_cases k' <;> rfl
    have hpadL : ∀ k' < 8, (PAD_LAST >>> (8 * k').toUInt64).toUInt8 =
        if k' = 7 then 0x80 else 0 := by
      intro k' hk'; interval_cases k' <;> rfl
    by_cases h1 : q < ws.length
    · simp only [h1, ↓reduceIte, show 135 ≠ 8 * q + k by omega,
        show 8 * ws.length + 4 ≠ 8 * q + k by omega]
    · by_cases h2 : q = ws.length
      · subst h2
        simp only [h1, ↓reduceIte, true_and, show 135 ≠ 8 * ws.length + k by omega,
          UInt64.shiftRight_xor, UInt64.toUInt8_xor, hbit32 k hk]
        by_cases hk4 : k < 4
        · simp [hk4, show 4 ≠ k by omega, show k ≠ 4 by omega]
        · by_cases hkeq : k = 4
          · subst hkeq
            have h4 := hu_hi 4 (by decide) (by decide)
            rw [show (8 * 4 : Nat).toUInt64 = 32 from rfl] at h4
            simp [h4]
          · have hk' := hu_hi k hk (by omega)
            rw [show (8 * k).toUInt64 = 8 * UInt64.ofNat k by simp [Nat.toUInt64_eq]] at hk'
            simp [hk4, hkeq, show 4 ≠ k by omega, hk']
      · by_cases h3 : q = 16
        · subst h3
          simp only [h1, h2, ↓reduceIte, false_and, show 8 * ws.length + 4 ≠ 8 * 16 + k by omega,
            hpadL k hk]
          by_cases hk7 : k = 7
          · subst hk7; simp
          · simp [show 135 ≠ 8 * 16 + k by omega, hk7]
        · simp [h1, h2, h3, show 135 ≠ 8 * q + k by omega,
            show 8 * ws.length + 4 ≠ 8 * q + k by omega, UInt64.zero_shiftRight]
  have hdiv : (wordsBytes ws ++ (wordBytes u).take 4).length / rate = 0 := by
    rw [hlenB, rate]; omega
  rw [keccak256_eq, hdiv, absorbWith_zero, hpadEq, absorbLanes]
  apply congrArg digestOf
  apply congrArg keccakF1600
  ext l hl
  have h0 : LeanVM.Semantics.Keccak.lane (Vector.replicate 25 0) l = 0 := by
    simp [LeanVM.Semantics.Keccak.lane, hl]
  simp only [Vector.getElem_ofFn, h0, UInt64.zero_xor, littleEndianLane_wordsBytes]
  by_cases hl17 : l < 17
  · simp only [hl17, ↓reduceIte, padded, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hl17, Option.map_some, Option.getD_some]
  · simp [hl17, show ¬ l < ws.length by omega, show l ≠ ws.length by omega, show l ≠ 16 by omega]

private theorem add_two_pow_mul_lt {a b m n : Nat} (ha : a < 2 ^ m) (hb : b < 2 ^ n) :
    a + 2 ^ m * b < 2 ^ (m + n) := by
  calc a + 2 ^ m * b < 2 ^ m + 2 ^ m * b := Nat.add_lt_add_right ha _
    _ = 2 ^ m * (b + 1) := by ring
    _ ≤ 2 ^ m * 2 ^ n := Nat.mul_le_mul_left _ hb
    _ = 2 ^ (m + n) := (pow_add 2 m n).symm

/-- Reverse the 4 low bytes of `u` into a big-endian `BitVec 32` counter so
`Sphincs.bigEndianBytes 4 (bswap32 u) = (wordBytes u).take 4`. -/
def bswap32 (u : UInt64) : Sphincs.EncodingCounter :=
  BitVec.ofNat 32 (be32UInt64 u.toNat 0).toNat

theorem bigEndianBytes_bswap32 (u : UInt64) :
    Sphincs.bigEndianBytes 4 (bswap32 u) = (wordBytes u).take 4 := by
  apply List.ext_getElem (by simp [Sphincs.bigEndianBytes, wordBytes_length])
  intro i hi1 hi2
  simp only [Sphincs.bigEndianBytes, List.length_ofFn] at hi1
  apply uint8_eq_of_testBit
  intro k hk
  rw [List.getElem_take, wordBytes_getElem_testBit u (by omega) hk,
    bigEndianBytes_getElem_testBit 4 (bswap32 u) hi1 hk, bswap32, BitVec.toNat_ofNat,
    Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and,
    be32UInt64_testBit (by decide) (by omega), ite_eq_left (by omega)]
  congr 1; omega

theorem bigEndianBytes_small_eq_take4 {i : Nat} (hi : i < 256) :
    Sphincs.bigEndianBytes 4 (BitVec.ofNat 32 i) = (wordBytes (i.toUInt64 <<< 24)).take 4 := by
  have h := wordBytes_be32_pair i 0
  rw [be32UInt64_zero, UInt64.xor_zero, be32UInt64_small_0 hi] at h
  have ht := congrArg (List.take 4) h.symm
  rw [List.take_append_of_le_length (by simp [Sphincs.bigEndianBytes]),
    List.take_of_length_le (by simp [Sphincs.bigEndianBytes])] at ht
  exact ht

/-! ## `H_msg` message digest bits ↔ `digestForsLeaves` and `digestIndex` -/

/-- The 4-lane `Digest256` as a 256-bit `HashOutput`. -/
def digest256ToHashOutput (d : Digest256) : HashOutput :=
  BitVec.ofNat 256 (d[0].toNat + 2 ^ 64 * d[1].toNat + 2 ^ 128 * d[2].toNat + 2 ^ 192 * d[3].toNat)

theorem keccakHash_eq_digest256ToHashOutput (bs : HashInput) :
    keccakHash (m := Id) keccakF1600 bs = digest256ToHashOutput (keccak256 bs) := by
  show BitVec.ofNat 256
    ((LeanVM.Protocol.KeccakHash.digestBytes (keccak256 bs)).foldr
      (fun b acc ↦ b.toNat + 256 * acc) 0) = _
  generalize keccak256 bs = d
  have e : d.toList = [d[0], d[1], d[2], d[3]] := by
    refine List.ext_getElem (by simp) fun i h _ ↦ ?_
    simp only [Vector.length_toList] at h
    interval_cases i <;> simp
  rw [digestBytes_eq, e, foldr_wordsBytes]
  simp only [digest256ToHashOutput, wordsNat, List.foldr_cons, List.foldr_nil, mul_zero, add_zero]
  have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
  have h192 : (2 : Nat) ^ 192 = 2 ^ 64 * (2 ^ 64 * 2 ^ 64) := by rw [← pow_add, ← pow_add]
  congr 1
  rw [h128, h192]
  generalize (2 : Nat) ^ 64 = P
  ring

private theorem testBit_eq_mod_two (x j : Nat) : x.testBit j = (x / 2 ^ j % 2 != 0) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]

private theorem testBit_add_two_pow_mul_lo {a b n j : Nat} (_ha : a < 2 ^ n) (hj : j < n) :
    (a + 2 ^ n * b).testBit j = a.testBit j := by
  rw [testBit_eq_mod_two, testBit_eq_mod_two,
    show 2 ^ n = 2 ^ j * 2 ^ (n - j) by rw [← pow_add, Nat.add_sub_cancel' (by omega)],
    mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos j),
    show 2 ^ (n - j) = 2 * 2 ^ (n - j - 1) by rw [← pow_succ', show n - j - 1 + 1 = n - j by omega],
    mul_assoc, Nat.add_mul_mod_self_left]

private theorem testBit_add_two_pow_mul_hi {a b n j : Nat} (ha : a < 2 ^ n) (hj : n ≤ j) :
    (a + 2 ^ n * b).testBit j = b.testBit (j - n) := by
  rw [testBit_eq_mod_two, testBit_eq_mod_two]
  conv_lhs => rw [show j = n + (j - n) by omega]
  rw [pow_add, ← Nat.div_div_eq_div_mul,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos n), Nat.div_eq_of_lt ha, zero_add]

private theorem digest256ToHashOutput_testBit (d : Digest256) {k : Nat} (hk : k < 256) :
    (digest256ToHashOutput d).toNat.testBit k =
      (if k < 64 then d[0].toNat.testBit k
       else if k < 128 then d[1].toNat.testBit (k - 64)
       else if k < 192 then d[2].toNat.testBit (k - 128)
       else d[3].toNat.testBit (k - 192)) := by
  have h0 : d[0].toNat < 2 ^ 64 := d[0].toNat_lt
  have h1 : d[1].toNat < 2 ^ 64 := d[1].toNat_lt
  have h2 : d[2].toNat < 2 ^ 64 := d[2].toNat_lt
  have h3 : d[3].toNat < 2 ^ 64 := d[3].toNat_lt
  have h01 : d[0].toNat + 2 ^ 64 * d[1].toNat < 2 ^ 128 := add_two_pow_mul_lt h0 h1
  have h012 : d[0].toNat + 2 ^ 64 * d[1].toNat + 2 ^ 128 * d[2].toNat < 2 ^ 192 :=
    add_two_pow_mul_lt h01 h2
  have hlt : d[0].toNat + 2 ^ 64 * d[1].toNat + 2 ^ 128 * d[2].toNat + 2 ^ 192 * d[3].toNat < 2 ^ 256 :=
    add_two_pow_mul_lt h012 h3
  rw [digest256ToHashOutput, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  have h128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by rw [← pow_add]
  have h192 : (2 : Nat) ^ 192 = 2 ^ 64 * 2 ^ 128 := by rw [← pow_add]
  by_cases h64 : k < 64
  · simp only [h64, ↓reduceIte]
    have hrew : d[0].toNat + 2 ^ 64 * d[1].toNat + 2 ^ 128 * d[2].toNat + 2 ^ 192 * d[3].toNat =
        d[0].toNat + 2 ^ 64 * (d[1].toNat + 2 ^ 64 * d[2].toNat + 2 ^ 128 * d[3].toNat) := by
      rw [h192, h128]; generalize (2 : Nat) ^ 64 = P; ring
    rw [hrew, testBit_add_two_pow_mul_lo h0 h64]
  · by_cases h128' : k < 128
    · simp only [h64, h128', ↓reduceIte]
      have hrew : d[0].toNat + 2 ^ 64 * d[1].toNat + 2 ^ 128 * d[2].toNat + 2 ^ 192 * d[3].toNat =
          d[0].toNat + 2 ^ 64 * (d[1].toNat + 2 ^ 64 * (d[2].toNat + 2 ^ 64 * d[3].toNat)) := by
        rw [h192, h128]; generalize (2 : Nat) ^ 64 = P; ring
      rw [hrew, testBit_add_two_pow_mul_hi h0 (by omega), testBit_add_two_pow_mul_lo h1 (by omega)]
    · by_cases h192' : k < 192
      · simp only [h64, h128', h192', ↓reduceIte]
        have hrew : d[0].toNat + 2 ^ 64 * d[1].toNat + 2 ^ 128 * d[2].toNat + 2 ^ 192 * d[3].toNat =
            (d[0].toNat + 2 ^ 64 * d[1].toNat) + 2 ^ 128 * (d[2].toNat + 2 ^ 64 * d[3].toNat) := by
          rw [h192, h128]; generalize (2 : Nat) ^ 64 = P; ring
        rw [hrew, testBit_add_two_pow_mul_hi h01 (by omega), testBit_add_two_pow_mul_lo h2 (by omega)]
      · simp only [h64, h128', h192', ↓reduceIte]
        rw [testBit_add_two_pow_mul_hi h012 (by omega)]

private theorem truncateMessageDigest_testBit (d0 d1 : Digest256) {k : Nat} (hk : k < 272) :
    (Sphincs.truncateMessageDigest fun call ↦
      if call.val = 0 then digest256ToHashOutput d0 else digest256ToHashOutput d1).toNat.testBit k =
    if k < 256 then (digest256ToHashOutput d0).toNat.testBit k
    else d1[0].toNat.testBit (k - 256) := by
  simp only [Sphincs.truncateMessageDigest, Sphincs.digestValue, Sphincs.digestByteCount,
    BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, show k < 8 * 34 by omega, decide_true, Bool.true_and]
  have hsum : ∑ call : Sphincs.DigestCall,
      (if call.val = 0 then digest256ToHashOutput d0 else digest256ToHashOutput d1).toNat * 2 ^ (256 * call.val) =
      (digest256ToHashOutput d0).toNat + 2 ^ 256 * (digest256ToHashOutput d1).toNat := by
    change ∑ call : Fin 2, _ = _
    rw [Fin.sum_univ_two]; simp [mul_comm]
  rw [hsum]
  have hlt0 : (digest256ToHashOutput d0).toNat < 2 ^ 256 := BitVec.isLt _
  by_cases h256 : k < 256
  · simp only [h256, ↓reduceIte]
    exact testBit_add_two_pow_mul_lo hlt0 h256
  · simp only [h256, ↓reduceIte]
    rw [testBit_add_two_pow_mul_hi hlt0 (by omega),
      digest256ToHashOutput_testBit d1 (by omega), ite_eq_left (by omega)]

private theorem messageDigestBit_eq_testBit (digest : Sphincs.MessageDigest) {p : Nat} (hp : p < 272) :
    decide (Sphincs.messageDigestBit digest p = 1) =
      digest.toNat.testBit (8 * (p / 8) + 7 - p % 8) := by
  simp only [Sphincs.messageDigestBit, Sphincs.messageDigestByte, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]
  have h1 : (digest.toNat / 2 ^ (8 * (p / 8)) % 2 ^ 8) / 2 ^ (7 - p % 8) % 2 =
      digest.toNat / 2 ^ (8 * (p / 8) + (7 - p % 8)) % 2 := by
    rw [show (2 ^ 8 : Nat) = 2 ^ (7 - p % 8) * 2 ^ (p % 8 + 1) by
        rw [← pow_add]; congr 1; omega,
      Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_add,
      Nat.mod_mod_of_dvd _ (dvd_trans (by decide : 2 ∣ 2 ^ 1) (pow_dvd_pow 2 (by omega : 1 ≤ p % 8 + 1)))]
  rw [h1, show 8 * (p / 8) + (7 - p % 8) = 8 * (p / 8) + 7 - p % 8 by omega, testBit_eq_mod_two]
  have hmod : digest.toNat / 2 ^ (8 * (p / 8) + 7 - p % 8) % 2 < 2 := Nat.mod_lt _ (by decide)
  interval_cases (digest.toNat / 2 ^ (8 * (p / 8) + 7 - p % 8) % 2) <;> rfl

/-- Fold of `n` MSB-first bits (`b 0, ..., b (n - 1)`) equals a number `< 2^n` whose bit `j` is `b (n - 1 - j)`. -/
private theorem foldl_bits_lt {b : Nat → Nat} (hb : ∀ j, b j < 2) (n : Nat) :
    (List.range n).foldl (fun acc j ↦ 2 * acc + b j) 0 < 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pow_succ']
    have := hb n; omega

private theorem foldl_bits_testBit {b : Nat → Nat} (hb : ∀ j, b j < 2) (n : Nat) :
    ∀ j < n, ((List.range n).foldl (fun acc k ↦ 2 * acc + b k) 0).testBit j = decide (b (n - 1 - j) = 1) := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    set acc := (List.range n).foldl (fun acc k ↦ 2 * acc + b k) 0
    cases j with
    | zero =>
      simp only [Nat.sub_zero, Nat.add_sub_cancel, Nat.testBit_zero]
      have hbn := hb n
      rw [Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hbn]
    | succ j =>
      rw [Nat.testBit_succ, Nat.mul_add_div (by decide : 0 < 2),
        Nat.div_eq_of_lt (hb n), add_zero, ih j (by omega)]
      congr 3; omega

theorem digestIndex_testBit (digest : Sphincs.MessageDigest) {t : Nat} (ht : t < 26) :
    (Sphincs.digestIndex digest).val.testBit t =
      if t < 8 then digest.toNat.testBit (8 * 33 + t)
      else if t < 16 then digest.toNat.testBit (8 * 32 + (t - 8))
      else if t < 24 then digest.toNat.testBit (8 * 31 + (t - 16))
      else digest.toNat.testBit (8 * 30 + (t - 24)) := by
  have hb30 : Sphincs.messageDigestByte digest 30 < 2 ^ 8 := BitVec.isLt _
  have hb31 : Sphincs.messageDigestByte digest 31 < 2 ^ 8 := BitVec.isLt _
  have hb32 : Sphincs.messageDigestByte digest 32 < 2 ^ 8 := BitVec.isLt _
  have hb33 : Sphincs.messageDigestByte digest 33 < 2 ^ 8 := BitVec.isLt _
  have hbyte_tb : ∀ b < 34, ∀ j < 8,
      (Sphincs.messageDigestByte digest b).testBit j = digest.toNat.testBit (8 * b + j) := by
    intro b _ j hj
    simp only [Sphincs.messageDigestByte, BitVec.extractLsb'_toNat, Nat.testBit_mod_two_pow,
      hj, decide_true, Bool.true_and, Nat.shiftRight_eq_div_pow, Nat.testBit_div_two_pow, Nat.add_comm]
  have hidx_val : (Sphincs.digestIndex digest).val =
      Sphincs.messageDigestByte digest 33 +
      2 ^ 8 * Sphincs.messageDigestByte digest 32 +
      2 ^ 16 * Sphincs.messageDigestByte digest 31 +
      2 ^ 24 * (Sphincs.messageDigestByte digest 30 % 4) := by
    simp only [Sphincs.digestIndex, Sphincs.messageDigestBigEndian,
      Sphincs.forsMessageByteCount, Sphincs.treeIndexByteCount, Sphincs.leafIndexByteCount,
      show List.range 3 = [0, 1, 2] from rfl, show List.range 1 = [0] from rfl,
      List.foldl_cons, List.foldl_nil, mul_zero, zero_add, Nat.add_zero, Nat.reduceAdd]
    rw [Nat.mod_eq_of_lt hb33]
    have hmod18 : (256 * (256 * Sphincs.messageDigestByte digest 30 +
        Sphincs.messageDigestByte digest 31) + Sphincs.messageDigestByte digest 32) % 2 ^ 18 =
        Sphincs.messageDigestByte digest 32 + 2 ^ 8 * Sphincs.messageDigestByte digest 31 +
        2 ^ 16 * (Sphincs.messageDigestByte digest 30 % 4) := by
      have hlt18 : Sphincs.messageDigestByte digest 32 + 2 ^ 8 * Sphincs.messageDigestByte digest 31 +
          2 ^ 16 * (Sphincs.messageDigestByte digest 30 % 4) < 2 ^ 18 := by
        have h16 : Sphincs.messageDigestByte digest 32 + 2 ^ 8 * Sphincs.messageDigestByte digest 31 < 2 ^ 16 :=
          add_two_pow_mul_lt hb32 hb31
        exact add_two_pow_mul_lt h16 (Nat.mod_lt _ (by decide : 0 < 2 ^ 2))
      have hsplit : 256 * (256 * Sphincs.messageDigestByte digest 30 +
          Sphincs.messageDigestByte digest 31) + Sphincs.messageDigestByte digest 32 =
          (Sphincs.messageDigestByte digest 32 + 2 ^ 8 * Sphincs.messageDigestByte digest 31 +
          2 ^ 16 * (Sphincs.messageDigestByte digest 30 % 4)) +
          2 ^ 18 * (Sphincs.messageDigestByte digest 30 / 4) := by
        have hdm := (Nat.div_add_mod (Sphincs.messageDigestByte digest 30) 4).symm
        calc 256 * (256 * Sphincs.messageDigestByte digest 30 +
              Sphincs.messageDigestByte digest 31) + Sphincs.messageDigestByte digest 32
            = 256 * (256 * (4 * (Sphincs.messageDigestByte digest 30 / 4) +
              Sphincs.messageDigestByte digest 30 % 4) +
              Sphincs.messageDigestByte digest 31) + Sphincs.messageDigestByte digest 32 := by rw [← hdm]
          _ = _ := by ring
      rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt18]
    rw [hmod18]; ring
  have h16_lt : Sphincs.messageDigestByte digest 33 + 2 ^ 8 * Sphincs.messageDigestByte digest 32 < 2 ^ 16 :=
    add_two_pow_mul_lt hb33 hb32
  have h24_lt : Sphincs.messageDigestByte digest 33 + 2 ^ 8 * Sphincs.messageDigestByte digest 32 +
      2 ^ 16 * Sphincs.messageDigestByte digest 31 < 2 ^ 24 :=
    add_two_pow_mul_lt h16_lt hb31
  rw [hidx_val]
  by_cases h8 : t < 8
  · simp only [h8, ↓reduceIte]
    have hrew : Sphincs.messageDigestByte digest 33 + 2 ^ 8 * Sphincs.messageDigestByte digest 32 +
        2 ^ 16 * Sphincs.messageDigestByte digest 31 + 2 ^ 24 * (Sphincs.messageDigestByte digest 30 % 4) =
        Sphincs.messageDigestByte digest 33 + 2 ^ 8 * (Sphincs.messageDigestByte digest 32 +
        2 ^ 8 * Sphincs.messageDigestByte digest 31 + 2 ^ 16 * (Sphincs.messageDigestByte digest 30 % 4)) := by ring
    rw [hrew, testBit_add_two_pow_mul_lo hb33 h8, hbyte_tb 33 (by decide) t h8]
  · by_cases h16 : t < 16
    · simp only [h8, h16, ↓reduceIte]
      have hrew : Sphincs.messageDigestByte digest 33 + 2 ^ 8 * Sphincs.messageDigestByte digest 32 +
          2 ^ 16 * Sphincs.messageDigestByte digest 31 + 2 ^ 24 * (Sphincs.messageDigestByte digest 30 % 4) =
          Sphincs.messageDigestByte digest 33 + 2 ^ 8 * (Sphincs.messageDigestByte digest 32 +
          2 ^ 8 * (Sphincs.messageDigestByte digest 31 + 2 ^ 8 * (Sphincs.messageDigestByte digest 30 % 4))) := by ring
      rw [hrew, testBit_add_two_pow_mul_hi hb33 (by omega), testBit_add_two_pow_mul_lo hb32 (by omega),
        hbyte_tb 32 (by decide) (t - 8) (by omega)]
    · by_cases h24 : t < 24
      · simp only [h8, h16, h24, ↓reduceIte]
        have hrew : Sphincs.messageDigestByte digest 33 + 2 ^ 8 * Sphincs.messageDigestByte digest 32 +
            2 ^ 16 * Sphincs.messageDigestByte digest 31 + 2 ^ 24 * (Sphincs.messageDigestByte digest 30 % 4) =
            (Sphincs.messageDigestByte digest 33 + 2 ^ 8 * Sphincs.messageDigestByte digest 32) +
            2 ^ 16 * (Sphincs.messageDigestByte digest 31 + 2 ^ 8 * (Sphincs.messageDigestByte digest 30 % 4)) := by ring
        rw [hrew, testBit_add_two_pow_mul_hi h16_lt (by omega), testBit_add_two_pow_mul_lo hb31 (by omega),
          hbyte_tb 31 (by decide) (t - 16) (by omega)]
      · simp only [h8, h16, h24, ↓reduceIte]
        rw [testBit_add_two_pow_mul_hi h24_lt (by omega), show (4 : Nat) = 2 ^ 2 from rfl,
          Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and,
          hbyte_tb 30 (by decide) (t - 24) (by omega)]

theorem sigDigestBit_spec {r : Row} (hr : SphincsSigRow r) {d0 d1 : Digest256}
    (hl : ∀ l (hl4 : l < 4), sigDigestLane r l = word d0[l])
    (hh : sigHighLane r = word d1[0]) :
    let digest := Sphincs.truncateMessageDigest fun call ↦
      if call.val = 0 then digest256ToHashOutput d0 else digest256ToHashOutput d1
    (∀ p < 272, sigDigestBit r p = if decide (Sphincs.messageDigestBit digest p = 1) then 1 else 0) ∧
    (∀ t < 26, sigIndexBit r t = if (Sphincs.digestIndex digest).val.testBit t then 1 else 0) := by
  have hbits : ∀ l (hl4 : l < 4), ∀ b < 64, kBool (r (10 + 64 * l + b)) = d0[l].toNat.testBit b := by
    intro l hl4
    have hsp := hl l hl4
    rw [sigDigestLane, spreadK_eq_packBits (b := fun b ↦ kBool (r (10 + 64 * l + b)))
      (fun b hb ↦ by
        rw [Nat.add_assoc]
        exact kBool_spec (hr.bits_bool (64 * l + b) (by omega)))] at hsp
    exact packBits_id_eq_word le_rfl hsp
  have hhigh : ∀ b < 64, kBool (r (266 + b)) = d1[0].toNat.testBit b := by
    have hsp := hh
    rw [sigHighLane, spreadK_eq_packBits (b := fun b ↦ kBool (r (266 + b)))
      (fun b hb ↦ kBool_spec (hr.highBits_bool b hb))] at hsp
    exact packBits_id_eq_word le_rfl hsp
  dsimp only
  set digest := Sphincs.truncateMessageDigest fun call ↦
    if call.val = 0 then digest256ToHashOutput d0 else digest256ToHashOutput d1
  have hdig_tb : ∀ k < 272, digest.toNat.testBit k =
      if k < 256 then kBool (r (10 + k)) else kBool (r (266 + (k - 256))) := by
    intro k hk
    rw [truncateMessageDigest_testBit d0 d1 hk]
    by_cases h256 : k < 256
    · simp only [h256, ↓reduceIte, digest256ToHashOutput_testBit d0 h256]
      by_cases h64 : k < 64
      · simp only [h64, ↓reduceIte]; rw [← hbits 0 (by decide) k h64]
      · by_cases h128 : k < 128
        · simp only [h64, h128, ↓reduceIte]
          rw [← hbits 1 (by decide) (k - 64) (by omega), show 10 + 64 * 1 + (k - 64) = 10 + k by omega]
        · by_cases h192 : k < 192
          · simp only [h64, h128, h192, ↓reduceIte]
            rw [← hbits 2 (by decide) (k - 128) (by omega), show 10 + 64 * 2 + (k - 128) = 10 + k by omega]
          · simp only [h64, h128, h192, ↓reduceIte]
            rw [← hbits 3 (by decide) (k - 192) (by omega), show 10 + 64 * 3 + (k - 192) = 10 + k by omega]
    · simp only [h256, ↓reduceIte]
      rw [← hhigh (k - 256) (by omega)]
  constructor
  · intro p hp
    rw [messageDigestBit_eq_testBit digest hp, hdig_tb (8 * (p / 8) + 7 - p % 8) (by omega)]
    unfold sigDigestBit
    by_cases hp256 : p < 256
    · have hlt : 8 * (p / 8) + 7 - p % 8 < 256 := by omega
      simp only [hp256, hlt, ↓reduceIte]
      exact kBool_spec (hr.bits_bool _ hlt)
    · have hge : ¬ 8 * (p / 8) + 7 - p % 8 < 256 := by omega
      simp only [hp256, hge, ↓reduceIte]
      rw [show 8 * (p / 8) + 7 - p % 8 - 256 = 8 * (p / 8 - 32) + 7 - p % 8 by omega]
      exact kBool_spec (hr.highBits_bool _ (by omega))
  · intro t ht
    rw [digestIndex_testBit digest ht]
    unfold sigIndexBit
    by_cases h8 : t < 8
    · simp only [h8, ↓reduceIte]
      rw [hdig_tb (8 * 33 + t) (by omega), ite_eq_right (show ¬ 8 * 33 + t < 256 by omega),
        show 8 * 33 + t - 256 = 8 + t by omega]
      exact kBool_spec (hr.highBits_bool (8 + t) (by omega))
    · by_cases h16 : t < 16
      · simp only [h8, h16, ↓reduceIte]
        rw [hdig_tb (8 * 32 + (t - 8)) (by omega), ite_eq_right (show ¬ 8 * 32 + (t - 8) < 256 by omega),
          show 8 * 32 + (t - 8) - 256 = t - 8 by omega]
        exact kBool_spec (hr.highBits_bool (t - 8) (by omega))
      · by_cases h24 : t < 24
        · simp only [h8, h16, h24, ↓reduceIte]
          rw [hdig_tb (8 * 31 + (t - 16)) (by omega), ite_eq_left (show 8 * 31 + (t - 16) < 256 by omega),
            show 10 + (8 * 31 + (t - 16)) = 10 + (3 * 64 + 56 + t - 16) by omega]
          exact kBool_spec (hr.bits_bool (3 * 64 + 56 + t - 16) (by omega))
        · simp only [h8, h16, h24, ↓reduceIte]
          rw [hdig_tb (8 * 30 + (t - 24)) (by omega), ite_eq_left (show 8 * 30 + (t - 24) < 256 by omega),
            show 10 + (8 * 30 + (t - 24)) = 10 + (3 * 64 + 48 + t - 24) by omega]
          exact kBool_spec (hr.bits_bool (3 * 64 + 48 + t - 24) (by omega))

theorem digestForsLeaves_testBit (digest : Sphincs.MessageDigest) (tree : Sphincs.ForsTreeIndex)
    {j : Nat} (hj : j < 10) :
    (Sphincs.digestForsLeaves digest tree).val.testBit j =
      decide (Sphincs.messageDigestBit digest (10 * tree.val + 9 - j) = 1) := by
  have hb : ∀ k, Sphincs.messageDigestBit digest (10 * tree.val + k) < 2 :=
    fun _ ↦ Nat.mod_lt _ (by decide)
  simp only [Sphincs.digestForsLeaves, Sphincs.forsLeafOfNat, Sphincs.forsTreeHeight]
  rw [Nat.mod_eq_of_lt (foldl_bits_lt hb 10), foldl_bits_testBit hb 10 j hj]
  congr 3; omega

/-! ## Address lane corollaries for `sig`, `fors`, and `layer` -/

theorem sigTreeLane_eq {r : Row} {idx : Sphincs.Index}
    (hidx : ∀ t < 26, sigIndexBit r t = if idx.val.testBit t then 1 else 0)
    (l : Sphincs.Layer) :
    sigTreeLane r l.val = word (be64UInt64 (Sphincs.treeOfIndex l idx).val) := by
  have hmid : layerMid l.val = Sphincs.bitsBelowLayer l + Sphincs.layerHeight l := by
    fin_cases l <;> rfl
  have hlt : (Sphincs.treeOfIndex l idx).val < 2 ^ (H - layerMid l.val) := by
    have hle : idx.val < 2 ^ 26 := idx.isLt
    simp only [Sphincs.treeOfIndex, ← hmid]
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add,
      show H - layerMid l.val + layerMid l.val = 26 by unfold H layerMid; fin_cases l <;> decide]
    exact hle
  rw [sigTreeLane, spreadK_eq_packBits (b := fun t ↦ (Sphincs.treeOfIndex l idx).val.testBit t)]
  · rw [be64UInt64_of_lt (by unfold H layerMid; fin_cases l <;> decide) hlt]
  · intro t ht
    have hlt26 : layerMid l.val + t < 26 := by
      have : H = 26 := rfl; omega
    rw [hidx _ hlt26, Sphincs.treeOfIndex, Nat.testBit_div_two_pow, ← hmid, Nat.add_comm]

theorem sigKeyPairLane_eq {r : Row} {idx : Sphincs.Index}
    (hidx : ∀ t < 26, sigIndexBit r t = if idx.val.testBit t then 1 else 0)
    (l : Sphincs.Layer) :
    sigKeyPairLane r l.val = word (be32UInt64 (Sphincs.leafOfIndex l idx).val 1) := by
  have hlow : layerLow l.val = Sphincs.bitsBelowLayer l := by fin_cases l <;> rfl
  have hlen : layerMid l.val - layerLow l.val = Sphincs.layerHeight l := by fin_cases l <;> rfl
  have hlt : (Sphincs.leafOfIndex l idx).val < 2 ^ (layerMid l.val - layerLow l.val) := by
    rw [hlen]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [sigKeyPairLane, spreadK_eq_packBits (b := fun t ↦ (Sphincs.leafOfIndex l idx).val.testBit t)]
  · rw [be32UInt64_of_lt (by decide) (by rw [hlen]; fin_cases l <;> decide) hlt]
  · intro t ht
    have hlt26 : layerLow l.val + t < 26 := by
      have : layerMid l.val ≤ 26 := by fin_cases l <;> decide
      omega
    rw [hidx _ hlt26, Sphincs.leafOfIndex, Nat.testBit_mod_two_pow,
      decide_eq_true (by omega), Bool.true_and, Nat.testBit_div_two_pow, ← hlow, Nat.add_comm]

theorem forsNodeWord_eq {r : Row} {tree : Sphincs.ForsTreeIndex} {leaf : Sphincs.ForsLeafIndex}
    (htree : ∀ b < 5, r b = if tree.val.testBit b then 1 else 0)
    (hleaf : ∀ b < 10, r (5 + b) = if leaf.val.testBit b then 1 else 0)
    {j : Nat} (hj : j ≤ 10) :
    forsNodeWord r j =
      word (be32UInt64 j 0 ^^^ be32UInt64 (Sphincs.forsTreeIndex tree j (leaf.val / 2 ^ j)) 1) := by
  have hlt : Sphincs.forsTreeIndex tree j (leaf.val / 2 ^ j) < 2 ^ (10 - j + 5) := by
    have ht : tree.val < 24 := tree.isLt
    have hl : leaf.val < 2 ^ 10 := leaf.isLt
    have hdiv : leaf.val / 2 ^ j < 2 ^ (10 - j) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j), ← pow_add, show 10 - j + j = 10 by omega]
      exact hl
    simp only [Sphincs.forsTreeIndex, Sphincs.forsTreeHeight]
    rw [pow_add]
    have : tree.val < 2 ^ 5 := by omega
    calc tree.val * 2 ^ (10 - j) + leaf.val / 2 ^ j
        < tree.val * 2 ^ (10 - j) + 2 ^ (10 - j) := Nat.add_lt_add_left hdiv _
      _ = (tree.val + 1) * 2 ^ (10 - j) := by ring
      _ ≤ 2 ^ 5 * 2 ^ (10 - j) := Nat.mul_le_mul_right _ this
      _ = 2 ^ (10 - j) * 2 ^ 5 := mul_comm _ _
  have htb : ∀ t < 10 - j + 5,
      (if t < 10 - j then r (5 + j + t) else r (t - (10 - j))) =
        if (Sphincs.forsTreeIndex tree j (leaf.val / 2 ^ j)).testBit t then 1 else 0 := by
    intro t ht
    have hdiv : leaf.val / 2 ^ j < 2 ^ (10 - j) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos j), ← pow_add, show 10 - j + j = 10 by omega]
      exact leaf.isLt
    have hfi : Sphincs.forsTreeIndex tree j (leaf.val / 2 ^ j) =
        leaf.val / 2 ^ j + 2 ^ (10 - j) * tree.val := by
      simp only [Sphincs.forsTreeIndex, Sphincs.forsTreeHeight]; ring
    rw [hfi]
    by_cases htl : t < 10 - j
    · simp only [htl, ↓reduceIte]
      rw [show 5 + j + t = 5 + (j + t) by omega, hleaf (j + t) (by omega),
        testBit_add_two_pow_mul_lo hdiv htl, Nat.testBit_div_two_pow, Nat.add_comm]
    · simp only [htl, ↓reduceIte]
      rw [htree (t - (10 - j)) (by omega), testBit_add_two_pow_mul_hi hdiv (by omega)]
  rw [forsNodeWord, show FORS_HEIGHT = 10 from rfl,
    spreadK_eq_packBits (b := fun t ↦ (Sphincs.forsTreeIndex tree j (leaf.val / 2 ^ j)).testBit t) htb,
    be32UInt64_of_lt (by decide) (by omega) hlt, ← be32UInt64_small_0 (by omega),
    ← word_xor, UInt64.xor_comm]

theorem layerNodeWord_eq {h : Nat} (hh : h ≤ 10) {r : Row} {leaf : Nat} (hleafLt : leaf < 2 ^ h)
    (hbits : ∀ b < h, r (4 + b) = if leaf.testBit b then 1 else 0)
    {j : Nat} (hj : j < h) :
    layerNodeWord h r j =
      word (be32UInt64 (j + 1) 0 ^^^ be32UInt64 (leaf / 2 ^ (j + 1)) 1) := by
  have hdiv : leaf / 2 ^ (j + 1) < 2 ^ (h - (j + 1)) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add, show h - (j + 1) + (j + 1) = h by omega]
    exact hleafLt
  rw [layerNodeWord, spreadK_eq_packBits (b := fun t ↦ (leaf / 2 ^ (j + 1)).testBit t)]
  · rw [be32UInt64_of_lt (by decide) (by omega) hdiv, ← be32UInt64_small_0 (by omega),
      ← word_xor, UInt64.xor_comm]
  · intro t ht
    rw [show 4 + (j + 1) + t = 4 + (j + 1 + t) by omega, hbits (j + 1 + t) (by omega),
      Nat.testBit_div_two_pow, Nat.add_comm]

/-! ## `TargetSum.base2bDigits` ↔ `sphincs chains` accumulators under `k ^^^ 60` -/

private theorem xor60_lo : ∀ k < 32, k ^^^ 60 = 63 - (4 * (k / 4) + (3 - k % 4)) := by decide
private theorem xor60_hi : ∀ k < 64, 32 ≤ k → k ^^^ 60 = 31 - (4 * (k / 4 - 8) + (3 - k % 4)) := by decide

theorem base2bDigits_of_acc {d : Nat → Nat} (hd : ∀ k < 64, d k < 4)
    {accLo accHi : UInt64}
    (hlo : accLo.toNat = ∑ t ∈ Finset.range 32, d (63 - t) * 4 ^ t)
    (hhi : accHi.toNat = ∑ t ∈ Finset.range 32, d (31 - t) * 4 ^ t) :
    ∀ i : Sphincs.ChainIndex,
      (Sphincs.TargetSum.base2bDigits (digW (accLo, accHi)) i).val = d (i.val ^^^ 60) := by
  have hsum_digit : ∀ (f : Nat → Nat) (_ : ∀ t < 32, f t < 4) (s : Nat) (hs : s < 32),
      (∑ t ∈ Finset.range 32, f t * 4 ^ t) / 4 ^ s % 4 = f s := by
    intro f hf s hs
    have hsplit : ∀ m ≤ 32,
        ∑ t ∈ Finset.range m, f t * 4 ^ t =
          (∑ t ∈ Finset.range (min m s), f t * 4 ^ t) +
          (if s < m then f s * 4 ^ s +
            4 ^ (s + 1) * ∑ t ∈ Finset.range (m - s - 1), f (s + 1 + t) * 4 ^ t else 0) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih (by omega)]
        by_cases hms : m < s
        · simp only [show min (m + 1) s = m + 1 by omega, show min m s = m by omega,
            show ¬ s < m + 1 by omega, show ¬ s < m by omega, ↓reduceIte, add_zero,
            Finset.sum_range_succ]
        · by_cases hme : m = s
          · subst hme
            simp only [show min (m + 1) m = m by omega, min_self, lt_add_iff_pos_right,
              Nat.zero_lt_one, ↓reduceIte, lt_self_iff_false, add_zero,
              show m + 1 - m - 1 = 0 by omega, Finset.range_zero, Finset.sum_empty, mul_zero]
          · simp only [show min (m + 1) s = s by omega, show min m s = s by omega,
              show s < m + 1 by omega, show s < m by omega, ↓reduceIte,
              show m + 1 - s - 1 = (m - s - 1) + 1 by omega, Finset.sum_range_succ, mul_add]
            rw [show s + 1 + (m - s - 1) = m by omega]
            have hp : 4 ^ (s + 1) * (f m * 4 ^ (m - s - 1)) = f m * 4 ^ m := by
              rw [mul_left_comm, ← pow_add, show s + 1 + (m - s - 1) = m by omega]
            rw [hp]; ring
    have hlt : ∑ t ∈ Finset.range s, f t * 4 ^ t < 4 ^ s := by
      clear hsplit
      induction s with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, pow_succ']
        have h1 := ih (by omega)
        have h2 : f k * 4 ^ k ≤ 3 * 4 ^ k := Nat.mul_le_mul_right _ (by have := hf k (by omega); omega)
        omega
    have h32 := hsplit 32 le_rfl
    simp only [show min 32 s = s by omega, hs, ↓reduceIte] at h32
    rw [h32, show 4 ^ (s + 1) = 4 ^ s * 4 by rw [pow_succ]]
    set low := ∑ t ∈ Finset.range s, f t * 4 ^ t
    set high := ∑ t ∈ Finset.range (32 - s - 1), f (s + 1 + t) * 4 ^ t
    have h4pos : 0 < 4 ^ s := Nat.pow_pos (by decide)
    have hrew : low + (f s * 4 ^ s + 4 ^ s * 4 * high) = low + (f s + 4 * high) * 4 ^ s := by ring
    rw [hrew, Nat.add_mul_div_right _ _ h4pos, Nat.div_eq_of_lt hlt, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf s hs)]
  intro i
  have hi : i.val < 64 := i.isLt
  have hdig : (accLo.toNat + 2 ^ 64 * accHi.toNat) % 2 ^ 128 = accLo.toNat + 2 ^ 64 * accHi.toNat :=
    Nat.mod_eq_of_lt (add_two_pow_mul_lt accLo.toNat_lt accHi.toNat_lt)
  have hdigW : (digW (accLo, accHi)).toNat = accLo.toNat + 2 ^ 64 * accHi.toNat :=
    show (BitVec.ofNat 128 (accLo.toNat + 2 ^ 64 * accHi.toNat)).toNat = _ from
      (BitVec.toNat_ofNat _ _).trans hdig
  change ((digW (accLo, accHi)).extractLsb' (8 * (i.val / 4) + 6 - 2 * (i.val % 4)) 2).toNat = _
  rw [BitVec.extractLsb'_toNat, hdigW, Nat.shiftRight_eq_div_pow]
  change (accLo.toNat + 2 ^ 64 * accHi.toNat) / 2 ^ (8 * (i.val / 4) + 6 - 2 * (i.val % 4)) % 4 = _
  have h2pow : ∀ a, 2 ^ (2 * a) = 4 ^ a := fun a ↦ by rw [pow_mul]; rfl
  by_cases hi32 : i.val < 32
  · have hpos : 8 * (i.val / 4) + 6 - 2 * (i.val % 4) = 2 * (4 * (i.val / 4) + (3 - i.val % 4)) := by omega
    set s := 4 * (i.val / 4) + (3 - i.val % 4)
    have hs : s < 32 := by omega
    rw [hpos, h2pow]
    have hdiv : (accLo.toNat + 2 ^ 64 * accHi.toNat) / 4 ^ s % 4 = accLo.toNat / 4 ^ s % 4 := by
      have h64 : 2 ^ 64 = 4 ^ s * (4 * 4 ^ (31 - s)) := by
        rw [show (2 : Nat) ^ 64 = 4 ^ 32 from h2pow 32, ← pow_succ', ← pow_add,
          show s + (31 - s + 1) = 32 by omega]
      rw [h64, mul_assoc, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
        mul_assoc 4 (4 ^ (31 - s)) accHi.toNat, Nat.add_mul_mod_self_left]
    rw [hdiv, hlo, hsum_digit (fun t ↦ d (63 - t)) (fun t ht ↦ hd _ (by omega)) s hs]
    congr 1
    exact (xor60_lo i.val hi32).symm
  · have hpos : 8 * (i.val / 4) + 6 - 2 * (i.val % 4) = 64 + 2 * (4 * (i.val / 4 - 8) + (3 - i.val % 4)) := by omega
    set s := 4 * (i.val / 4 - 8) + (3 - i.val % 4)
    have hs : s < 32 := by omega
    rw [hpos, pow_add, h2pow, ← Nat.div_div_eq_div_mul,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos 64),
      Nat.div_eq_of_lt accLo.toNat_lt, zero_add, hhi,
      hsum_digit (fun t ↦ d (31 - t)) (fun t ht ↦ hd _ (by omega)) s hs]
    congr 1
    exact (xor60_hi i.val hi (by omega)).symm

end LeanCircuitFormal.Sphincs.Hash

end
