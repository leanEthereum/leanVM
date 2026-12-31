/-
  LeanVM.Guest.B1.Sig.Bytes

  The guest's words as numbers and as bytes: a word's bytes are its number's, little endian.
-/

module

public import Common.LeanXmss.Fields
public import Spec.Schemes.LeanSphincs
public import Common.MessageValue
public import Common.DigestBytes
public import LeanVM.Core.Value.KeccakLayout
public import LeanVM.Core.Value.KeccakWords
public import LeanVM.Core.Value.Tower
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Words as the schemes' values

The schemes hash byte strings `P || A || payload` (`HashSig.littleEndianBytes`), the guest hashes
words: cells of sixteen bytes (`Value.Keccak.cellBytes`) and words of up to `24`
(`Value.Keccak.firstBytes`).

Everything goes through `leBytes n k`, the `k` low little-endian bytes of `n`: the first `k` bytes of
the word of a number `n` are `leBytes n k` (`firstBytes_eOfNat192`). Back, `leNat` is the number of a
byte string, whose word holds it (`word_of_leNat`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Core.Value LeanVM.Core.Value.Keccak

@[expose] public section

/-! ## Little-endian bytes of numbers -/

/-- The `k` low little-endian bytes of `n`. -/
def leBytes (n k : Nat) : List UInt8 := List.ofFn fun i : Fin k => UInt8.ofNat (n / 256 ^ i.val)

@[simp] theorem length_leBytes (n k : Nat) : (leBytes n k).length = k := by simp [leBytes]

theorem getElem_leBytes (n k i : Nat) (hi : i < (leBytes n k).length) :
    (leBytes n k)[i] = UInt8.ofNat (n / 256 ^ i) := by simp [leBytes]

theorem toNat_uint8_ofNat (n : Nat) : (UInt8.ofNat n).toNat = n % 256 := by
  simp [UInt8.ofNat, UInt8.toNat, BitVec.toNat_ofNat]

theorem toUInt8_toNat (n : ℕ) : n.toUInt8.toNat = n % 256 := toNat_uint8_ofNat n

theorem uint8_ofNat_eq_iff {a b : Nat} : UInt8.ofNat a = UInt8.ofNat b ↔ a % 256 = b % 256 := by
  constructor
  · intro h
    have := congrArg UInt8.toNat h
    simpa [toNat_uint8_ofNat] using this
  · intro h
    apply UInt8.toNat_inj.mp
    simpa [toNat_uint8_ofNat] using h

/-- Bytes depend only on the number modulo `256^k`. -/
theorem leBytes_mod (n k : Nat) : leBytes (n % 256 ^ k) k = leBytes n k := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [getElem_leBytes, uint8_ofNat_eq_iff]
  simp only [length_leBytes] at h1
  rw [show 256 ^ k = 256 ^ i * (256 * 256 ^ (k - i - 1)) by
      rw [← pow_succ', ← pow_add, show i + (k - i - 1 + 1) = k by omega],
    Nat.mod_mul_right_div_self, Nat.mod_mul_right_mod]

theorem leBytes_append (n a b : Nat) : leBytes n a ++ leBytes (n / 256 ^ a) b = leBytes n (a + b) := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [length_leBytes] at h2
  by_cases hi : i < a
  · rw [List.getElem_append_left (by simpa using hi)]
    simp only [getElem_leBytes]
  · rw [List.getElem_append_right (by simpa using hi)]
    simp only [getElem_leBytes, length_leBytes, Nat.div_div_eq_div_mul, ← pow_add]
    congr 3
    omega

theorem leBytes_take {n j k : ℕ} (h : j ≤ k) : (leBytes n k).take j = leBytes n j := by
  have := leBytes_append n j (k - j)
  rw [show j + (k - j) = k by omega] at this
  rw [← this, List.take_left' (by simp)]

theorem leBytes_zero (k : ℕ) : leBytes 0 k = List.replicate k 0 := by
  simp [leBytes, List.ofFn_const]

theorem leBytes_add_mul (lo hi a b : Nat) (hlo : lo < 256 ^ a) :
    leBytes (lo + 256 ^ a * hi) (a + b) = leBytes lo a ++ leBytes hi b := by
  rw [← leBytes_append, ← leBytes_mod (lo + 256 ^ a * hi) a, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt hlo, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hlo, zero_add]

@[simp] theorem length_bigEndian (w x : ℕ) : (HashSig.bigEndian w x).length = w := by
  simp [HashSig.bigEndian]

/-- The bytes of a bit vector, as `HashSig.littleEndianBytes` writes them. -/
theorem bytesLE_eq (k : Nat) (v : BitVec (8 * k)) : HashSig.littleEndianBytes k v = leBytes v.toNat
    k := by
  apply List.ext_getElem (by simp [HashSig.littleEndianBytes])
  intro i h1 h2
  simp only [HashSig.littleEndianBytes, List.getElem_ofFn, getElem_leBytes]
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat, toNat_uint8_ofNat, Nat.shiftRight_eq_div_pow,
    pow_mul]
  norm_num

/-- A 64-bit word's bytes. -/
theorem wordBytes_eq (w : UInt64) : wordBytes w = leBytes w.toNat 8 := by
  apply List.ext_getElem (by simp [wordBytes])
  intro i h1 h2
  simp only [length_leBytes] at h2
  simp only [getElem_leBytes]
  apply UInt8.toNat_inj.mp
  have hw := w.toNat_lt
  interval_cases i <;> simp [wordBytes, Nat.shiftRight_eq_div_pow, UInt64.toNat_shiftRight]

/-- A `K` word's bytes. -/
theorem kBytes_eq (a : K) : K.toBytes a = leBytes (kToNat a) 8 := by
  rw [K.toBytes, wordBytes_eq]
  rfl

/-! ## A cell's number -/

/-- The number a cell's two low limbs hold. -/
def cellNat (x : E) : Nat := kToNat (x.limb 0) + 2 ^ 64 * kToNat (x.limb 1)

theorem cellNat_lt (x : E) : cellNat x < 2 ^ 128 := by
  have h0 := kToNat_lt (x.limb 0)
  have h1 := kToNat_lt (x.limb 1)
  unfold cellNat; omega

/-- A cell's bytes are its number's. -/
theorem cellBytes_eq_leBytes (x : E) : cellBytes x = leBytes (cellNat x) 16 := by
  rw [cellBytes, kBytes_eq, kBytes_eq, cellNat, show (2 : Nat) ^ 64 = 256 ^ 8 by norm_num,
    show 16 = 8 + 8 from rfl, leBytes_add_mul _ _ _ _ (by
      have := kToNat_lt (x.limb 0); norm_num; omega)]

/-! ## The number of a byte string -/

/-- The little-endian number of bytes. -/
def leNat (bs : List UInt8) : Nat := bs.foldr (fun b acc => b.toNat + 256 * acc) 0

theorem leBytes_succ (n k : ℕ) : leBytes n (k + 1) = UInt8.ofNat n :: leBytes (n / 256) k := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  cases i with
  | zero => simp [getElem_leBytes]
  | succ i => simp [getElem_leBytes, Nat.div_div_eq_div_mul, pow_succ']

theorem leNat_cons (c : UInt8) (b : List UInt8) : leNat (c :: b) = c.toNat + 256 * leNat b := rfl

theorem leNat_leBytes (n k : Nat) : leNat (leBytes n k) = n % 256 ^ k := by
  induction k generalizing n with
  | zero => simp [leNat, leBytes, Nat.mod_one]
  | succ k ih =>
      rw [leBytes_succ]
      simp only [leNat, List.foldr_cons] at ih ⊢
      rw [ih, toNat_uint8_ofNat, pow_succ', Nat.mod_mul]

theorem leNat_lt (l : List UInt8) : leNat l < 256 ^ l.length := by
  induction l with
  | nil => simp [leNat]
  | cons a l ih =>
    simp only [leNat, List.foldr_cons, List.length_cons] at ih ⊢
    have := a.toNat_lt
    rw [pow_succ]
    generalize 256 ^ l.length = P at *
    omega

/-- **A byte string is its number's bytes.** -/
theorem leBytes_leNat (l : List UInt8) : leBytes (leNat l) l.length = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [leNat, List.foldr_cons, List.length_cons] at ih ⊢
    rw [leBytes_succ, Nat.add_mul_div_left _ _ (by norm_num), show a.toNat / 256 = 0 by
      have := a.toNat_lt; omega, zero_add, ih]
    simp

theorem leNat_append (a b : List UInt8) : leNat (a ++ b) = leNat a + 256 ^ a.length * leNat b := by
  induction a with
  | nil => simp [leNat]
  | cons x a ih =>
    rw [List.cons_append, leNat_cons, ih, leNat_cons, List.length_cons, pow_succ]
    ring

/-- The number of a byte string, cut in two. -/
theorem leNat_take_drop (L : List UInt8) (k : ℕ) (hk : k ≤ L.length) :
    leNat L = leNat (L.take k) + 256 ^ k * leNat (L.drop k) := by
  conv_lhs => rw [← List.take_append_drop k L]
  rw [leNat_append, List.length_take, min_eq_left hk]

/-- The numbers of the first and of the last bytes of a byte string. -/
theorem leNat_take_eq (L : List UInt8) {k : ℕ} (hk : k ≤ L.length) :
    leNat (L.take k) = leNat L % 256 ^ k ∧ leNat (L.drop k) = leNat L / 256 ^ k := by
  have h := leNat_take_drop L k hk
  have hlt : leNat (L.take k) < 256 ^ k := by
    simpa [List.length_take, min_eq_left hk] using leNat_lt (L.take k)
  rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt hlt, zero_add]
  exact ⟨rfl, rfl⟩

/-! ## Hash outputs -/

/-- A digest's bytes are its two cells'. -/
theorem digestBytes_eq (d : Digest256) :
    digestBytes d = cellBytes (digestHalves d).1 ++ cellBytes (digestHalves d).2 := by
  rw [digestBytes, digestHalves]
  simp only [cellBytes, K.toBytes, ofLimbs_limb0, ofLimbs_limb1, lane_ofLane]
  rcases d with ⟨⟨l⟩, hl⟩
  simp only [List.size_toArray] at hl
  match l, hl with
  | [a, b, c, e], _ => rfl

/-! ## The word of a number -/

/-- The word of three limbs' numbers. -/
theorem ofLimbs_ofBits {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (c : ℕ) :
    E.ofLimbs (K.ofBits a) (K.ofBits b) (K.ofBits c) = eOfNat192 (a + 2 ^ 64 * (b + 2 ^ 64 * c)) := by
  have e1 : (a + 2 ^ 64 * (b + 2 ^ 64 * c)) % 2 ^ 64 = a := by omega
  have e2 : (a + 2 ^ 64 * (b + 2 ^ 64 * c)) / 2 ^ 64 % 2 ^ 64 = b := by omega
  have e3 : (a + 2 ^ 64 * (b + 2 ^ 64 * c)) / 2 ^ 128 = c := by omega
  rw [eOfNat192, ← K.ofBits_mod (a + _), ← K.ofBits_mod ((a + _) / 2 ^ 64), e1, e2, e3]

/-- The bytes of the word of `n`. -/
theorem toBytes_eOfNat192 (n : ℕ) : E.toBytes (eOfNat192 n) = leBytes n 24 := by
  have h (m : ℕ) : K.toBytes (K.ofBits m) = leBytes m 8 := by
    rw [kBytes_eq, kToNat_ofBits, show (2 : ℕ) ^ 64 = 256 ^ 8 by norm_num, leBytes_mod]
  simp only [E.toBytes, eOfNat192, ofLimbs_limb0, ofLimbs_limb1, ofLimbs_limb2, h]
  rw [show (2 : ℕ) ^ 64 = 256 ^ 8 by norm_num, show (2 : ℕ) ^ 128 = 256 ^ (8 + 8) by norm_num,
    leBytes_append, leBytes_append]

/-- **The first `k` bytes of the word of `n`.** -/
theorem firstBytes_eOfNat192 (n : ℕ) {k : ℕ} (hk : k ≤ 24) : firstBytes k (eOfNat192 n) = leBytes n k := by
  rw [firstBytes, toBytes_eOfNat192, leBytes_take hk]

/-- **The word of a number holds `k` bytes** exactly when the number is below `256^k`. -/
theorem wordHolds_eOfNat192_iff {n k : ℕ} (hk : k ≤ 24) (hn : n < 256 ^ 24) :
    WordHolds k (eOfNat192 n) ↔ n < 256 ^ k := by
  have h24 : leBytes n 24 = leBytes n k ++ leBytes (n / 256 ^ k) (24 - k) := by
    rw [leBytes_append, Nat.add_sub_cancel' hk]
  rw [WordHolds, toBytes_eOfNat192, h24, List.drop_left' (by simp)]
  constructor
  · intro h
    have h := congrArg leNat h
    have hlt : n / 256 ^ k < 256 ^ (24 - k) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.sub_add_cancel hk]
      exact hn
    rw [leNat_leBytes, Nat.mod_eq_of_lt hlt, ← leBytes_zero, leNat_leBytes, Nat.zero_mod] at h
    exact (Nat.div_eq_zero_iff_lt (by positivity)).mp h
  · intro h
    rw [Nat.div_eq_of_lt h, leBytes_zero]

theorem wordHolds_eOfNat192 {n k : ℕ} (hk : k ≤ 24) (h : n < 256 ^ k) : WordHolds k (eOfNat192 n) :=
  (wordHolds_eOfNat192_iff hk (h.trans_le (Nat.pow_le_pow_right (by norm_num) hk))).mpr h

/-- The word of a byte string's number holds it. -/
theorem word_of_leNat {B : List UInt8} (hB : B.length ≤ 24) :
    WordHolds B.length (eOfNat192 (leNat B)) ∧ firstBytes B.length (eOfNat192 (leNat B)) = B :=
  ⟨wordHolds_eOfNat192 hB (leNat_lt B), by rw [firstBytes_eOfNat192 _ hB, leBytes_leNat]⟩

/-! ## Cells as words -/

theorem firstBytes_sixteen (x : E) : firstBytes 16 x = cellBytes x := by
  rw [firstBytes, E.toBytes, List.take_left' (by simp)]
  rfl

theorem wordHolds_sixteen_iff {x : E} : WordHolds 16 x ↔ x.limb 2 = 0 := by
  rw [WordHolds, E.toBytes, List.drop_left' (by simp)]
  exact ⟨fun h ↦ kToBytes_inj h, fun h ↦ by rw [h]; rfl⟩

end
end LeanVM.Guest.B1.Sig
