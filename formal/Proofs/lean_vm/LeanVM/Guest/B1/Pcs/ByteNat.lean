/-
  LeanVM.Guest.B1.Pcs.ByteNat

  Bytes as numbers: the words a leanPCS claim's functions rebuild from hinted bytes, and the bytes
  those words hold.
-/

module

public import LeanVM.Guest.B1.Pcs.Roles
public import LeanVM.Guest.B1.Sig.ClaimHint
import LeanVM.Guest.Value.Tower
import LeanVM.Guest.Value.FieldBits
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Bytes as numbers

The functions that read a leanPCS claim (`pcs_lane`, `pcs_reverse`, `pcs_element`,
`lean_ethereum.py`) hint each byte in the exponent, read its word in the window table and rebuild
words of `K` from them by sums and shifts. Here a byte is a number below `256`, a run of bytes a
list of them, lowest first, of number `leNat`.

* `word_add_shl`, `word_shl_add`, `word_add_disjoint`, `word_limbs`: the guest's sums of shifted
  words, as the word of a number.
* `digits8 n`: the eight bytes of a number below `2^64`, with `leNat_digits8`, `digits8_leNat`,
  `exists_digits8`.
* `toBytes_ofBits_digits`, `bytePiece_digits`: a word's bytes are its digits, and the word of at
  most eight bytes is their number's.
* `reverseK`, `reverseK_ofBits`, **`elementOfBytes_reverse`**: a word of `K` with its bytes
  reversed, and the element three such words spell.
* `lanePieces`, `lanePieces_digits`: the pieces of a lane `pcs_lane` returns, as numbers.
* `elementDigits`, `elementBytes_eq_digits`, `elementPieces_eq`, **`elementPieces_ofDigits`**: an
  element's `24` big-endian bytes and its four pieces, from its limbs' digits.
-/

namespace LeanVM.Guest.B1.Pcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier
open LeanVM.Protocol.Compile (Bytes)
open LeanVM.Guest.B1.Sig (leBytes)
open LeanPcs

@[expose] public section

/-! ## Sums of shifted words -/

/-- A word and a word above its bits: the word of their sum. -/
theorem word_add_disjoint {a s : ℕ} (b : ℕ) (ha : a < 2 ^ s) :
    word a 0 + word (2 ^ s * b) 0 = word (a + 2 ^ s * b) 0 := by
  rw [add_comm, Sig.word_add_word, two_pow_mul_xor ha, Nat.xor_self, Nat.add_comm]

/-- `a + b·x^s`, as the guest writes a piece above another. -/
theorem word_add_shl {a b c : ℕ} (s : ℕ) (hc : c = 2 ^ s) (ha : a < c) (hb : c * b < 2 ^ 64) :
    word a 0 + word b 0 * word c 0 = word (a + c * b) 0 := by
  subst hc
  rw [mul_comm, Sig.word_two_pow_mul hb, word_add_disjoint b ha]

/-- `a·x^s`. -/
theorem word_shl {a c : ℕ} (s : ℕ) (hc : c = 2 ^ s) (ha : c * a < 2 ^ 64) :
    word a 0 * word c 0 = word (c * a) 0 := by
  subst hc
  rw [mul_comm, Sig.word_two_pow_mul ha]

/-- `a·x^s + b`, a step of the guest's big-endian sums. -/
theorem word_shl_add {a b c : ℕ} (s : ℕ) (hc : c = 2 ^ s) (hb : b < c) (ha : c * a < 2 ^ 64) :
    word a 0 * word c 0 + word b 0 = word (c * a + b) 0 := by
  rw [add_comm, word_add_shl s hc hb ha, Nat.add_comm]

/-- Three words of `K` as the limbs of one of `E`: `a + Y_TOWER·b + Y_SQ·c`. -/
theorem word_limbs (a b c : ℕ) :
    word a 0 + word 0 1 * word b 0 + word 0 0 1 * word c 0 = word a b c := by
  rw [show word a 0 = ofK (K.ofBits a) from rfl, show word b 0 = ofK (K.ofBits b) from rfl,
    show word c 0 = ofK (K.ofBits c) from rfl, word_y, ofK_add_y_mul_ofK,
    show word 0 0 1 = E.ofLimbs 0 0 1 from rfl, ofLimbs_mul_ofK, add_limbs, word]
  simp

/-- The word of a number lies in `K`. -/
theorem isInK_word (n : ℕ) : IsInK (word n 0) := ofK_isInK (K.ofBits n)

/-- The number of the word of a number below `2^64`. -/
theorem kToNat_word {n : ℕ} (h : n < 2 ^ 64) : kToNat ((word n 0).limb 0) = n := by
  rw [word, ofLimbs_limb0, kToNat_ofBits, Nat.mod_eq_of_lt h]

/-- A word of `K` is its number's. -/
theorem word_kToNat {x : E} (h : IsInK x) : x = word (kToNat (x.limb 0)) 0 := by
  obtain ⟨a, rfl⟩ := (isInK_iff x).mp h
  show ofK a = ofK (K.ofBits (kToNat ((ofK a).limb 0)))
  rw [show (ofK a).limb 0 = a from rfl, ofBits_kToNat]

/-- A word of `E` is its three limbs' numbers'. -/
theorem word_limbs_kToNat (x : E) :
    x = word (kToNat (x.limb 0)) (kToNat (x.limb 1)) (kToNat (x.limb 2)) := by
  rw [word, ofBits_kToNat, ofBits_kToNat, ofBits_kToNat]
  exact eq_ofLimbs x

/-- A cell of two numbers has a zero top limb. -/
theorem cellOf_limb2 (a b : ℕ) : (Sig.cellOf a b).limb 2 = 0 := rfl

/-! ## Digits -/

/-- The number of bytes given lowest first. -/
def leNat : List ℕ → ℕ
  | [] => 0
  | b :: bs => b + 256 * leNat bs

theorem leNat_lt : ∀ {bs : List ℕ}, (∀ b ∈ bs, b < 256) → leNat bs < 256 ^ bs.length
  | [], _ => by simp [leNat]
  | b :: bs, h => by
    have hb := h b (List.mem_cons_self ..)
    have ih := leNat_lt fun c hc ↦ h c (List.mem_cons_of_mem _ hc)
    rw [leNat, List.length_cons, pow_succ]
    omega

theorem leNat_append : ∀ as bs : List ℕ, leNat (as ++ bs) = leNat as + 256 ^ as.length * leNat bs
  | [], bs => by simp [leNat]
  | a :: as, bs => by
    rw [List.cons_append, leNat, leNat_append as bs, leNat, List.length_cons, pow_succ]
    ring

theorem leNat_replicate_zero (m : ℕ) : leNat (List.replicate m 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ, leNat, ih]

/-- The eight bytes of a number, lowest first. -/
def digits8 (n : ℕ) : List ℕ := (List.range 8).map fun i ↦ n / 256 ^ i % 256

@[simp] theorem length_digits8 (n : ℕ) : (digits8 n).length = 8 := by simp [digits8]

theorem digits8_lt (n : ℕ) : ∀ d ∈ digits8 n, d < 256 := by
  intro d hd
  obtain ⟨i, -, rfl⟩ := List.mem_map.mp hd
  exact Nat.mod_lt _ (by norm_num)

/-- Eight numbers below `256`, as a statement on their list. -/
theorem forall_mem8 {b0 b1 b2 b3 b4 b5 b6 b7 : ℕ} (h0 : b0 < 256) (h1 : b1 < 256)
    (h2 : b2 < 256) (h3 : b3 < 256) (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256)
    (h7 : b7 < 256) : ∀ d ∈ [b0, b1, b2, b3, b4, b5, b6, b7], d < 256 :=
  List.forall_mem_cons.2 ⟨h0, List.forall_mem_cons.2 ⟨h1, List.forall_mem_cons.2 ⟨h2,
    List.forall_mem_cons.2 ⟨h3, List.forall_mem_cons.2 ⟨h4, List.forall_mem_cons.2 ⟨h5,
    List.forall_mem_cons.2 ⟨h6, List.forall_mem_cons.2 ⟨h7, List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩

theorem digits8_eq (n : ℕ) :
    digits8 n = [n % 256, n / 256 % 256, n / 65536 % 256, n / 16777216 % 256,
      n / 4294967296 % 256, n / 1099511627776 % 256, n / 281474976710656 % 256,
      n / 72057594037927936 % 256] := by
  simp [digits8, List.range_succ]

/-- A number below `2^64` is its eight bytes'. -/
theorem leNat_digits8 {n : ℕ} (h : n < 2 ^ 64) : leNat (digits8 n) = n := by
  rw [digits8_eq]
  simp only [leNat]
  omega

/-- Eight bytes are the bytes of their number. -/
theorem digits8_leNat {b0 b1 b2 b3 b4 b5 b6 b7 : ℕ} (h0 : b0 < 256) (h1 : b1 < 256)
    (h2 : b2 < 256) (h3 : b3 < 256) (h4 : b4 < 256) (h5 : b5 < 256) (h6 : b6 < 256)
    (h7 : b7 < 256) :
    digits8 (leNat [b0, b1, b2, b3, b4, b5, b6, b7]) = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  rw [digits8_eq]
  simp only [leNat]
  refine List.cons_eq_cons.mpr ⟨by omega, List.cons_eq_cons.mpr ⟨by omega,
    List.cons_eq_cons.mpr ⟨by omega, List.cons_eq_cons.mpr ⟨by omega,
    List.cons_eq_cons.mpr ⟨by omega, List.cons_eq_cons.mpr ⟨by omega,
    List.cons_eq_cons.mpr ⟨by omega, List.cons_eq_cons.mpr ⟨by omega, rfl⟩⟩⟩⟩⟩⟩⟩⟩

/-- Any eight bytes are the bytes of their number. -/
theorem digits8_leNat_of_length {bs : List ℕ} (hl : bs.length = 8) (h : ∀ b ∈ bs, b < 256) :
    digits8 (leNat bs) = bs := by
  match bs, hl with
  | [c0, c1, c2, c3, c4, c5, c6, c7], _ =>
    exact digits8_leNat (h c0 (by simp)) (h c1 (by simp)) (h c2 (by simp)) (h c3 (by simp))
      (h c4 (by simp)) (h c5 (by simp)) (h c6 (by simp)) (h c7 (by simp))

/-- **The eight bytes of a number below `2^64`**, named. -/
theorem exists_digits8 {n : ℕ} (h : n < 2 ^ 64) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 : ℕ, b0 < 256 ∧ b1 < 256 ∧ b2 < 256 ∧ b3 < 256 ∧ b4 < 256 ∧
      b5 < 256 ∧ b6 < 256 ∧ b7 < 256 ∧ digits8 n = [b0, b1, b2, b3, b4, b5, b6, b7] ∧
      n = leNat [b0, b1, b2, b3, b4, b5, b6, b7] := by
  have hm : ∀ m : ℕ, m % 256 < 256 := fun m ↦ Nat.mod_lt _ (by norm_num)
  refine ⟨_, _, _, _, _, _, _, _, hm _, hm _, hm _, hm _, hm _, hm _, hm _, hm _, digits8_eq n, ?_⟩
  rw [← digits8_eq, leNat_digits8 h]

/-! ## A word's bytes -/

/-- The bytes of the word of a number below `2^64` are its digits. -/
theorem toBytes_ofBits_digits {n : ℕ} (h : n < 2 ^ 64) :
    K.toBytes (K.ofBits n) = (digits8 n).map UInt8.ofNat := by
  rw [Sig.toBytes_ofBits h]
  refine List.ext_getElem (by simp) fun i h1 h2 ↦ ?_
  simp only [Sig.getElem_leBytes, digits8, List.getElem_map, List.getElem_range,
    Sig.uint8_ofNat_eq_iff, Nat.mod_mod]

/-- The bytes of a word of `K` are its number's digits. -/
theorem toBytes_eq_digits (a : K) : K.toBytes a = (digits8 (kToNat a)).map UInt8.ofNat := by
  conv_lhs => rw [← ofBits_kToNat a]
  exact toBytes_ofBits_digits (kToNat_lt a)

/-- A lane depends only on its eight bytes. -/
theorem leLane_congr {a b : Bytes} (i : ℕ)
    (h : ∀ k < 8, a.getD (8 * i + k) 0 = b.getD (8 * i + k) 0) :
    littleEndianLane a i = littleEndianLane b i := by
  unfold littleEndianLane
  exact List.foldl_ext _ _ _ fun acc k hk ↦ by rw [h k (List.mem_range.mp hk)]

/-- Zero bytes after a string change none of its lanes. -/
theorem leLane_append_zeros (a : Bytes) (m i : ℕ) :
    littleEndianLane (a ++ List.replicate m 0) i = littleEndianLane a i := by
  refine leLane_congr i fun k _ ↦ ?_
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_replicate]
  split_ifs <;> simp_all

/-- The first lane of a string of eight bytes or more is its first eight bytes'. -/
theorem leLane_append_left {a : Bytes} (rest : Bytes) (ha : a.length = 8) :
    littleEndianLane (a ++ rest) 0 = littleEndianLane a 0 := by
  refine leLane_congr 0 fun k hk ↦ ?_
  rw [Nat.mul_zero, Nat.zero_add, List.getD_append _ _ _ _ (by omega)]

/-- **The lane of at most eight bytes** is their number's word. -/
theorem laneOf_digits {bs : List ℕ} (hl : bs.length ≤ 8) (h : ∀ b ∈ bs, b < 256) :
    K.ofLane (littleEndianLane (bs.map UInt8.ofNat) 0) = K.ofBits (leNat bs) := by
  have hlt : leNat bs < 2 ^ 64 :=
    lt_of_lt_of_le (leNat_lt h) (by
      rw [show (2 : ℕ) ^ 64 = 256 ^ 8 by norm_num]
      exact Nat.pow_le_pow_right (by norm_num) hl)
  have hpad : ∀ m, (bs ++ List.replicate m 0).map UInt8.ofNat =
      bs.map UInt8.ofNat ++ List.replicate m 0 := fun m ↦ by
    rw [List.map_append, List.map_replicate]
    rfl
  have hd : digits8 (leNat bs) = bs ++ List.replicate (8 - bs.length) 0 := by
    have h8 : (bs ++ List.replicate (8 - bs.length) 0).length = 8 := by
      rw [List.length_append, List.length_replicate]
      omega
    have hall : ∀ b ∈ bs ++ List.replicate (8 - bs.length) 0, b < 256 := fun b hb ↦ by
      rcases List.mem_append.mp hb with hb | hb
      · exact h b hb
      · rw [(List.mem_replicate.mp hb).2]
        norm_num
    have hn : leNat (bs ++ List.replicate (8 - bs.length) 0) = leNat bs := by
      rw [leNat_append, leNat_replicate_zero, Nat.mul_zero, Nat.add_zero]
    rw [← hn, digits8_leNat_of_length h8 hall]
  have hb := toBytes_ofBits_digits hlt
  rw [hd, hpad] at hb
  rw [← leLane_append_zeros _ (8 - bs.length) 0, ← hb, K.toBytes,
    ← List.append_nil (wordBytes _), leLane_wordBytes_append]

/-- **The word of at most eight bytes** is their number's. -/
theorem bytePiece_digits {bs : List ℕ} (hl : bs.length ≤ 8) (h : ∀ b ∈ bs, b < 256) :
    bytePiece (bs.map UInt8.ofNat) = word (leNat bs) 0 := by
  rw [bytePiece, laneOf_digits hl h]
  rfl

/-! ## A word with its bytes reversed -/

/-- A word of `K` with its eight bytes in reverse order. -/
def reverseK (k : K) : K := K.ofLane (littleEndianLane (K.toBytes k).reverse 0)

/-- The reversed word, on numbers. -/
theorem reverseK_eq (k : K) : reverseK k = K.ofBits (leNat (digits8 (kToNat k)).reverse) := by
  rw [reverseK, toBytes_eq_digits, ← List.map_reverse]
  exact laneOf_digits (by simp) fun b hb ↦ digits8_lt _ b (List.mem_reverse.mp hb)

/-- **The element whose big-endian bytes are three words' bytes** has their reversed words as
limbs, the last word's first. -/
theorem elementOfBytes_reverse (a b c : K) :
    elementOfBytes (K.toBytes c ++ K.toBytes b ++ K.toBytes a) =
      E.ofLimbs (reverseK a) (reverseK b) (reverseK c) := by
  have hl : ∀ k : K, (K.toBytes k).reverse.length = 8 := fun k ↦ by simp [K.toBytes]
  simp only [elementOfBytes, List.reverse_append, List.append_assoc]
  rw [leLane_append_left _ (hl a), leLane_succ, List.drop_left' (hl a),
    leLane_append_left _ (hl b), show (2 : ℕ) = 1 + 1 from rfl, leLane_succ, leLane_succ,
    List.drop_left' (hl a), List.drop_left' (hl b)]
  rfl

/-! ## A lane's pieces -/

/-- **The pieces of a lane** of number `r`, as `pcs_lane` returns them: the lane, its bytes `0` to
`2`, `3` to `7`, `0` to `5`, and `6` and `7`. -/
def lanePieces (r : ℕ) : List E :=
  [word r 0, word (r % 2 ^ 24) 0, word (r / 2 ^ 24) 0, word (r % 2 ^ 48) 0, word (r / 2 ^ 48) 0]

/-- The pieces of a lane as numbers of its digits. -/
theorem lane_digits (r : ℕ) :
    r % 2 ^ 24 = leNat ((digits8 r).take 3) ∧ r % 2 ^ 48 = leNat ((digits8 r).take 6) ∧
      (r < 2 ^ 64 → r / 2 ^ 24 = leNat ((digits8 r).drop 3) ∧
        r / 2 ^ 48 = leNat ((digits8 r).drop 6)) := by
  rw [digits8_eq]
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero, leNat]
  refine ⟨by omega, by omega, fun h ↦ ⟨by omega, by omega⟩⟩

/-! ## An element's bytes -/

/-- The `24` big-endian bytes of an element, as numbers. -/
def elementDigits (x : E) : List ℕ :=
  (digits8 (kToNat (x.limb 0)) ++ digits8 (kToNat (x.limb 1)) ++
    digits8 (kToNat (x.limb 2))).reverse

theorem length_elementDigits (x : E) : (elementDigits x).length = 24 := by simp [elementDigits]

theorem elementDigits_lt (x : E) : ∀ d ∈ elementDigits x, d < 256 := by
  intro d hd
  rw [elementDigits, List.mem_reverse, List.mem_append, List.mem_append] at hd
  rcases hd with (hd | hd) | hd <;> exact digits8_lt _ d hd

/-- An element's bytes are its digits. -/
theorem elementBytes_eq_digits (x : E) : elementBytes x = (elementDigits x).map UInt8.ofNat := by
  rw [elementBytes, E.toBytes, toBytes_eq_digits, toBytes_eq_digits, toBytes_eq_digits,
    elementDigits, List.map_reverse, List.map_append, List.map_append]

/-- **An element's four pieces**, as the words of the numbers of its digits. -/
theorem elementPieces_eq (x : E) :
    elementPieces x = [word (leNat (0 :: 0 :: (elementDigits x).take 6)) 0,
      word (leNat (((elementDigits x).drop 6).take 8)) 0,
      word (leNat (((elementDigits x).drop 14).take 8)) 0,
      word (leNat ((elementDigits x).drop 22)) 0] := by
  have hlt := elementDigits_lt x
  have h24 := length_elementDigits x
  have hP : ∀ d ∈ 0 :: 0 :: (elementDigits x).take 6, d < 256 := fun d hd ↦ by
    rcases List.mem_cons.mp hd with rfl | hd
    · norm_num
    rcases List.mem_cons.mp hd with rfl | hd
    · norm_num
    exact hlt d (List.mem_of_mem_take hd)
  have hQ : ∀ k, ∀ d ∈ ((elementDigits x).drop k).take 8, d < 256 :=
    fun k d hd ↦ hlt d (List.mem_of_mem_drop (List.mem_of_mem_take hd))
  have hS : ∀ d ∈ (elementDigits x).drop 22, d < 256 := fun d hd ↦ hlt d (List.mem_of_mem_drop hd)
  rw [elementPieces, elementBytes_eq_digits, ← List.map_take, ← List.map_drop, ← List.map_drop,
    ← List.map_drop, ← List.map_take, ← List.map_take,
    show ([0, 0] : Bytes) ++ ((elementDigits x).take 6).map UInt8.ofNat =
      (0 :: 0 :: (elementDigits x).take 6).map UInt8.ofNat from rfl,
    bytePiece_digits (by simp only [List.length_cons, List.length_take]; omega) hP,
    bytePiece_digits (by simp only [List.length_take, List.length_drop]; omega) (hQ 6),
    bytePiece_digits (by simp only [List.length_take, List.length_drop]; omega) (hQ 14),
    bytePiece_digits (by simp only [List.length_drop]; omega) hS]

/-- The digits of an element whose limbs are the numbers of three runs of eight bytes: the runs
reversed, the top limb's first. -/
theorem elementDigits_ofDigits {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5
    c6 c7 : ℕ}
    (ha : ∀ d ∈ [a0, a1, a2, a3, a4, a5, a6, a7], d < 256)
    (hb : ∀ d ∈ [b0, b1, b2, b3, b4, b5, b6, b7], d < 256)
    (hc : ∀ d ∈ [c0, c1, c2, c3, c4, c5, c6, c7], d < 256) :
    elementDigits (word (leNat [a0, a1, a2, a3, a4, a5, a6, a7])
        (leNat [b0, b1, b2, b3, b4, b5, b6, b7]) (leNat [c0, c1, c2, c3, c4, c5, c6, c7])) =
      [c7, c6, c5, c4, c3, c2, c1, c0, b7, b6, b5, b4, b3, b2, b1, b0, a7, a6, a5, a4, a3, a2, a1,
        a0] := by
  have hm : ∀ {l : List ℕ}, l.length = 8 → (∀ d ∈ l, d < 256) → leNat l % 2 ^ 64 = leNat l :=
    fun hl h ↦ Nat.mod_eq_of_lt (by
      have := leNat_lt h
      rw [hl] at this
      exact lt_of_lt_of_le this (by norm_num))
  simp only [elementDigits, word, ofLimbs_limb0, ofLimbs_limb1, ofLimbs_limb2, kToNat_ofBits,
    hm rfl ha, hm rfl hb, hm rfl hc]
  rw [digits8_leNat (ha _ (by simp)) (ha _ (by simp)) (ha _ (by simp)) (ha _ (by simp))
      (ha _ (by simp)) (ha _ (by simp)) (ha _ (by simp)) (ha _ (by simp)),
    digits8_leNat (hb _ (by simp)) (hb _ (by simp)) (hb _ (by simp)) (hb _ (by simp))
      (hb _ (by simp)) (hb _ (by simp)) (hb _ (by simp)) (hb _ (by simp)),
    digits8_leNat (hc _ (by simp)) (hc _ (by simp)) (hc _ (by simp)) (hc _ (by simp))
      (hc _ (by simp)) (hc _ (by simp)) (hc _ (by simp)) (hc _ (by simp))]
  rfl

/-- **The pieces of an element whose limbs are the numbers of three runs of eight bytes.** -/
theorem elementPieces_ofDigits {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 c0 c1 c2 c3 c4 c5
    c6 c7 : ℕ}
    (ha : ∀ d ∈ [a0, a1, a2, a3, a4, a5, a6, a7], d < 256)
    (hb : ∀ d ∈ [b0, b1, b2, b3, b4, b5, b6, b7], d < 256)
    (hc : ∀ d ∈ [c0, c1, c2, c3, c4, c5, c6, c7], d < 256) :
    elementPieces (word (leNat [a0, a1, a2, a3, a4, a5, a6, a7])
        (leNat [b0, b1, b2, b3, b4, b5, b6, b7]) (leNat [c0, c1, c2, c3, c4, c5, c6, c7])) =
      [word (leNat [0, 0, c7, c6, c5, c4, c3, c2]) 0,
        word (leNat [c1, c0, b7, b6, b5, b4, b3, b2]) 0,
        word (leNat [b1, b0, a7, a6, a5, a4, a3, a2]) 0, word (leNat [a1, a0]) 0] := by
  rw [elementPieces_eq, elementDigits_ofDigits ha hb hc]
  rfl

end
end LeanVM.Guest.B1.Pcs
