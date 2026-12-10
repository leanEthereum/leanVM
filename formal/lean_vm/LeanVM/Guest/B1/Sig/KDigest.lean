/-
  LeanVM.Guest.B1.Sig.KDigest

  leanXMSS's message digest as one `KECCAK` row: the digest input `R ‖ P ‖ root ‖ M' ‖ BE_32(e)`,
  padded, from the claim's cells, the hinted randomizer and the leaf index's bytes.
-/

module

public import LeanVM.Guest.B1.Sig.KBlock
public import LeanVM.Guest.Core
public import Statement.LeanVmGuest
public import LeanVM.Guest.Word
import LeanVM.Parameters.MulN
import LeanVM.Parameters.MulNPoly
import LeanVM.Parameters.Field
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.List.GetD
import Mathlib.Tactic.IntervalCases

/-!
# The message digest's row

`verify_lean_xmss` (`lean_ethereum.py`) computes `D = Truncate_18(H(R ‖ P ‖ root ‖ M' ‖ BE_32(e)))`,
a 122-byte input, in one even row (`dig`, `w0`, `w1`, `trunc`) over the claim's cells `2` to `6`
(the claim's padded block `xBlock`, two lanes a cell, `xPair`), the frame's constant cell (the
block's lanes `8` and `9`), cell `7` plus the leaf index's bytes (`digCell7`) and lane `16`'s
closing byte, the capacity cells zero, taking `R` as its hinted value: its input is the digest
input's padded block (`keccakInput_digest`), and its two written cells hold `D`'s 18 bytes
(`digest_cells`). Any digest row, leanSPHINCS's `H_msg` too, reads the block its hinted value and
its cells spell (`keccakInput_dig`).

A product by `x^k` of a word of degree below `64 - k` is the shifted word (`ofBits_mul_two_pow`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Guest.Value.Keccak Polynomial

@[expose] public section

/-! ## Products by a power of `x` -/

private theorem bitsPoly_two_pow {k : ℕ} (hk : k < 64) : bitsPoly (2 ^ k) = X ^ k := by
  ext q
  rw [coeff_bitsPoly, coeff_X_pow, Nat.testBit_two_pow]
  by_cases h : q = k
  · subst h; simp [hk]
  · simp [h, Ne.symm h]

private theorem clmulN_two_pow {a k : ℕ} (hk : k < 64) (ha : a < 2 ^ (64 - k)) :
    clmulN a (2 ^ k) = a * 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  have ha' : a % w64 = a := Nat.mod_eq_of_lt (by rw [w64_eq]; calc a < 2 ^ (64 - k) := ha
    _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) (by omega))
  have hk' : 2 ^ k % w64 = 2 ^ k :=
    Nat.mod_eq_of_lt (by rw [w64_eq]; exact Nat.pow_lt_pow_right (by norm_num) hk)
  rw [testBit_clmulN, ha', hk', bitsPoly_two_pow hk, coeff_mul_X_pow', Nat.testBit_mul_two_pow]
  by_cases h : k ≤ i
  · rw [ite_eq_left h, coeff_bitsPoly]
    by_cases hb : a.testBit (i - k) = true
    · have : i - k < 64 := by
        by_contra hc
        have := Nat.testBit_lt_two_pow (show a < 2 ^ (i - k) from lt_of_lt_of_le ha
          (Nat.pow_le_pow_right (by norm_num) (by omega)))
        rw [this] at hb; exact absurd hb (by simp)
      simp [this, hb, h]
    · simp [hb, h]
  · simp [h]

/-- **A product by `x^k`, without reduction**: `a · x^k` for `a` of degree below `64 - k`. -/
theorem ofBits_mul_two_pow {a k : ℕ} (hk : k < 64) (ha : a < 2 ^ (64 - k)) :
    K.ofBits a * K.ofBits (2 ^ k) = K.ofBits (a * 2 ^ k) := by
  rw [← ofBits_mulN, mulN, clmulN_two_pow hk ha]
  have hlt : a * 2 ^ k < 2 ^ 64 := by
    calc a * 2 ^ k < 2 ^ (64 - k) * 2 ^ k := Nat.mul_lt_mul_of_pos_right ha (by positivity)
      _ = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
  have h0 : Nat.shiftRight (a * 2 ^ k) 64 = 0 := by
    show (a * 2 ^ k) >>> 64 = 0
    rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hlt
  have h1 : Nat.mod (a * 2 ^ k) w64 = a * 2 ^ k := Nat.mod_eq_of_lt (by rw [w64_eq]; exact hlt)
  rw [h0, h1]
  simp [reduceN, tailLowN, tailHighN]

/-! ## The leaf index's bytes in cell `7` -/

/-- The word `verify_lean_xmss` reads as the digest's cell `7`: the claim's cell `c7` plus the leaf
index's bytes (`leaf_bytes`), `his[3] · x^48`, `(his[2] + his[3] · x^8) · x^56`, and through `y`
`(his[1] + his[2] · x^8) + (his[0] + his[1] · x^8) · x^8`, in the program's order. -/
def digCell7 (c7 h0 h1 h2 h3 : E) : E :=
  c7 + (h3 * LeanVM.Guest.word (2 ^ 48) 0 +
      (h2 + h3 * LeanVM.Guest.word 256 0) * LeanVM.Guest.word (2 ^ 56) 0 +
    LeanVM.Guest.word 0 1 * ((h1 + h2 * LeanVM.Guest.word 256 0) +
      (h0 + h1 * LeanVM.Guest.word 256 0) * LeanVM.Guest.word 256 0))

/-- `h + b + h = b` in `K`. -/
theorem add_cancel_K (h b : K) : h + b + h = b := by
  show K.ofLane ((h.lane ^^^ b.lane) ^^^ h.lane) = b
  rw [UInt64.xor_comm, ← UInt64.xor_assoc, UInt64.xor_self, UInt64.zero_xor]

/-- `h + b + h = b` in `E`. -/
theorem add_cancel_E (h b : E) : h + b + h = b := by
  show E.ofLimbs (h.c0 + b.c0 + h.c0) (h.c1 + b.c1 + h.c1) = b
  rw [add_cancel_K, add_cancel_K]

/-- A window's pin, `his[w] = his[w + 1] · x^8 + b`: `his[w] + his[w + 1] · x^8` is `b`. -/
theorem pin_byte {hw hn : E} {b : ℕ}
    (h : hw = hn * LeanVM.Guest.word 256 0 + LeanVM.Guest.word b 0) :
    hw + hn * LeanVM.Guest.word 256 0 = LeanVM.Guest.word b 0 := by
  rw [h]; exact add_cancel_E _ _

theorem word_mul_word (a c : ℕ) :
    LeanVM.Guest.word a 0 * LeanVM.Guest.word c 0 = E.ofLimbs (K.ofBits a * K.ofBits c) 0 := by
  show E.ofLimbs (K.ofBits a * K.ofBits c + K.ofBits 0 * K.ofBits 0)
    (K.ofBits a * K.ofBits 0 + K.ofBits 0 * K.ofBits c + K.ofBits 0 * K.ofBits 0 * g) = _
  rw [show K.ofBits 0 = 0 from rfl]
  simp

theorem y_mul_low (t : K) : LeanVM.Guest.word 0 1 * E.ofLimbs t 0 = E.ofLimbs 0 t := by
  show E.ofLimbs (K.ofBits 0 * t + K.ofBits 1 * 0) (K.ofBits 0 * 0 + K.ofBits 1 * t + K.ofBits 1 * 0 * g) = _
  rw [show K.ofBits 0 = 0 from rfl, show K.ofBits 1 = 1 from rfl]
  simp

theorem ofLimbs_add (a b c d : K) : E.ofLimbs a b + E.ofLimbs c d = E.ofLimbs (a + c) (b + d) := rfl

theorem word_low (c : ℕ) : LeanVM.Guest.word c 0 = E.ofLimbs (K.ofBits c) 0 := rfl

/-- **Cell `7` with the windows' pins** (`his[w] = his[w + 1] · x^8 + b_w`, the top `his[3] = b_3`):
the claim's cell plus the bytes `b_3`, `b_2` at bytes `6`, `7` of its low limb and `b_1`, `b_0` at
bytes `0`, `1` of its high limb. -/
theorem digCell7_eq {c7 h0 h1 h2 h3 : E} {b0 b1 b2 b3 : ℕ} (hb0 : b0 < 256) (hb2 : b2 < 256)
    (hb3 : b3 < 256) (e3 : h3 = LeanVM.Guest.word b3 0)
    (e2 : h2 = h3 * LeanVM.Guest.word 256 0 + LeanVM.Guest.word b2 0)
    (e1 : h1 = h2 * LeanVM.Guest.word 256 0 + LeanVM.Guest.word b1 0)
    (e0 : h0 = h1 * LeanVM.Guest.word 256 0 + LeanVM.Guest.word b0 0) :
    digCell7 c7 h0 h1 h2 h3 = c7 + E.ofLimbs (K.ofBits (b3 * 2 ^ 48) + K.ofBits (b2 * 2 ^ 56))
      (K.ofBits b1 + K.ofBits (b0 * 2 ^ 8)) := by
  unfold digCell7
  rw [pin_byte e2, pin_byte e1, pin_byte e0, e3, word_mul_word, word_mul_word, word_mul_word,
    word_low b1, show (256 : ℕ) = 2 ^ 8 from rfl,
    ofBits_mul_two_pow (k := 48) (by norm_num) (by omega),
    ofBits_mul_two_pow (k := 56) (by norm_num) (by omega),
    ofBits_mul_two_pow (k := 8) (by norm_num) (by omega),
    ofLimbs_add (K.ofBits (b3 * 2 ^ 48)), ofLimbs_add (K.ofBits b1), show (0 : K) + 0 = 0 from add_zero 0,
    y_mul_low, ofLimbs_add (K.ofBits (b3 * 2 ^ 48) + K.ofBits (b2 * 2 ^ 56)) 0 0, add_zero, zero_add]

/-! ## The digest input's bytes -/

/-- The digest input between `R` and the index: `P ‖ root ‖ M'`, 100 bytes. -/
def digestMid (P : HashSig.PublicParameter) (root : HashSig.Digest) (M : HashSig.Message) :
    List UInt8 :=
  HashSig.littleEndianBytes 18 P ++ HashSig.littleEndianBytes 18 root ++ LeanXmss.framedMessage M

@[simp] theorem length_le18 {n : ℕ} (x : BitVec (8 * n)) : (HashSig.littleEndianBytes n x).length = n := by
  simp [HashSig.littleEndianBytes]

theorem length_framedMessage (M : HashSig.Message) : (LeanXmss.framedMessage M).length = 64 := by
  simp [LeanXmss.framedMessage, LeanXmss.context]

theorem getD_digestMid (P : HashSig.PublicParameter) (root : HashSig.Digest) (M : HashSig.Message)
    {j : ℕ} (hj : j < 100) :
    (digestMid P root M).getD j 0 =
      if j < 18 then (HashSig.littleEndianBytes 18 P).getD j 0
      else if j < 36 then (HashSig.littleEndianBytes 18 root).getD (j - 18) 0
      else (LeanXmss.framedMessage M).getD (j - 36) 0 := by
  have hP : (HashSig.littleEndianBytes 18 P).length = 18 := by simp [HashSig.littleEndianBytes]
  have hr : (HashSig.littleEndianBytes 18 root).length = 18 := by simp [HashSig.littleEndianBytes]
  unfold digestMid
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_append, hP, hr]
  by_cases h1 : j < 18
  · simp [h1, show j < 36 by omega]
  by_cases h2 : j < 36
  · simp [h1, h2]
  · simp [h1, h2]

theorem length_digestInput (R : HashSig.Randomizer) (P : HashSig.PublicParameter)
    (root : HashSig.Digest) (M : HashSig.Message) (k : LeanXmss.LeafIndex) :
    (LeanXmss.digestInput R P root M k).length = 122 := by
  simp [LeanXmss.digestInput, length_framedMessage, HashSig.bigEndianBytes, HashSig.littleEndianBytes]

theorem getD_digestInput (R : HashSig.Randomizer) (P : HashSig.PublicParameter)
    (root : HashSig.Digest) (M : HashSig.Message) (k : LeanXmss.LeafIndex) {j : ℕ} (hj : j < 122) :
    (LeanXmss.digestInput R P root M k).getD j 0 =
      if j < 18 then (HashSig.littleEndianBytes 18 R).getD j 0
      else if j < 118 then (digestMid P root M).getD (j - 18) 0
      else (HashSig.bigEndianBytes 4 (BitVec.ofNat 32 k.val)).getD (j - 118) 0 := by
  have e : LeanXmss.digestInput R P root M k = HashSig.littleEndianBytes 18 R ++ digestMid P root M ++
      HashSig.bigEndianBytes 4 (BitVec.ofNat 32 k.val) := by
    simp only [LeanXmss.digestInput, digestMid, List.append_assoc]
  have hm : (digestMid P root M).length = 100 := by
    simp [digestMid, length_framedMessage, HashSig.littleEndianBytes]
  have hR : (HashSig.littleEndianBytes 18 R).length = 18 := by simp [HashSig.littleEndianBytes]
  rw [e]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_append, hm, hR]
  by_cases h1 : j < 18
  · simp [h1, show j < 118 by omega]
  by_cases h2 : j < 118
  · simp [h1, h2]
  · simp [h1, h2]

/-- **Byte `j` of the digest input's padded block.** -/
theorem getD_padDigest (R : HashSig.Randomizer) (P : HashSig.PublicParameter)
    (root : HashSig.Digest) (M : HashSig.Message) (k : LeanXmss.LeafIndex) {j : ℕ} (hj : j < 136) :
    (padBlock (LeanXmss.digestInput R P root M k)).getD j 0 =
      if j < 18 then (HashSig.littleEndianBytes 18 R).getD j 0
      else if j < 118 then (digestMid P root M).getD (j - 18) 0
      else if j < 122 then (HashSig.bigEndianBytes 4 (BitVec.ofNat 32 k.val)).getD (j - 118) 0
      else if j = 122 then 1 else if j = 135 then 128 else 0 := by
  rw [padBlock_getD _ (by rw [length_digestInput]; omega) hj, length_digestInput]
  by_cases h : j < 122
  · rw [ite_eq_left h, getD_digestInput _ _ _ _ _ h]
    by_cases h1 : j < 18
    · simp [h1]
    · by_cases h2 : j < 118
      · simp [h1, h2]
      · simp [h1, h2, h]
  · rw [ite_eq_right h]
    simp [show ¬ j < 18 by omega, show ¬ j < 118 by omega, h]

/-- Byte `i < 18` of a number's 18 bytes. -/
theorem toNat_byte144 (N : Nat) {i : Nat} (hi : i < 18) :
    (UInt8.ofBitVec (@BitVec.extractLsb' (8 * 18) (8 * i) 8 (BitVec.ofNat (8 * 18) N))).toNat =
      N / 256 ^ i % 256 := by
  simp only [UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow]
  interval_cases i <;> omega

/-- **18 bytes read as a value and written back** are the bytes. -/
theorem le18_ofLE18 (v : List UInt8) (hv : v.length = 18) :
    HashSig.littleEndianBytes 18 (HashSig.ofLittleEndianBytes 18 v) = v := by
  apply List.ext_getElem (by simp [hv])
  intro i h1 h2
  simp only [length_le18] at h1
  simp only [HashSig.littleEndianBytes, HashSig.ofLittleEndianBytes, List.getElem_ofFn]
  apply UInt8.toNat_inj.mp
  refine (toNat_byte144 _ h1).trans ?_
  rw [foldr_div_mod, List.getD_eq_getElem _ _ (by omega)]

/-! ## The randomizer and the index -/

/-- The randomizer a row's 18-byte hinted value spells. -/
def rOf (v : List UInt8) : HashSig.Randomizer := HashSig.ofLittleEndianBytes 18 v

/-- Byte `j` of a 32-bit number's big-endian bytes. -/
theorem getD_be4 (n : ℕ) {j : ℕ} (hj : j < 4) :
    (HashSig.bigEndianBytes 4 (BitVec.ofNat 32 n)).getD j 0 = UInt8.ofNat (n / 256 ^ (3 - j)) := by
  rw [List.getD_eq_getElem _ _ (by simp [HashSig.bigEndianBytes, hj])]
  simp only [HashSig.bigEndianBytes, List.getElem_ofFn]
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofBitVec, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat,
    Nat.shiftRight_eq_div_pow, UInt8.toNat_ofNat']
  interval_cases j <;> omega

/-- The zero randomizer's bytes are zero. -/
theorem getD_le18_zero (j : ℕ) : (HashSig.littleEndianBytes 18 (0 : HashSig.Randomizer)).getD j 0 = 0 := by
  by_cases h : j < 18
  · interval_cases j <;> decide
  · rw [List.getD_eq_default _ _ (by simp [HashSig.littleEndianBytes]; omega)]

theorem getD_le18_zero' (j : ℕ) :
    (HashSig.littleEndianBytes 18 (0#HashSig.digestBits)).getD j 0 = 0 :=
  getD_le18_zero j

theorem le18_rOf (v : List UInt8) (hv : v.length = 18) : HashSig.littleEndianBytes 18 (rOf v) = v :=
  le18_ofLE18 v hv

/-- Byte `k` of a value's window `W_s`: the value's byte `s + k`, zero outside it. -/
theorem byteOf_valueWin (v : List UInt8) (s : Int) {k : ℕ} (hk : k < 8) :
    byteOf (valueWindow v s) k = if 0 ≤ s + k ∧ s + k < 18 then v.getD (s + k).toNat 0 else 0 := by
  unfold valueWindow
  rw [byteOf_littleEndianLane _ hk]
  simp [List.getD_eq_getElem?_getD, hk]

/-- The leaf index the four window bytes spell, most significant `b3`. -/
def idxOf (b0 b1 b2 b3 : ℕ) : ℕ := b0 + 256 * b1 + 65536 * b2 + 16777216 * b3

theorem idxOf_lt {b0 b1 b2 b3 : ℕ} (hb0 : b0 < 256) (hb1 : b1 < 256) (hb2 : b2 < 256)
    (hb3 : b3 < 256) : idxOf b0 b1 b2 b3 < LeanXmss.lifetime := by
  simp only [idxOf, LeanXmss.lifetime, LeanXmss.logLifetime]; omega

theorem limb0_ofLimbs (a b : K) : (E.ofLimbs a b).limb 0 = a := rfl

/-- Byte `k` of a byte placed at byte `m`. -/
theorem byteOf_ofNat_mul_pow (b m : ℕ) (hb : b < 256) (hm : m < 8) {k : ℕ} (hk : k < 8) :
    byteOf (UInt64.ofNat (b * 2 ^ (8 * m))) k = if k = m then UInt8.ofNat b else 0 := by
  rw [byteOf_ofNat' _ hk]
  apply UInt8.toNat_inj.mp
  split_ifs with h
  · subst h; simp only [UInt8.toNat_ofNat']
    interval_cases k <;> omega
  · simp only [UInt8.toNat_ofNat', UInt8.toNat_zero]
    interval_cases m <;> interval_cases k <;> omega

/-! ## The claim's block -/

/-- The claim's block: the digest input with `R` and the index zero, padded. -/
def xBlock (pk : LeanXmss.PublicKeyFields) (M : HashSig.Message) : List UInt8 :=
  padBlock (LeanXmss.claimDigestInput pk M)

/-- Lanes `a` and `a + 1` of the claim's block, as a cell. -/
def xPair (pk : LeanXmss.PublicKeyFields) (M : HashSig.Message) (a : ℕ) : E :=
  E.ofLimbs (K.ofLane (littleEndianLane (xBlock pk M) a)) (K.ofLane (littleEndianLane (xBlock pk M) (a + 1)))

/-- The claim's cell `i`, of the key's fields and the message. -/
def xClaimCell (pk : LeanXmss.PublicKeyFields) (M : HashSig.Message) (i : ℕ) : E :=
  (Node.packedClaimCells (HashSig.littleEndianBytes 18 pk.parameter)
    (LeanXmss.claimDigestInput pk M) 10).getD i 0

/-- **The claim's cells `2` to `7`** are its block's lanes `2` to `7` and `10` to `15`, two a cell. -/
theorem xClaimCell_pair (pk : LeanXmss.PublicKeyFields) (M : HashSig.Message) {i : ℕ} (hi : 2 ≤ i)
    (hi' : i < 8) : xClaimCell pk M i = xPair pk M (if i < 5 then 2 * i - 2 else 2 * i) := by
  have hl : (LeanXmss.claimDigestInput pk M).length < rate := by
    rw [LeanXmss.claimDigestInput, length_digestInput]; decide
  interval_cases i <;> simp [xClaimCell, Node.packedClaimCells, hl, xPair, xBlock]

/-- Bytes of the claim's block and a digest input's padded block agree outside `R` and the index. -/
theorem xBlock_getD (pk : LeanXmss.PublicKeyFields) (M : HashSig.Message) (R : HashSig.Randomizer)
    (k : LeanXmss.LeafIndex) {j : ℕ} (hj : j < 136) (h18 : 18 ≤ j) (he : j < 118 ∨ 122 ≤ j) :
    (xBlock pk M).getD j 0 =
      (padBlock (LeanXmss.digestInput R pk.parameter pk.root M k)).getD j 0 := by
  rw [xBlock, LeanXmss.claimDigestInput, getD_padDigest _ _ _ _ _ hj, getD_padDigest _ _ _ _ _ hj]
  rcases he with he | he
  · simp [show ¬ j < 18 by omega, he]
  · simp [show ¬ j < 18 by omega, show ¬ j < 118 by omega, show ¬ j < 122 by omega]

/-- Bytes `56` to `81` of the claim's block are the context's. -/
theorem getD_xBlock_ctx (pk : LeanXmss.PublicKeyFields) (M : HashSig.Message) {j : ℕ} (h1 : 56 ≤ j)
    (h2 : j < 82) : (xBlock pk M).getD j 0 = LeanXmss.context.getD (j - 56) 0 := by
  rw [xBlock, LeanXmss.claimDigestInput, getD_padDigest _ _ _ _ _ (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), getD_digestMid _ _ _ (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega)]
  have hc : LeanXmss.context.length = 26 := rfl
  unfold LeanXmss.framedMessage
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append, List.length_append, hc,
    List.length_cons, List.length_nil]
  rw [ite_eq_left (by omega), ite_eq_right (by omega), show j - 18 - 36 - (0 + 1 + 1) = j - 56 by omega]

/-- Lanes `3` to `13` of the claim's block are the digest input's. -/
theorem xBlock_lane (pk : LeanXmss.PublicKeyFields) (M : HashSig.Message) (R : HashSig.Randomizer)
    (k : LeanXmss.LeafIndex) {l : ℕ} (h3 : 3 ≤ l) (h13 : l ≤ 13) :
    littleEndianLane (xBlock pk M) l =
      littleEndianLane (padBlock (LeanXmss.digestInput R pk.parameter pk.root M k)) l := by
  apply eq_of_bytes; intro t ht
  rw [byteOf_lane _ _ ht, byteOf_lane _ _ ht, xBlock_getD pk M R k (by omega) (by omega) (by omega)]

/-- **An output's value is its first cell's bytes and the truncated second cell's two.** -/
theorem outputValue_cells (S : KeccakState) :
    outputValue S = (firstOutputCell S).toBytes ++ ((secondOutputCell true S).toBytes).take 2 := by
  simp only [outputValue, firstOutputCell, secondOutputCell, ite_true, E.toBytes, K.toBytes, ofK, E.limb]
  simp [wordBytes, List.range_succ]
  constructor
  · generalize (Keccak.lane S 2).toUInt8 = y
    revert y; decide
  · have h := byteOf_and (Keccak.lane S 2) 65535 1
    have e : (8 * 1 : ℕ).toUInt64 = 8 := rfl
    simp only [byteOf, e] at h
    rw [h]
    generalize (Keccak.lane S 2 >>> 8).toUInt8 = y
    revert y; decide

/-! ## The row -/

theorem flags_of_dig {f : KeccakFlags} (h : f.dig = true) :
    f.odd = false ∧ f.kp = false ∧ f.shift = none ∧ f.sw = none ∧ f.start = false ∧
      f.chain = false ∧ f.nodeL = false ∧ f.nodeR = false ∧ f.enc = false := by
  have hv := f.valid
  simp only [KeccakFlagBits.valid, h, List.count_cons, List.count_nil] at hv
  cases ho : f.odd <;> cases hk : f.kp <;> cases hs : f.start <;> cases hc : f.chain <;>
    cases hl : f.nodeL <;> cases hr : f.nodeR <;> cases he : f.enc <;>
    simp_all [Option.isNone_iff_eq_none]

/-- **A digest row**: `dig`, with no immediate, reads the block `D` whose first 18 bytes are its
hinted value, whose lane `2` past them is cell `1`'s low limb, whose lanes `3` to `16` are the
cells' in the even layout, the capacity cells zero. -/
theorem keccakInput_dig {f : KeccakFlags} (hd : f.dig = true) {cells : Fin 13 → E} {D v : List UInt8}
    (hR : ∀ i < 18, v.getD i 0 = D.getD i 0)
    (h2 : ∀ k < 8, byteOf ((cells 1).limb 0).lane k = if k < 2 then 0 else D.getD (16 + k) 0)
    (hmid : ∀ l, 3 ≤ l → l < 17 → evenLane cells l = littleEndianLane D l)
    (hcap : ∀ c : Fin 13, 9 ≤ c.val → cells c = 0) :
    keccakInput f cells (K.ofBits 0) v = some (xorRate zeroState D) := by
  obtain ⟨hodd, hkp, hsh, hsw, hs, hch, hl, hr, he⟩ := flags_of_dig hd
  have hl2 : Keccak.lane (Vector.ofFn fun l => evenLane cells l.val) 2 = ((cells 1).limb 0).lane := by
    simp [Keccak.lane, evenLane, laneCellIdx, laneLimb, laneLimbIdx]
  have hz : ((cells 1).limb 0).lane &&& 65535 = 0 := by
    apply eq_of_bytes; intro k hk
    rw [byteOf_and, h2 k hk]
    interval_cases k <;> simp
  simp only [keccakInput, hodd, hkp, hsh, hsw, hch, hl, hs, hr, he, hd, withImmediate_zero,
    stateOfCells_even, Bool.false_eq_true, Bool.or_false, Option.isSome_none, ↓reduceIte, hl2, hz]
  simp only [guard, ite_true, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq]
  apply Vector.ext; intro l hl
  simp only [Vector.getElem_set, Vector.getElem_ofFn, lane_xorRate_zero _ _ hl]
  by_cases h3 : 3 ≤ l
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases h17 : l < 17
    · rw [ite_eq_left h17, hmid l h3 h17]
    · rw [ite_eq_right h17, evenLane, dite_eq_left hl,
        hcap _ (nine_le_laneCellIdx false (by omega)), limb_zero]
      rfl
  have hR' : ∀ i < 18, v[i]?.getD 0 = D[i]?.getD 0 := by
    simpa [List.getD_eq_getElem?_getD] using hR
  interval_cases l <;> simp only [↓reduceIte, Nat.reduceEqDiff, Nat.reduceLT] <;>
    apply eq_of_bytes <;> intro t ht
  · rw [byteOf_valueWin _ _ ht, byteOf_lane _ _ ht]
    interval_cases t <;> simp [hR']
  · rw [byteOf_valueWin _ _ ht, byteOf_lane _ _ ht]
    interval_cases t <;> simp [hR']
  · rw [byteOf_or, byteOf_valueWin _ _ ht, byteOf_lane _ _ ht, h2 t ht]
    interval_cases t <;> simp [hR']

/-- **The digest's row**: `dig` in the even layout over the claim's cells `2` to `6`, the frame's
cell (the claim's block's lanes `8` and `9`), cell `7` with the windows' pins and lane `16`'s
closing byte, the capacity cells zero, takes the randomizer `R` (its hinted value) and reads the
padded block of `R ‖ P ‖ root ‖ M' ‖ BE_32(e)` for the index `e` the windows spell. -/
theorem keccakInput_digest {f : KeccakFlags} (hd : f.dig = true)
    (pk : LeanXmss.PublicKeyFields) (M : HashSig.Message) (c0 h0 h1 h2 h3 : E) {b0 b1 b2 b3 : ℕ}
    (hb0 : b0 < 256) (hb1 : b1 < 256) (hb2 : b2 < 256) (hb3 : b3 < 256)
    (e3 : h3 = LeanVM.Guest.word b3 0)
    (e2 : h2 = h3 * LeanVM.Guest.word 256 0 + LeanVM.Guest.word b2 0)
    (e1 : h1 = h2 * LeanVM.Guest.word 256 0 + LeanVM.Guest.word b1 0)
    (e0 : h0 = h1 * LeanVM.Guest.word 256 0 + LeanVM.Guest.word b0 0)
    (v : List UInt8) (hv : v.length = 18) :
    keccakInput f (Core.cellsOf f ([c0, xPair pk M 2, xPair pk M 4, xPair pk M 6, xPair pk M 8,
        xPair pk M 10, xPair pk M 12, digCell7 (xPair pk M 14) h0 h1 h2 h3,
        LeanVM.Guest.word (2 ^ 63) 0] ++ [0, 0, 0, 0])) (K.ofBits 0) v =
      some (xorRate zeroState (padBlock (LeanXmss.digestInput (rOf v) pk.parameter
        pk.root M ⟨idxOf b0 b1 b2 b3, idxOf_lt hb0 hb1 hb2 hb3⟩))) := by
  obtain ⟨hodd, hkp, hsh, hsw, hs, hch, hl, hr, he⟩ := flags_of_dig hd
  have hcells : ∀ L : List E, Core.cellsOf f (c0 :: L) = Core.cells13 (0 :: L) := by
    intro L; funext ⟨n, hn⟩
    rcases n with _ | n
    · simp [Core.cellsOf, KeccakFlagBits.unread, hd, Core.cells13]
    · simp [Core.cellsOf, KeccakFlagBits.unread, hs, Core.cells13]
  rw [List.cons_append, hcells, digCell7_eq hb0 hb2 hb3 e3 e2 e1 e0,
    show ∀ A B : K, xPair pk M 14 + E.ofLimbs A B =
      E.ofLimbs (K.ofLane (littleEndianLane (xBlock pk M) 14) + A)
        (K.ofLane (littleEndianLane (xBlock pk M) 15) + B) from fun _ _ => rfl]
  generalize hL14 : littleEndianLane (xBlock pk M) 14 = L14
  generalize hL15 : littleEndianLane (xBlock pk M) 15 = L15
  generalize hD : LeanXmss.digestInput (rOf v) pk.parameter pk.root M
    ⟨idxOf b0 b1 b2 b3, idxOf_lt hb0 hb1 hb2 hb3⟩ = D
  have hB : ∀ j < 136, (padBlock D).getD j 0 = _ := fun j hj => hD ▸ getD_padDigest _ _ _ _ _ hj
  have hsame : ∀ l, 3 ≤ l → l ≤ 13 → littleEndianLane (xBlock pk M) l = littleEndianLane (padBlock D) l :=
    fun l h3 h13 => hD ▸ xBlock_lane pk M _ _ h3 h13
  have hX : ∀ j, j < 136 → 18 ≤ j → (j < 118 ∨ 122 ≤ j) → (xBlock pk M).getD j 0 = (padBlock D).getD j 0 :=
    fun j hj h18 he => hD ▸ xBlock_getD pk M _ _ hj h18 he
  have hz : littleEndianLane (xBlock pk M) 2 &&& 65535 = 0 := by
    apply eq_of_bytes; intro t ht
    rw [byteOf_and, byteOf_lane _ _ ht, xBlock, LeanXmss.claimDigestInput,
      getD_padDigest _ _ _ _ _ (by omega)]
    interval_cases t <;> simp <;> decide
  obtain ⟨W, hW⟩ : ∃ W, Core.cells13 (0 :: ([xPair pk M 2, xPair pk M 4, xPair pk M 6, xPair pk M 8,
      xPair pk M 10, xPair pk M 12, E.ofLimbs
        (K.ofLane L14 + (K.ofBits (b3 * 2 ^ 48) + K.ofBits (b2 * 2 ^ 56)))
        (K.ofLane L15 + (K.ofBits b1 + K.ofBits (b0 * 2 ^ 8))),
      LeanVM.Guest.word (2 ^ 63) 0] ++ [0, 0, 0, 0])) = W := ⟨_, rfl⟩
  have h14 : evenLane W 14 = K.lane (K.ofLane L14 + (K.ofBits (b3 * 2 ^ 48) + K.ofBits (b2 * 2 ^ 56))) := by
    rw [← hW]; rfl
  have h15 : evenLane W 15 = K.lane (K.ofLane L15 + (K.ofBits b1 + K.ofBits (b0 * 2 ^ 8))) := by
    rw [← hW]; rfl
  have h16 : evenLane W 16 = UInt64.ofNat (2 ^ 63) := by rw [← hW]; rfl
  have hg2 : evenLane W 2 = littleEndianLane (xBlock pk M) 2 := by
    rw [← hW]; rfl
  rw [hW]
  simp only [keccakInput, hodd, hkp, hsh, hsw, hch, hl, hs, hr, he, hd, withImmediate_zero,
    stateOfCells_even, Bool.false_eq_true, Bool.or_false, Option.isSome_none, ↓reduceIte]
  have hg2' : Keccak.lane (Vector.ofFn fun l => evenLane W l.val) 2 = littleEndianLane (xBlock pk M) 2 := by
    simp [Keccak.lane, hg2]
  rw [hg2', hz]
  simp only [guard, ite_true, Option.pure_def, Option.bind_eq_bind, Option.bind_some, Option.some.injEq]
  apply Vector.ext; intro l hl
  simp only [Vector.getElem_set, Vector.getElem_ofFn, lane_xorRate_zero _ _ hl]
  have hR : ∀ t < 18, (padBlock D).getD t 0 = v.getD t 0 := by
    intro t ht
    rw [hB t (by omega), ite_eq_left ht, le18_rOf v hv]
  interval_cases l <;> simp only [↓reduceIte, Nat.reduceEqDiff, Nat.reduceLT]
  case «0» =>
    apply eq_of_bytes; intro t ht
    rw [byteOf_valueWin _ _ ht, byteOf_lane _ _ ht, hR (8 * 0 + t) (by omega)]
    interval_cases t <;> simp
  case «1» =>
    apply eq_of_bytes; intro t ht
    rw [byteOf_valueWin _ _ ht, byteOf_lane _ _ ht, hR (8 * 1 + t) (by omega)]
    interval_cases t <;> simp
  case «2» =>
    apply eq_of_bytes; intro t ht
    rw [byteOf_or, byteOf_valueWin _ _ ht, byteOf_lane _ _ ht, byteOf_lane _ _ ht]
    interval_cases t
    · rw [hR 16 (by omega), xBlock, LeanXmss.claimDigestInput, getD_padDigest _ _ _ _ _ (by omega),
        ite_eq_left (by omega), getD_le18_zero]
      simp
    · rw [hR 17 (by omega), xBlock, LeanXmss.claimDigestInput, getD_padDigest _ _ _ _ _ (by omega),
        ite_eq_left (by omega), getD_le18_zero]
      simp
    all_goals (rw [hX _ (by omega) (by omega) (by omega)]; simp)
  case «14» =>
    rw [h14, lane_add, lane_add, lane_ofLane, lane_ofBits, lane_ofBits,
      show b3 * 2 ^ 48 = b3 * 2 ^ (8 * 6) by norm_num, show b2 * 2 ^ 56 = b2 * 2 ^ (8 * 7) by norm_num]
    apply eq_of_bytes; intro t ht
    rw [byteOf_xor, byteOf_xor, ← hL14, byteOf_lane _ _ ht, byteOf_lane _ _ ht,
      byteOf_ofNat_mul_pow b3 6 hb3 (by norm_num) ht, byteOf_ofNat_mul_pow b2 7 hb2 (by norm_num) ht]
    interval_cases t
    all_goals first
      | (rw [hX _ (by omega) (by omega) (by omega)]; simp)
      | (rw [hB _ (by omega), xBlock, LeanXmss.claimDigestInput, getD_padDigest _ _ _ _ _ (by omega)]
         simp [-List.getD_eq_getElem?_getD, getD_be4]
         apply UInt8.toNat_inj.mp
         simp only [UInt8.toNat_ofNat', idxOf]
         omega)
  case «15» =>
    rw [h15, lane_add, lane_add, lane_ofLane, lane_ofBits, lane_ofBits,
      show b1 = b1 * 2 ^ (8 * 0) by norm_num, show b0 * 2 ^ 8 = b0 * 2 ^ (8 * 1) by norm_num]
    apply eq_of_bytes; intro t ht
    rw [byteOf_xor, byteOf_xor, ← hL15, byteOf_lane _ _ ht, byteOf_lane _ _ ht,
      byteOf_ofNat_mul_pow b1 0 hb1 (by norm_num) ht, byteOf_ofNat_mul_pow b0 1 hb0 (by norm_num) ht]
    interval_cases t
    all_goals first
      | (rw [hX _ (by omega) (by omega) (by omega)]; simp)
      | (rw [hB _ (by omega), xBlock, LeanXmss.claimDigestInput, getD_padDigest _ _ _ _ _ (by omega)]
         simp [-List.getD_eq_getElem?_getD, getD_be4]
         apply UInt8.toNat_inj.mp
         simp only [UInt8.toNat_ofNat', idxOf]
         omega)
  case «16» =>
    rw [h16]
    apply eq_of_bytes; intro t ht
    rw [byteOf_lane _ _ ht, hB _ (by omega), byteOf_ofNat' _ ht]
    interval_cases t <;> simp
  all_goals first
    | (rw [← hW]; simp [evenLane]; done)
    | (rw [← hW]; simp only [evenLane, Core.cells13, xPair, E.limb, laneLimb, laneLimbIdx, laneCellIdx]
       simp; done)
    | (rw [← hW]; simp only [evenLane, Core.cells13, xPair, E.limb, laneLimb, laneLimbIdx, laneCellIdx]
       simp; exact hsame _ (by omega) (by omega))

/-- **The digest's written cells hold the message digest's 18 bytes.** -/
theorem digest_cells (P : HashSig.PublicParameter) (root : HashSig.Digest) (key : LeanXmss.LeafIndex)
    (M : HashSig.Message) (R : HashSig.Randomizer) {S : KeccakState}
    (h : S = keccakF1600 (xorRate zeroState (padBlock (LeanXmss.digestInput R P root M key)))) :
    (firstOutputCell S).toBytes ++ ((secondOutputCell true S).toBytes).take 2 =
      HashSig.littleEndianBytes 18
        (Id.run (LeanXmss.Verification.messageDigest (m := Id) keccakF1600 P root key M R)) := by
  rw [← outputValue_cells, le18_messageDigest, h]

end
end LeanVM.Guest.B1.Sig
