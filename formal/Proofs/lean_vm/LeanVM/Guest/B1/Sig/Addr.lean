/-
  LeanVM.Guest.B1.Sig.Addr

  The three words before an addressed hash's values as the schemes' `P ‖ A`, as numbers: what both
  schemes' rows read.
-/

module

public import LeanVM.Guest.B1.Sig.ClaimHint
import LeanVM.Core.Value.Tower
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A row's prefix as `P ‖ A`

A row's first `42` input bytes are `thPre c0 t a`: `P`'s first sixteen bytes; its last four, the
layer, the tree, the type and the key pair; the address words `w2` and `w3`, big endian. Given those
bytes they are `P ‖ address` (`thPre_address`, FIPS 205's `HashSig.address`).

The guest's words are words of numbers (`wordN n`, `eOfNat192 n`), and a sum of words is the word of the
numbers' `XOR` (`eOfNat192_xor`). Word `0` is the number of `P`'s first sixteen bytes (`word0_bytes`),
word `1` is `addrWord1` (`addrWord1_bytes`; a type's constant adds to it, `addType`) and word `2` is
`adrs_words(w2, w3)`, `adrsW` (`adrsW_bytes`): with these numbers the prefix is `P ‖ address`
(`thPre_adr`): what `HashWords` gives of the words of any hash of a key pair. `be4 v`, the number of `v`'s four bytes
big endian, is additive over `XOR` (`be4_xor`), so the pieces of an index that the arms and the hints hand over add up
to it (`wordN_adrsW_add`, `nodeAddr_word`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Core LeanVM.Guest LeanVM.Core.Value LeanVM.Core.Value.Keccak LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The prefix -/

/-- **A row's prefix is `P ‖ address`** when word `0` holds `P`'s first sixteen bytes, word `1` its
last four, the layer, the tree, the type and the key pair, and word `2` the words `w2` and `w3`. -/
theorem thPre_address {c0 t a : E} {P : List UInt8} {layer tree type keyPair w2 w3 : ℕ}
    (h0 : firstBytes 16 c0 = P.take 16)
    (h1 : firstBytes 18 t = P.drop 16 ++ HashSig.bigEndian 1 layer ++ HashSig.bigEndian 8 tree ++
      HashSig.bigEndian 1 type ++ HashSig.bigEndian 4 keyPair)
    (h2 : firstBytes 8 a = HashSig.bigEndian 4 w2 ++ HashSig.bigEndian 4 w3) :
    thPre c0 t a = P ++ HashSig.address layer tree type keyPair w2 w3 := by
  rw [thPre, h0, h1, h2, HashSig.address]
  conv_rhs => rw [← List.take_append_drop 16 P]
  simp only [List.append_assoc]

/-! ## `XOR` of numbers -/

/-- A value below `2^s` and a multiple of `2^s` `XOR` to their sum. -/
theorem xor_lt_mul {s q r : ℕ} (hr : r < 2 ^ s) : r ^^^ 2 ^ s * q = r + 2 ^ s * q := by
  rw [Nat.xor_comm, two_pow_mul_xor hr, Nat.add_comm]

theorem xor_pow {s r : ℕ} (hr : r < 2 ^ s) : r ^^^ 2 ^ s = r + 2 ^ s := by
  simpa using xor_lt_mul (s := s) (q := 1) hr

/-- `XOR` is additive on a multiple of `2^s`. -/
theorem mul_two_pow_xor (s a b : ℕ) : 2 ^ s * (a ^^^ b) = 2 ^ s * a ^^^ 2 ^ s * b := by
  have := Nat.shiftLeft_xor_distrib (a := a) (b := b) (i := s)
  simpa only [Nat.shiftLeft_eq, Nat.mul_comm] using this

/-- **Two numbers of a value below `2^s` and a multiple of `2^s` `XOR` fieldwise.** -/
theorem xor_nested {s q q' r r' : ℕ} (hr : r < 2 ^ s) (hr' : r' < 2 ^ s) :
    (r + 2 ^ s * q) ^^^ (r' + 2 ^ s * q') = (r ^^^ r') + 2 ^ s * (q ^^^ q') := by
  rw [Nat.add_comm r, Nat.add_comm r', ← two_pow_mul_xor hr, ← two_pow_mul_xor hr', mul_two_pow_xor,
    show 2 ^ s * q ^^^ r ^^^ (2 ^ s * q' ^^^ r') = (2 ^ s * q ^^^ 2 ^ s * q') ^^^ (r ^^^ r') by ac_rfl,
    ← mul_two_pow_xor, two_pow_mul_xor (Nat.xor_lt_two_pow hr hr'), Nat.add_comm]

/-- `XOR` acts on the bytes of a number. -/
theorem byte_xor (a b j : ℕ) : (a ^^^ b) / 2 ^ j % 256 = a / 2 ^ j % 256 ^^^ b / 2 ^ j % 256 := by
  rw [show (256 : ℕ) = 2 ^ 8 from rfl, Nat.xor_div_two_pow, Nat.xor_mod_two_pow]

/-! ## Numbers as words and bytes -/

theorem word_eq_eOfNat (n : ℕ) : word n 0 = eOfNat n := by
  rw [eOfNat_eq_ofLimbs]; rfl

theorem wordN_eq (n : ℕ) : wordN n = eOfNat192 n := by
  simp only [wordN, word, eOfNat192, K.ofBits_mod]

theorem wordN_add (a b : ℕ) : wordN a + wordN b = wordN (a ^^^ b) := by
  simp only [wordN_eq, eOfNat192_xor]

/-- The word of two 64-bit limbs is their 128-bit number's. -/
theorem word_eq {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : word a b = eOfNat192 (a + 2 ^ 64 * b) := by
  have e1 : (a + 2 ^ 64 * b) % 2 ^ 64 = a := by omega
  have e2 : (a + 2 ^ 64 * b) / 2 ^ 64 = b := by omega
  have e3 : (a + 2 ^ 64 * b) / 2 ^ 128 = 0 := by omega
  rw [eOfNat192, e2, e3, ← K.ofBits_mod (a + 2 ^ 64 * b), e1]
  rfl

theorem word_eq0 {n : ℕ} (h : n < 2 ^ 64) : word n 0 = eOfNat192 n := by
  rw [word_eq h (by norm_num)]; simp

theorem word_eq_wordN {n : ℕ} (h : n < 2 ^ 64) : word n 0 = wordN n := by rw [wordN_eq, word_eq0 h]

/-- **The first `k` bytes of the word of `n`.** -/
theorem firstBytes_wordN (n : ℕ) {k : ℕ} (hk : k ≤ 24) : firstBytes k (wordN n) = leBytes n k := by
  rw [wordN_eq, firstBytes_eOfNat192 n hk]

/-- The word of a number below `256^k` holds `k` bytes. -/
theorem wordHolds_wordN {n k : ℕ} (hk : k ≤ 24) (h : n < 256 ^ k) : WordHolds k (wordN n) := by
  rw [wordN_eq]
  exact wordHolds_eOfNat192 hk h

/-! ## Big-endian numbers -/

/-- **The number of a 32-bit value's four bytes, big endian**: `be4 v` is `v`'s bytes in reverse. -/
def be4 (v : ℕ) : ℕ := v / 2 ^ 24 % 256 + 2 ^ 8 * (v / 2 ^ 16 % 256 + 2 ^ 8 * (v / 2 ^ 8 % 256 + 2 ^ 8 * (v % 256)))

theorem be4_lt (v : ℕ) : be4 v < 2 ^ 32 := by
  unfold be4; omega

/-- **`BE32` is linear over `XOR`**: a permutation of the four low bytes. -/
theorem be4_xor (a b : ℕ) : be4 (a ^^^ b) = be4 a ^^^ be4 b := by
  unfold be4
  have h0 : (a ^^^ b) % 256 = a % 256 ^^^ b % 256 := by simpa using byte_xor a b 0
  rw [byte_xor a b 24, byte_xor a b 16, byte_xor a b 8, h0, xor_nested, xor_nested, xor_nested]
  all_goals omega

/-- A value below `2^8` is its own big-endian number's top byte. -/
theorem be4_small {v : ℕ} (h : v < 256) : be4 v = 2 ^ 24 * v := by
  unfold be4; omega

theorem be4_zero : be4 0 = 0 := by unfold be4; omega

theorem leNat_bigEndian_four (v : ℕ) : leNat (HashSig.bigEndian 4 v) = be4 v := by
  simp only [HashSig.bigEndian, List.range_succ, List.range_zero, List.nil_append, List.reverse_cons,
    List.reverse_nil, List.map_cons, List.map_nil, List.cons_append, leNat_cons, toUInt8_toNat, be4]
  simp only [leNat, List.foldr_nil, show (256 : ℕ) ^ 3 = 2 ^ 24 from rfl,
    show (256 : ℕ) ^ 2 = 2 ^ 16 from rfl, show (256 : ℕ) ^ 1 = 2 ^ 8 from rfl, pow_zero, Nat.div_one]
  omega

theorem leNat_bigEndian_one (x : ℕ) : leNat (HashSig.bigEndian 1 x) = x % 256 := by
  simp [HashSig.bigEndian, leNat]

theorem leNat_bigEndian_eight {x : ℕ} (h : x < 2 ^ 32) : leNat (HashSig.bigEndian 8 x) = 2 ^ 32 * be4 x := by
  simp only [HashSig.bigEndian, List.range_succ, List.range_zero, List.nil_append, List.reverse_cons,
    List.reverse_nil, List.map_cons, List.map_nil, List.cons_append, leNat_cons, toUInt8_toNat, be4]
  simp only [leNat, List.foldr_nil, show (256 : ℕ) ^ 7 = 2 ^ 56 from rfl,
    show (256 : ℕ) ^ 6 = 2 ^ 48 from rfl, show (256 : ℕ) ^ 5 = 2 ^ 40 from rfl,
    show (256 : ℕ) ^ 4 = 2 ^ 32 from rfl, show (256 : ℕ) ^ 3 = 2 ^ 24 from rfl,
    show (256 : ℕ) ^ 2 = 2 ^ 16 from rfl, show (256 : ℕ) ^ 1 = 2 ^ 8 from rfl, pow_zero, Nat.div_one]
  omega

/-! ## Words `0` and `1` -/

/-- The number of `P`'s last four bytes. -/
theorem leNat_high_lt {P : List UInt8} (hP : P.length = 20) : leNat P / 2 ^ 128 < 2 ^ 32 := by
  have := leNat_lt P
  rw [hP, show (256 : ℕ) ^ 20 = 2 ^ 160 by norm_num] at this
  omega

/-- **Word `0` of a hash**: the word of the number of `P`'s first sixteen bytes holds them. -/
theorem word0_bytes {P : List UInt8} (hP : P.length = 20) :
    WordHolds 16 (eOfNat192 (leNat P % 2 ^ 128)) ∧ firstBytes 16 (eOfNat192 (leNat P % 2 ^ 128)) = P.take 16 := by
  have h := word_of_leNat (B := P.take 16) (by simp)
  rwa [show (P.take 16).length = 16 by simp [hP], (leNat_take_eq P (k := 16) (by omega)).1,
    show (256 : ℕ) ^ 16 = 2 ^ 128 by norm_num] at h

/-- **A hash's word `1` as a number**: `P`'s last four bytes `p4`, the layer, the tree, the type and the
key pair, big endian. leanXMSS's hashes are at layer and tree zero. -/
def addrWord1 (p4 layer tree type kp : ℕ) : ℕ :=
  p4 + 2 ^ 32 * layer + 2 ^ 72 * be4 tree + 2 ^ 104 * type + 2 ^ 112 * be4 kp

theorem addrWord1_zero (p4 : ℕ) : addrWord1 p4 0 0 0 0 = p4 := by simp [addrWord1, be4_zero]

/-- **Word `1`'s bytes**: `P`'s last four, the layer, the tree, the type and the key pair. It holds no
other. -/
theorem addrWord1_bytes {p4 layer tree type : ℕ} (hp : p4 < 2 ^ 32) (hl : layer < 256) (ht : tree < 2 ^ 32)
    (hty : type < 256) (kp : ℕ) :
    WordHolds 18 (eOfNat192 (addrWord1 p4 layer tree type kp)) ∧
      firstBytes 18 (eOfNat192 (addrWord1 p4 layer tree type kp)) = leBytes p4 4 ++ HashSig.bigEndian 1 layer ++
        HashSig.bigEndian 8 tree ++ HashSig.bigEndian 1 type ++ HashSig.bigEndian 4 kp := by
  obtain ⟨B, hB⟩ : ∃ B, B = leBytes p4 4 ++ HashSig.bigEndian 1 layer ++ HashSig.bigEndian 8 tree ++
    HashSig.bigEndian 1 type ++ HashSig.bigEndian 4 kp := ⟨_, rfl⟩
  have hN : addrWord1 p4 layer tree type kp = leNat B := by
    simp only [hB, leNat_append, leNat_leBytes, Nat.mod_eq_of_lt (show p4 < 256 ^ 4 by omega), List.length_append,
      length_leBytes, length_bigEndian, leNat_bigEndian_one, leNat_bigEndian_eight ht, leNat_bigEndian_four,
      Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hty, addrWord1]
    norm_num
    ring
  have l1 : B.length = 18 := by simp [hB]
  have h := word_of_leNat (B := B) (by omega)
  rw [l1, ← hN] at h
  exact ⟨h.1, h.2.trans hB⟩

/-- **A type's constant added to word `1`** at type zero. -/
theorem addType {p4 layer tree kp ty : ℕ} (hp : p4 < 2 ^ 32) (hl : layer < 256) (hty : ty < 256) :
    eOfNat192 (addrWord1 p4 layer tree 0 kp) + wordN (ty * 2 ^ 104) = eOfNat192 (addrWord1 p4 layer tree ty kp) := by
  have ht := be4_lt tree
  rw [wordN_eq, ← eOfNat192_xor]
  congr 1
  have e : addrWord1 p4 layer tree 0 kp =
      (p4 + 2 ^ 32 * layer + 2 ^ 72 * be4 tree) + 2 ^ 104 * (2 ^ 8 * be4 kp) := by unfold addrWord1; ring
  rw [e, show ty * 2 ^ 104 = 0 + 2 ^ 104 * ty by ring, xor_nested (by omega) (by positivity), Nat.xor_zero,
    Nat.xor_comm (2 ^ 8 * be4 kp), xor_lt_mul (by omega)]
  unfold addrWord1
  ring

/-! ## Word `2` -/

/-- `adrs_words(z, v)` is `z x^24` and `BE32(v)` in the high half apart. -/
theorem adrsW_eq (z v : ℕ) : adrsW z v = z * 2 ^ 24 + 2 ^ 32 * be4 v := by
  simp only [adrsW, be4]
  ring

private theorem adrsW_word {z : ℕ} (hz : z < 256) (v : ℕ) : WordHolds 8 (wordN (adrsW z v)) ∧
    firstBytes 8 (wordN (adrsW z v)) = HashSig.bigEndian 4 z ++ HashSig.bigEndian 4 v := by
  have hN : adrsW z v = leNat (HashSig.bigEndian 4 z ++ HashSig.bigEndian 4 v) := by
    rw [leNat_append, leNat_bigEndian_four, leNat_bigEndian_four, length_bigEndian, be4_small hz, adrsW_eq]
    norm_num
    ring
  have h := word_of_leNat (B := HashSig.bigEndian 4 z ++ HashSig.bigEndian 4 v) (by simp)
  rwa [← hN, ← wordN_eq, show (HashSig.bigEndian 4 z ++ HashSig.bigEndian 4 v).length = 8 by simp] at h

/-- **Word `2` holds eight bytes.** -/
theorem adrsW_holds {z : ℕ} (hz : z < 256) (v : ℕ) : WordHolds 8 (wordN (adrsW z v)) := (adrsW_word hz v).1

/-- **Word `2`'s bytes**: `w2 = z`, `w3 = v`, big endian. -/
theorem adrsW_bytes {z : ℕ} (hz : z < 256) (v : ℕ) :
    firstBytes 8 (wordN (adrsW z v)) = HashSig.bigEndian 4 z ++ HashSig.bigEndian 4 v := (adrsW_word hz v).2

/-- **The hint `addressWord z v` is `adrs_words(z, v)`.** -/
theorem addressWord_eq {z : ℕ} (hz : z < 256) (v : ℕ) : Prover.addressWord z v = wordN (adrsW z v) := by
  have h1 := be4_lt v
  rw [wordN_eq, adrsW_eq, Prover.addressWord_low, lowBytesWord_eq_leNat, List.take_of_length_le (by simp), leNat_append,
    leNat_bigEndian_four, leNat_bigEndian_four, length_bigEndian, be4_small hz, show (256 : ℕ) ^ 4 = 2 ^ 32 by norm_num,
    word_eq0 (by omega), Nat.mul_comm z]

/-- **A node's address words are linear in the second**: an arm's constant and the hinted words that the
other arms pin add up to the node's. -/
theorem wordN_adrsW_add {z : ℕ} (hz : z < 256) (a b : ℕ) :
    wordN (adrsW z a) + wordN (adrsW 0 b) = wordN (adrsW z (a ^^^ b)) := by
  rw [wordN_add, adrsW_eq, adrsW_eq, adrsW_eq, xor_nested (by omega) (by norm_num), be4_xor, Nat.zero_mul,
    Nat.xor_zero]

/-- `wordN_adrsW_add`, `z` in the second part. -/
theorem wordN_adrsW_add' {z : ℕ} (hz : z < 256) (a b : ℕ) :
    wordN (adrsW 0 a) + wordN (adrsW z b) = wordN (adrsW z (a ^^^ b)) := by
  rw [add_comm, wordN_adrsW_add hz, Nat.xor_comm]

/-- **A row's prefix from its words' numbers**: word `0` is `P`'s first sixteen bytes, word `1` its last
four and the address up to the key pair, word `2` the address words. The words hold their bytes. -/
theorem thPre_adr {P : List UInt8} (hP : P.length = 20) {c0 t a : E} {layer tree type kp w2 w3 : ℕ}
    (hl : layer < 256) (ht32 : tree < 2 ^ 32) (hty : type < 256) (hw2 : w2 < 256)
    (hc0 : c0 = eOfNat192 (leNat P % 2 ^ 128))
    (ht : t = eOfNat192 (addrWord1 (leNat P / 2 ^ 128) layer tree type kp)) (ha : a = wordN (adrsW w2 w3)) :
    ThHolds c0 t a ∧ thPre c0 t a = P ++ HashSig.address layer tree type kp w2 w3 := by
  subst hc0 ht ha
  have w0 := word0_bytes hP
  have w1 := addrWord1_bytes (leNat_high_lt hP) hl ht32 hty kp
  have hd : leBytes (leNat P / 2 ^ 128) 4 = P.drop 16 := by
    have h := leBytes_leNat (P.drop 16)
    rwa [(leNat_take_eq P (k := 16) (by omega)).2, show (256 : ℕ) ^ 16 = 2 ^ 128 by norm_num, List.length_drop, hP] at h
  rw [hd] at w1
  exact ⟨⟨w0.1, w1.1, adrsW_holds hw2 _⟩, thPre_address w0.2 w1.2 (adrsW_bytes hw2 _)⟩

/-! ## A hash's first three words

Every addressed hash of a key pair reads the same word `0` and word `1` but for its type, which the row adds to a
word `1` of type zero. -/

/-- **Words `0` and `1` of a hash's prefix**, the type byte zero: `c0` is `P`'s first sixteen bytes, `t`
`P`'s last four, the layer, the tree, a zero byte and the key pair. -/
structure HashWords (c0 t : E) (P : List UInt8) (layer tree keyPair : ℕ) : Prop where
  len : P.length = 20
  layer_lt : layer < 256
  tree_lt : tree < 2 ^ 32
  c0 : c0 = eOfNat192 (leNat P % 2 ^ 128)
  t : t = eOfNat192 (addrWord1 (leNat P / 2 ^ 128) layer tree 0 keyPair)

section Cells

variable {c0 t : E} {P : List UInt8} {layer tree keyPair : ℕ}

/-- **A row's first three words**, of type `ty` and address words `z` and `v`, hold their bytes and spell
`P ‖ ADRS`. -/
theorem HashWords.row (h : HashWords c0 t P layer tree keyPair) {ty z : ℕ} (hty : ty < 256) (hz : z < 256) (v : ℕ) :
    ThHolds c0 (t + wordN (ty * 2 ^ 104)) (wordN (adrsW z v)) ∧
      thPre c0 (t + wordN (ty * 2 ^ 104)) (wordN (adrsW z v)) = P ++ HashSig.address layer tree ty keyPair z v :=
  thPre_adr h.len h.layer_lt h.tree_lt hty hz h.c0
    (by rw [h.t, addType (leNat_high_lt h.len) h.layer_lt hty]) rfl

/-- A type-`0` row's words, a chain's: word `1` alone. -/
theorem HashWords.row_chain (h : HashWords c0 t P layer tree keyPair) {z : ℕ} (hz : z < 256) (v : ℕ) :
    ThHolds c0 t (wordN (adrsW z v)) ∧
      thPre c0 t (wordN (adrsW z v)) = P ++ HashSig.address layer tree 0 keyPair z v :=
  thPre_adr h.len h.layer_lt h.tree_lt (by norm_num) hz h.c0 h.t rfl

/-- **The first three words of a hash whose address words are zero**: the encoding's, a key's. -/
theorem HashWords.row_zero (h : HashWords c0 t P layer tree keyPair) {ty : ℕ} (hty : ty < 256) :
    ThHolds c0 (t + wordN (ty * 2 ^ 104)) 0 ∧
      thPre c0 (t + wordN (ty * 2 ^ 104)) 0 = P ++ HashSig.address layer tree ty keyPair :=
  h.row hty (z := 0) (by norm_num) 0

end Cells

/-- **The hashes' words `0` and `1` from the hint**: word `0` as the guest sums it, and a word `1` that is the number
of `P`'s last four bytes, the layer, the tree and the key pair. -/
theorem Hint.Words.hashWords {h : Hint} {hv : ℕ → E} {r t : E} {rn layer tree kp : ℕ} (hw : h.Words hv r rn)
    (ho : h.Ok) (hl : layer < 256) (ht : tree < 2 ^ 32) (e : t = eOfNat192 (addrWord1 (h.p 4) layer tree 0 kp)) :
    HashWords (gc0 hv) t h.pBytes layer tree kp := by
  have hP := length_pBytes h
  have w0 := word0_bytes hP
  have h4 : h.p 4 = leNat h.pBytes / 2 ^ 128 := by
    have := (leNat_take_eq h.pBytes (k := 16) (by omega)).2
    rwa [pBytes_drop, leNat_leBytes, show (256 : ℕ) ^ 4 = 2 ^ 32 by norm_num, Nat.mod_eq_of_lt (ho.p 4 (by decide)),
      show (256 : ℕ) ^ 16 = 2 ^ 128 by norm_num] at this
  exact ⟨hP, hl, ht, (hw.gc0_holds ho).ext w0.1 ((hw.gc0_bytes ho).trans w0.2.symm), h4 ▸ e⟩

/-! ## A path's node -/

theorem idx_xor {k0 k1 k2 k3 : ℕ} (h0 : k0 < 256) (h1 : k1 < 256) (h2 : k2 < 256) :
    k0 + 2 ^ 8 * k1 + 2 ^ 16 * k2 + 2 ^ 24 * k3 =
      k0 ^^^ k1 * 2 ^ (8 * 1) ^^^ k2 * 2 ^ (8 * 2) ^^^ k3 * 2 ^ (8 * 3) := by
  rw [Nat.mul_comm k1, Nat.mul_comm k2, Nat.mul_comm k3, xor_lt_mul (s := 8 * 1) (q := k1) (by omega),
    xor_lt_mul (s := 8 * 2) (q := k2) (by omega), xor_lt_mul (s := 8 * 3) (q := k3) (by omega)]

/-- A number at bit `k`, shifted right by `z ≤ k`. -/
theorem mul_two_pow_div {c k z : ℕ} (h : z ≤ k) : c * 2 ^ k / 2 ^ z = c * 2 ^ (k - z) := by
  rw [show c * 2 ^ k = c * 2 ^ (k - z) * 2 ^ z by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h]]
  exact Nat.mul_div_cancel _ (Nat.two_pow_pos z)

/-- A number at bit `k`, shifted right past it. -/
theorem mul_two_pow_div_add (c k s : ℕ) : c * 2 ^ k / 2 ^ (k + s) = c / 2 ^ s := by
  rw [pow_add, Nat.mul_comm c, Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _)]

/-- Window `m`'s bits, shifted past a node above them: nothing. -/
theorem div_low {k m z : ℕ} (hk : k < 256) (hmz : 8 * m + 8 ≤ z) : k * 2 ^ (8 * m) / 2 ^ z = 0 := by
  apply Nat.div_eq_of_lt
  calc k * 2 ^ (8 * m) < 2 ^ 8 * 2 ^ (8 * m) := Nat.mul_lt_mul_of_pos_right hk (Nat.two_pow_pos _)
    _ = 2 ^ (8 * m + 8) := by rw [← pow_add, Nat.add_comm]
    _ ≤ 2 ^ z := Nat.pow_le_pow_right (by norm_num) hmz

/-- **A node's address word.** For node `z` of window `w`, `8 w < z ≤ 8 w + 8`, the leaf index `e` given as its windows
`b u = (e >> 8 u) % 256`, the parts of window `w`, the arm's constant, and of the windows above, the cells `q u`, add
up to the word of `adrs_words(z, e >> z)`. -/
theorem nodeAddr_word {b : ℕ → ℕ} (hb : ∀ u, u < 4 → b u < 256) {w z : ℕ} (hw : w < 4) (h1 : 8 * w < z)
    (h8 : z ≤ 8 * w + 8) {q : ℕ → E} (hq : ∀ u, w < u → u < 4 → q u = wordN (windowPart 4 8 u (b u) z)) :
    wordN (windowPart 4 8 w (b w) z) + ∑ u ∈ Finset.Ico (w + 1) 4, q u =
      wordN (adrsW z ((b 0 + 2 ^ 8 * b 1 + 2 ^ 16 * b 2 + 2 ^ 24 * b 3) / 2 ^ z)) := by
  have hz : z < 256 := by omega
  have h0 := hb 0 (by omega); have h1' := hb 1 (by omega); have h2 := hb 2 (by omega)
  -- the parts of the windows below are shifted out
  have hlow : ∀ u < w, b u * 2 ^ (8 * u) / 2 ^ z = 0 := fun u hu ↦ div_low (hb u (by omega)) (by omega)
  rw [idx_xor h0 h1' h2, show b 0 = b 0 * 2 ^ (8 * 0) by simp]
  simp only [Nat.xor_div_two_pow]
  interval_cases w
  · rw [show Finset.Ico (0 + 1) 4 = {1, 2, 3} by decide, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, hq 1 (by omega) (by omega), hq 2 (by omega) (by omega), hq 3 (by omega) (by omega),
      ← add_assoc, ← add_assoc]
    simp only [windowPart, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]
    rw [wordN_adrsW_add (by norm_num), wordN_adrsW_add (by norm_num), wordN_adrsW_add' hz]
  · rw [show Finset.Ico (1 + 1) 4 = {2, 3} by decide, Finset.sum_insert (by decide), Finset.sum_singleton,
      hq 2 (by omega) (by omega), hq 3 (by omega) (by omega), ← add_assoc, hlow 0 (by omega), Nat.zero_xor]
    simp only [windowPart, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]
    rw [wordN_adrsW_add (by norm_num), wordN_adrsW_add' hz]
  · rw [show Finset.Ico (2 + 1) 4 = {3} by decide, Finset.sum_singleton, hq 3 (by omega) (by omega),
      hlow 0 (by omega), hlow 1 (by omega), Nat.zero_xor, Nat.zero_xor]
    simp only [windowPart, Nat.reduceAdd, Nat.reduceEqDiff, ↓reduceIte]
    rw [wordN_adrsW_add' hz]
  · rw [Finset.Ico_self, Finset.sum_empty, add_zero, hlow 0 (by omega), hlow 1 (by omega), hlow 2 (by omega),
      Nat.zero_xor, Nat.zero_xor, Nat.zero_xor]
    rfl

/-! ## leanXMSS's word `1` -/

/-- The key pair's last two bytes as the guest's `kp`: byte `1` of the index low, byte `0` above. -/
def kpNum (e : ℕ) : ℕ := e / 2 ^ 8 % 2 ^ 8 + 2 ^ 8 * (e % 2 ^ 8)

/-- A key pair's big-endian number, its two high bytes apart. -/
theorem be4_eq_kpNum (e : ℕ) : be4 e = e / 2 ^ 24 % 256 + 2 ^ 8 * (e / 2 ^ 16 % 256) + 2 ^ 16 * kpNum e := by
  unfold be4 kpNum; omega

theorem kpNum_lt (e : ℕ) : kpNum e < 2 ^ 16 := by unfold kpNum; omega

/-- `x^s` as a word, `s < 64`. -/
theorem word_two_pow_eq_gen {s : ℕ} (hs : s < 64) : word (2 ^ s) 0 = gen ^ s := by
  rw [word_eq_eOfNat, gen_pow_eq_eOfNat hs]

/-- `(2^8 q + r) XOR 2^8 q = r`. -/
theorem xor_cancel_high (q r : ℕ) (hr : r < 2 ^ 8) : (2 ^ 8 * q + r) ^^^ 2 ^ 8 * q = r := by
  rw [← two_pow_mul_xor hr, Nat.xor_comm, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]

/-- **A byte of a hinted shift**: `x + x^8 (x >> 8)` is the low byte of `x`, in the field the shift
cancels the high part. -/
theorem byte_word {x : ℕ} (hx : x < 2 ^ 56) :
    word x 0 + gen ^ 8 * word (x / 2 ^ 8) 0 = word (x % 2 ^ 8) 0 := by
  rw [word_eq_eOfNat, word_eq_eOfNat, word_eq_eOfNat, gen_pow_eq_eOfNat (by norm_num),
    eOfNat_two_pow_mul (by omega), ← eOfNat_xor]
  congr 1
  have h := xor_cancel_high (x / 2 ^ 8) (x % 2 ^ 8) (Nat.mod_lt _ (by norm_num))
  rw [Nat.div_add_mod] at h
  exact h

/-- **The guest's `kp`**: `b1 + x^8 b0` over the hinted windows `his k = e >> 8 k`, `b1 = his 1 +
x^8 his 2` and `b0 = his 0 + x^8 his 1`, is the word of `kpNum e`. -/
theorem kp_word {e : ℕ} (he : e < 2 ^ 32) {his : ℕ → E}
    (hh : ∀ k, his k = word (e / 2 ^ (8 * k)) 0) :
    (his 1 + gen ^ 8 * his 2) + gen ^ 8 * (his 0 + gen ^ 8 * his 1) = wordN (kpNum e) := by
  have a0 : his 0 = word e 0 := by simp [hh]
  have a1 : his 1 = word (e / 2 ^ 8) 0 := by simp [hh]
  have a2 : his 2 = word (e / 2 ^ 8 / 2 ^ 8) 0 := by
    rw [hh, Nat.div_div_eq_div_mul]; norm_num
  have e1 : his 1 + gen ^ 8 * his 2 = word (e / 2 ^ 8 % 2 ^ 8) 0 := by
    rw [a1, a2]; exact byte_word (by omega)
  have e0 : his 0 + gen ^ 8 * his 1 = word (e % 2 ^ 8) 0 := by
    rw [a0, a1]; exact byte_word (by omega)
  have hx : (e / 2 ^ 8 % 2 ^ 8) ^^^ 2 ^ 8 * (e % 2 ^ 8) = kpNum e := by
    rw [Nat.xor_comm, two_pow_mul_xor (s := 8) (by omega), kpNum]; ring
  rw [e1, e0, word_eq_eOfNat, word_eq_eOfNat, gen_pow_eq_eOfNat (by norm_num),
    eOfNat_two_pow_mul (by omega), ← eOfNat_xor, hx, ← word_eq_eOfNat,
    word_eq_wordN (by unfold kpNum; omega)]

/-- **The key pair's word**: `tc = h4 + y (x^48 b3 + x^56 b2) + y^2 kp`, at type zero. -/
theorem tc_word {p4 : ℕ} (hp : p4 < 2 ^ 32) (e : ℕ) :
    word p4 0 + y * (gen ^ 48 * word (e / 2 ^ 24 % 256) 0 + gen ^ 56 * word (e / 2 ^ 16 % 256) 0) +
      word 0 0 1 * wordN (kpNum e) = eOfNat192 (addrWord1 p4 0 0 0 e) := by
  have h3 : e / 2 ^ 24 % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have h2 : e / 2 ^ 16 % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have hk := kpNum_lt e
  rw [y2_word, ← word_eq_wordN (by omega : kpNum e < 2 ^ 64), addrWord1, be4_zero, be4_eq_kpNum]
  generalize e / 2 ^ 24 % 256 = b3 at *
  generalize e / 2 ^ 16 % 256 = b2 at *
  generalize kpNum e = k at *
  rw [word_eq_eOfNat, word_eq_eOfNat, word_eq_eOfNat, word_eq_eOfNat, gen_pow_eq_eOfNat (by norm_num),
    gen_pow_eq_eOfNat (by norm_num), eOfNat_two_pow_mul (by omega), eOfNat_two_pow_mul (by omega),
    ← eOfNat_xor, Nat.xor_comm, two_pow_mul_xor (s := 56) (by omega),
    show eOfNat p4 = ofK (K.ofBits p4) from rfl, show eOfNat (2 ^ 56 * b2 + 2 ^ 48 * b3) =
      ofK (K.ofBits (2 ^ 56 * b2 + 2 ^ 48 * b3)) from rfl, show eOfNat k = ofK (K.ofBits k) from rfl,
    ofK_add_y_mul_ofK, add_y_mul_y_mul_ofK, ofLimbs_limb0, ofLimbs_limb1, ofLimbs_limb2, zero_add,
    ofLimbs_ofBits (by omega) (by omega)]
  congr 1
  ring

end
end LeanVM.Guest.B1.Sig
