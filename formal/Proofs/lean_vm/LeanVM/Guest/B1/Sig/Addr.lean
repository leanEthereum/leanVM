/-
  LeanVM.Guest.B1.Sig.Addr

  The three words before an addressed hash's values as the schemes' `P ‖ A`, and the words the
  leanXMSS guest builds them from.
-/

module

public import LeanVM.Guest.B1.Sig.ThRow
public import LeanVM.Guest.B1.Sig.Bytes
public import LeanVM.Guest.B1.Sig.WotsRef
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

The guest's words, as numbers (`wordN n`): word `1` at layer and tree zero, leanXMSS's (`tNum`,
`tNum_bytes`), and word `2`, a constant of the hash's place (`adrsW`, `adrsW_bytes`) or, on a path,
the arm's constant plus the hinted words of the windows above it (`nodeAddr_word`, `beW v` being the
guest's `adrs_words(0, v)`).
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

/-! ## Numbers as words and bytes -/

theorem word_eq_eOfNat (n : ℕ) : word n 0 = eOfNat n := by
  rw [eOfNat_eq_ofLimbs]; rfl

theorem wordN_eq (n : ℕ) : wordN n = eOfNat192 n := by
  simp only [wordN, word, eOfNat192, K.ofBits_mod]

theorem wordN_add (a b : ℕ) : wordN a + wordN b = wordN (a ^^^ b) := by
  simp only [wordN_eq, eOfNat192_xor]

theorem word_eq_wordN {n : ℕ} (h : n < 2 ^ 64) : word n 0 = wordN n := by
  rw [wordN_eq, eOfNat192_of_lt h, word_eq_eOfNat]

/-- **The first `k` bytes of the word of `n`.** -/
theorem firstBytes_wordN (n : ℕ) {k : ℕ} (hk : k ≤ 24) : firstBytes k (wordN n) = leBytes n k := by
  rw [wordN_eq, firstBytes_eOfNat192 n hk]

/-- The word of a number below `256^k` holds `k` bytes. -/
theorem wordHolds_wordN {n k : ℕ} (hk : k ≤ 24) (h : n < 256 ^ k) : WordHolds k (wordN n) := by
  rw [wordN_eq]
  exact wordHolds_eOfNat192 hk h

/-- The number of little-endian bytes. -/
def leNum : List ℕ → ℕ
  | [] => 0
  | b :: bs => b + 256 * leNum bs

theorem leBytes_leNum : ∀ {bs : List ℕ}, (∀ b ∈ bs, b < 256) →
    leBytes (leNum bs) bs.length = bs.map UInt8.ofNat
  | [], _ => rfl
  | b :: bs, h => by
    have hb := h b (List.mem_cons_self ..)
    rw [List.length_cons, Nat.add_comm, leNum, show 256 = 256 ^ 1 from rfl,
      leBytes_add_mul _ _ _ _ (by omega), leBytes_leNum fun x hx ↦ h x (List.mem_cons_of_mem _ hx)]
    simp [leBytes]

/-! ## Big-endian bytes -/

theorem bigEndian_one (x : ℕ) : HashSig.bigEndian 1 x = [(x / 256 ^ 0).toUInt8] := rfl

theorem bigEndian_four (x : ℕ) : HashSig.bigEndian 4 x =
    [(x / 256 ^ 3).toUInt8, (x / 256 ^ 2).toUInt8, (x / 256 ^ 1).toUInt8, (x / 256 ^ 0).toUInt8] :=
  rfl

theorem bigEndian_eight_zero : HashSig.bigEndian 8 0 = List.replicate 8 0 := by decide

theorem bigEndian_four_small {x : ℕ} (h : x < 256) :
    HashSig.bigEndian 4 x = [0, 0, 0, UInt8.ofNat x] := by
  rw [bigEndian_four]
  simp only [List.cons.injEq, and_true, Nat.toUInt8]
  refine ⟨?_, ?_, ?_, by norm_num⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp only [toNat_uint8_ofNat] <;> norm_num <;> omega

/-! ## The address words -/

/-- `adrs_words(0, v)`: `BE32(v)` at bits `32` to `64`. -/
def beW (v : ℕ) : ℕ :=
  v / 2 ^ 24 % 256 * 2 ^ 32 + v / 2 ^ 16 % 256 * 2 ^ 40 + v / 2 ^ 8 % 256 * 2 ^ 48 + v % 256 * 2 ^ 56

/-- Byte `k` of `v`. -/
abbrev bAt (v k : ℕ) : ℕ := v / 2 ^ (8 * k) % 256

theorem beW_horner (v : ℕ) :
    beW v = 2 ^ 32 * (2 ^ 8 * (2 ^ 8 * (2 ^ 8 * bAt v 0 + bAt v 1) + bAt v 2) + bAt v 3) := by
  simp only [beW, bAt]
  norm_num
  ring

theorem bAt_lt (v k : ℕ) : bAt v k < 2 ^ 8 := Nat.mod_lt _ (by norm_num)

theorem beW_lt (v : ℕ) : beW v < 2 ^ 64 := by
  have := bAt_lt v 0; have := bAt_lt v 1; have := bAt_lt v 2; have := bAt_lt v 3
  rw [beW_horner]
  omega

theorem beW_zero : beW 0 = 0 := rfl

theorem bAt_xor (a b k : ℕ) : bAt (a ^^^ b) k = bAt a k ^^^ bAt b k := by
  simp only [bAt, ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib,
    show (256 : ℕ) = 2 ^ 8 from rfl, Nat.xor_mod_two_pow]

theorem xor_split {s a b r r' : ℕ} (hr : r < 2 ^ s) (hr' : r' < 2 ^ s) :
    (2 ^ s * a + r) ^^^ (2 ^ s * b + r') = 2 ^ s * (a ^^^ b) + (r ^^^ r') := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hr, Nat.testBit_two_pow_mul_add _ hr',
    Nat.testBit_two_pow_mul_add _ (Nat.xor_lt_two_pow hr hr')]
  split <;> simp [Nat.testBit_xor]

theorem xor_mul_two_pow (s a b : ℕ) : 2 ^ s * a ^^^ 2 ^ s * b = 2 ^ s * (a ^^^ b) := by
  simpa using xor_split (s := s) (a := a) (b := b) (Nat.two_pow_pos s) (Nat.two_pow_pos s)

/-- **The word `BE32(v)` is linear over `XOR`**: a permutation of the four low bytes. -/
theorem beW_xor (a b : ℕ) : beW (a ^^^ b) = beW a ^^^ beW b := by
  rw [beW_horner, beW_horner a, beW_horner b, xor_mul_two_pow,
    xor_split (bAt_lt _ _) (bAt_lt _ _), xor_split (bAt_lt _ _) (bAt_lt _ _),
    xor_split (bAt_lt _ _) (bAt_lt _ _)]
  simp only [bAt_xor]

/-- A node's constant beside the word `BE32(v)`: their sum is their `XOR`. -/
theorem node_const_xor {z : ℕ} (hz : z < 256) (v : ℕ) : z * 2 ^ 24 + beW v = beW v ^^^ z * 2 ^ 24 := by
  rw [beW_horner, two_pow_mul_xor (s := 32) (by omega)]
  ring

/-! ## The key pair -/

/-- The key pair's last two bytes as the guest's `kp`: byte `1` of the index low, byte `0` above. -/
def kpNum (e : ℕ) : ℕ := e / 2 ^ 8 % 2 ^ 8 + 2 ^ 8 * (e % 2 ^ 8)

theorem kpNum_lt (e : ℕ) : kpNum e < 2 ^ 16 := by unfold kpNum; omega

theorem leBytes_one (x : ℕ) : leBytes x 1 = [UInt8.ofNat x] := by simp [leBytes]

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

/-! ## Word `1` of leanXMSS's hashes -/

/-- **Word `1` of a leanXMSS hash**, at layer and tree zero, as a number: `P`'s last four bytes `p4`,
the type `ty` and the key pair `e`, big endian. -/
def tNum (p4 ty e : ℕ) : ℕ :=
  p4 + 2 ^ 104 * ty + 2 ^ 112 * (e / 2 ^ 24 % 256) + 2 ^ 120 * (e / 2 ^ 16 % 256) + 2 ^ 128 * kpNum e

theorem tNum_lt {p4 ty : ℕ} (hp : p4 < 2 ^ 32) (hty : ty < 256) (e : ℕ) : tNum p4 ty e < 256 ^ 18 := by
  have := kpNum_lt e
  unfold tNum
  omega

/-- **The key pair's word**: `tc = h4 + y (x^48 b3 + x^56 b2) + y^2 kp`, at type zero. -/
theorem tNum_word {p4 : ℕ} (hp : p4 < 2 ^ 32) (e : ℕ) :
    word p4 0 + y * (gen ^ 48 * word (e / 2 ^ 24 % 256) 0 + gen ^ 56 * word (e / 2 ^ 16 % 256) 0) +
      word 0 0 1 * wordN (kpNum e) = wordN (tNum p4 0 e) := by
  have h3 : e / 2 ^ 24 % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have h2 : e / 2 ^ 16 % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have hk := kpNum_lt e
  have hy2 : word 0 0 1 = y * y := by rw [y_mul_y]; simp only [word, K.ofBits_zero, K.ofBits_one]
  rw [hy2, ← word_eq_wordN (by omega : kpNum e < 2 ^ 64)]
  unfold tNum
  generalize e / 2 ^ 24 % 256 = b3 at *
  generalize e / 2 ^ 16 % 256 = b2 at *
  generalize kpNum e = k at *
  rw [word_eq_eOfNat, word_eq_eOfNat, word_eq_eOfNat, word_eq_eOfNat, gen_pow_eq_eOfNat (by norm_num),
    gen_pow_eq_eOfNat (by norm_num), eOfNat_two_pow_mul (by omega), eOfNat_two_pow_mul (by omega),
    ← eOfNat_xor, Nat.xor_comm, two_pow_mul_xor (s := 56) (by omega),
    show eOfNat p4 = ofK (K.ofBits p4) from rfl, show eOfNat (2 ^ 56 * b2 + 2 ^ 48 * b3) =
      ofK (K.ofBits (2 ^ 56 * b2 + 2 ^ 48 * b3)) from rfl, show eOfNat k = ofK (K.ofBits k) from rfl,
    ofK_add_y_mul_ofK, add_y_mul_y_mul_ofK, wordN_eq, eOfNat192]
  simp only [ofLimbs_limb0, ofLimbs_limb1, ofLimbs_limb2, zero_add]
  rw [← K.ofBits_mod (p4 + _ + _ + _ + _), ← K.ofBits_mod ((p4 + _ + _ + _ + _) / 2 ^ 64)]
  congr 2 <;> omega

/-- **A type added to word `1`** at type zero (`tpk = tc + LX_LEAF_TYPE`). -/
theorem tNum_add_type {p4 ty : ℕ} (hp : p4 < 2 ^ 32) (hty : ty < 256) (e : ℕ) :
    wordN (tNum p4 0 e) + wordN (2 ^ 104 * ty) = wordN (tNum p4 ty e) := by
  rw [wordN_add]
  congr 1
  unfold tNum
  rw [show p4 + 2 ^ 104 * 0 + 2 ^ 112 * (e / 2 ^ 24 % 256) + 2 ^ 120 * (e / 2 ^ 16 % 256) + 2 ^ 128 * kpNum e =
      2 ^ 104 * (2 ^ 8 * (e / 2 ^ 24 % 256 + 2 ^ 8 * (e / 2 ^ 16 % 256) + 2 ^ 16 * kpNum e)) + p4 by ring,
    show 2 ^ 104 * ty = 2 ^ 104 * ty + 0 by ring, xor_split (by omega) (by positivity), Nat.xor_zero,
    two_pow_mul_xor (s := 8) (by omega)]
  ring

/-- **The nodes' word `1`**, at key pair zero (`tt = h4 + LX_NODE_TYPE`). -/
theorem tNum_zero {p4 ty : ℕ} (hp : p4 < 2 ^ 32) (hty : ty < 256) :
    word p4 0 + wordN (2 ^ 104 * ty) = wordN (tNum p4 ty 0) := by
  rw [← tNum_add_type hp hty, word_eq_wordN (by omega)]
  simp [tNum, kpNum]

/-- **Word `1` holds `18` bytes.** -/
theorem tNum_holds {p4 ty : ℕ} (hp : p4 < 2 ^ 32) (hty : ty < 256) (e : ℕ) :
    WordHolds 18 (wordN (tNum p4 ty e)) :=
  wordHolds_wordN (by norm_num) (tNum_lt hp hty e)

/-- **Word `1`'s bytes**: `P`'s last four, the layer and the tree zero, the type, the key pair. -/
theorem tNum_bytes {p4 ty : ℕ} (hp : p4 < 2 ^ 32) (hty : ty < 256) (e : ℕ) :
    firstBytes 18 (wordN (tNum p4 ty e)) = leBytes p4 4 ++ HashSig.bigEndian 1 0 ++ HashSig.bigEndian 8 0 ++
      HashSig.bigEndian 1 ty ++ HashSig.bigEndian 4 e := by
  have h3 : e / 2 ^ 24 % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have h2 : e / 2 ^ 16 % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have e1 : tNum p4 ty e = p4 + 256 ^ 4 * leNum [0, 0, 0, 0, 0, 0, 0, 0, 0, ty, e / 2 ^ 24 % 256,
      e / 2 ^ 16 % 256, e / 2 ^ 8 % 256, e % 256] := by
    simp only [tNum, kpNum, leNum]
    norm_num
    ring
  rw [firstBytes_wordN _ (by norm_num), e1, show 18 = 4 + 14 from rfl, leBytes_add_mul _ _ _ _ (by omega)]
  have h := leBytes_leNum (bs := [0, 0, 0, 0, 0, 0, 0, 0, 0, ty, e / 2 ^ 24 % 256, e / 2 ^ 16 % 256,
    e / 2 ^ 8 % 256, e % 256]) (by simp; omega)
  rw [show (14 : ℕ) = [0, 0, 0, 0, 0, 0, 0, 0, 0, ty, e / 2 ^ 24 % 256, e / 2 ^ 16 % 256,
    e / 2 ^ 8 % 256, e % 256].length from rfl, h, bigEndian_eight_zero, bigEndian_one, bigEndian_one,
    bigEndian_four]
  simp only [List.append_assoc, List.replicate, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.append_cancel_left_eq, List.cons.injEq, Nat.toUInt8, uint8_ofNat_eq_iff]
  norm_num

/-! ## Word `2` -/

theorem beW_dvd (v : ℕ) : ∃ m, beW v = 2 ^ 32 * m ∧ m < 2 ^ 32 :=
  ⟨_, beW_horner v, by have := bAt_lt v 0; have := bAt_lt v 1; have := bAt_lt v 2
                       have := bAt_lt v 3; omega⟩

/-- A node's constant and its `BE32(v)` are disjoint: their sum is below `2^64`. -/
theorem node_lt {z : ℕ} (hz : z < 256) (v : ℕ) : z * 2 ^ 24 + beW v < 2 ^ 64 := by
  obtain ⟨m, hm, hm'⟩ := beW_dvd v
  omega

theorem idx_xor {k0 k1 k2 k3 : ℕ} (h0 : k0 < 256) (h1 : k1 < 256) (h2 : k2 < 256) :
    k0 + 2 ^ 8 * k1 + 2 ^ 16 * k2 + 2 ^ 24 * k3 =
      2 ^ (8 * 3) * k3 ^^^ (2 ^ (8 * 2) * k2 ^^^ (2 ^ (8 * 1) * k1 ^^^ k0)) := by
  rw [show 2 ^ (8 * 3) = 2 ^ 24 from rfl, show 2 ^ (8 * 2) = 2 ^ 16 from rfl,
    show 2 ^ (8 * 1) = 2 ^ 8 from rfl, two_pow_mul_xor (s := 8) (q := k1) (by omega),
    two_pow_mul_xor (s := 16) (q := k2) (by omega), two_pow_mul_xor (s := 24) (q := k3) (by omega)]
  ring

/-- Window `m`'s bits, shifted past a node above them: nothing. -/
theorem div_low {k m z : ℕ} (hk : k < 256) (hmz : 8 * m + 8 ≤ z) : 2 ^ (8 * m) * k / 2 ^ z = 0 := by
  apply Nat.div_eq_of_lt
  calc 2 ^ (8 * m) * k < 2 ^ (8 * m) * 2 ^ 8 := Nat.mul_lt_mul_of_pos_left hk (Nat.two_pow_pos _)
    _ = 2 ^ (8 * m + 8) := (pow_add ..).symm
    _ ≤ 2 ^ z := Nat.pow_le_pow_right (by norm_num) hmz

/-- Window `w`'s own bits, shifted right past node `8 w + s`. -/
theorem div_own (k w s : ℕ) : 2 ^ (8 * w) * k / 2 ^ (8 * w + s) = k / 2 ^ s := by
  rw [pow_add, Nat.mul_div_mul_left _ _ (Nat.two_pow_pos _)]

/-- A window above node `z`: its bits shifted right by `z`. -/
theorem div_high (k u z : ℕ) (hz : z ≤ 8 * u) : 2 ^ (8 * u) * k / 2 ^ z = k * 2 ^ (8 * u - z) := by
  obtain ⟨d, hd⟩ : ∃ d, 8 * u = d + z := ⟨8 * u - z, by omega⟩
  rw [hd, Nat.add_sub_cancel, pow_add, mul_right_comm, Nat.mul_div_cancel _ (Nat.two_pow_pos z),
    mul_comm]

/-- `adrs_words(z, v)` is `z x^24` and the word `BE32(v)` apart: the two add. -/
theorem adrsW_eq (z v : ℕ) : adrsW z v = z * 2 ^ 24 + beW v := by
  simp only [adrsW, beW, Nat.add_assoc]

/-- The word `BE32(v)` is `adrs_words(0, v)`. -/
theorem adrsW_zero (v : ℕ) : adrsW 0 v = beW v := by rw [adrsW_eq, Nat.zero_mul, Nat.zero_add]

/-- The word of `adrs_words(z, v)`, as the sum of its two parts' words. -/
theorem wordN_adrsW {z : ℕ} (hz : z < 256) (v : ℕ) :
    wordN (adrsW z v) = wordN (z * 2 ^ 24) + wordN (beW v) := by
  rw [adrsW_eq, node_const_xor hz, ← wordN_add, add_comm]

/-- `nodeAddr_word`'s parts: the constant and the `BE32(v)` word as two words. -/
theorem nodeAddr_word_parts {b : ℕ → ℕ} (hb : ∀ u, u < 4 → b u < 256) {w s : ℕ} (hw : w < 4) (hs : s ≤ 8)
    {q : ℕ → E} (hq : ∀ u, w < u → u < 4 → q u = wordN (beW (b u * 2 ^ (8 * u - (8 * w + s))))) :
    wordN ((8 * w + s) * 2 ^ 40) + wordN (beW (b w / 2 ^ s)) + ∑ u ∈ Finset.Ico (w + 1) 4, q u =
      wordN ((8 * w + s) * 2 ^ 40 +
        beW ((b 0 + 2 ^ 8 * b 1 + 2 ^ 16 * b 2 + 2 ^ 24 * b 3) / 2 ^ (8 * w + s))) := by
  have hz : 8 * w + s < 256 := by omega
  have h0 := hb 0 (by omega); have h1 := hb 1 (by omega); have h2 := hb 2 (by omega)
  have h3 := hb 3 (by omega)
  have hd : (b 0 + 2 ^ 8 * b 1 + 2 ^ 16 * b 2 + 2 ^ 24 * b 3) / 2 ^ (8 * w + s) =
      2 ^ (8 * 3) * b 3 / 2 ^ (8 * w + s) ^^^ (2 ^ (8 * 2) * b 2 / 2 ^ (8 * w + s) ^^^
        (2 ^ (8 * 1) * b 1 / 2 ^ (8 * w + s) ^^^ b 0 / 2 ^ (8 * w + s))) := by
    rw [idx_xor h0 h1 h2]
    simp only [Nat.xor_div_two_pow]
  rw [node_const_xor hz, hd, beW_xor, beW_xor, beW_xor]
  have hlow : ∀ z, 8 ≤ z → b 0 / 2 ^ z = 0 := fun z hz ↦
    Nat.div_eq_of_lt (lt_of_lt_of_le h0 (by
      calc 256 = 2 ^ 8 := rfl
        _ ≤ 2 ^ z := Nat.pow_le_pow_right (by norm_num) hz))
  interval_cases w
  · rw [Finset.sum_Ico_eq_sum_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, Nat.reduceAdd]
    rw [hq 1 (by omega) (by omega), hq 2 (by omega) (by omega), hq 3 (by omega) (by omega)]
    simp only [wordN_add]
    refine congrArg wordN ?_
    rw [div_high (b 3) 3 _ (by omega), div_high (b 2) 2 _ (by omega), div_high (b 1) 1 _ (by omega),
      show b 0 / 2 ^ (8 * 0 + s) = b 0 / 2 ^ s by simp]
    ac_rfl
  · rw [Finset.sum_Ico_eq_sum_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, Nat.reduceAdd]
    rw [hq 2 (by omega) (by omega), hq 3 (by omega) (by omega)]
    simp only [wordN_add]
    refine congrArg wordN ?_
    rw [div_high (b 3) 3 _ (by omega), div_high (b 2) 2 _ (by omega), div_own, hlow _ (by omega)]
    simp only [beW_zero, Nat.xor_zero]
    ac_rfl
  · rw [Finset.sum_Ico_eq_sum_range]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceSub, Nat.reduceAdd]
    rw [hq 3 (by omega) (by omega)]
    simp only [wordN_add]
    refine congrArg wordN ?_
    rw [div_high (b 3) 3 _ (by omega), div_own, div_low h1 (by omega), hlow _ (by omega)]
    simp only [beW_zero, Nat.xor_zero]
    ac_rfl
  · simp only [Finset.Ico_self, Finset.sum_empty, add_zero, Nat.reduceAdd]
    simp only [wordN_add]
    refine congrArg wordN ?_
    rw [div_own, div_low h2 (by omega), div_low h1 (by omega), hlow _ (by omega)]
    simp only [beW_zero, Nat.xor_zero]
    ac_rfl

/-- **A node's address word.** For node `z = 8 w + s` (`1 ≤ s ≤ 8`), the leaf index `e` given as
its windows `b u = (e >> 8 u) % 256`, the arm's constant `adrs_words(z, b w >> s)` and the cells
`q u` of the windows above, each pinned to `adrs_words(0, b u 2^(8 u - z))`, add up to the word of
`adrs_words(z, e >> z)`, whose bytes are `BE32(z) BE32(e >> z)` (`adrsW_bytes`). -/
theorem nodeAddr_word {b : ℕ → ℕ} (hb : ∀ u, u < 4 → b u < 256) {w s : ℕ} (hw : w < 4) (hs : s ≤ 8)
    {q : ℕ → E} (hq : ∀ u, w < u → u < 4 → q u = wordN (beW (b u * 2 ^ (8 * u - (8 * w + s))))) :
    wordN (adrsW (8 * w + s) (b w / 2 ^ s)) + ∑ u ∈ Finset.Ico (w + 1) 4, q u =
      wordN (adrsW (8 * w + s)
        ((b 0 + 2 ^ 8 * b 1 + 2 ^ 16 * b 2 + 2 ^ 24 * b 3) / 2 ^ (8 * w + s))) := by
  rw [wordN_adrsW (z := 8 * w + s) (by omega) (b w / 2 ^ s), adrsW_eq]
  exact nodeAddr_word_parts hb hw hs hq

/-- **Word `2` holds eight bytes.** -/
theorem adrsW_holds {z : ℕ} (hz : z < 256) (v : ℕ) : WordHolds 8 (wordN (adrsW z v)) :=
  wordHolds_wordN (by norm_num) (by rw [adrsW_eq]; have := node_lt hz v; norm_num at this ⊢; omega)

/-- **Word `2`'s bytes**: `w2 = z`, `w3 = v`, big endian. -/
theorem adrsW_bytes {z : ℕ} (hz : z < 256) (v : ℕ) :
    firstBytes 8 (wordN (adrsW z v)) = HashSig.bigEndian 4 z ++ HashSig.bigEndian 4 v := by
  have : adrsW z v = leNum [0, 0, 0, z, v / 2 ^ 24 % 256, v / 2 ^ 16 % 256, v / 2 ^ 8 % 256, v % 256] := by
    simp only [adrsW, leNum]
    norm_num
    ring
  rw [firstBytes_wordN _ (by norm_num), this, show (8 : ℕ) = [0, 0, 0, z, v / 2 ^ 24 % 256, v / 2 ^ 16 % 256,
      v / 2 ^ 8 % 256, v % 256].length from rfl, leBytes_leNum (by simp; omega), bigEndian_four_small hz,
    bigEndian_four]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq,
    Nat.toUInt8, uint8_ofNat_eq_iff]
  norm_num

end
end LeanVM.Guest.B1.Sig
