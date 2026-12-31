/-
  LeanVM.Guest.B1.Sig.SpValues

  The words of leanSPHINCS's addresses: the numbers a hash's cells hold, as `XOR`s of the guest's
  constants and hinted cells, and the bytes of the prefix `P ‖ ADRS` they spell.
-/

module

public import LeanVM.Guest.B1.Sig.SharedSph
public import LeanVM.Guest.B1.Sig.SphincsRef
public import LeanVM.Guest.B1.Sig.Addr
import LeanVM.Core.Value.Tower
import LeanVM.Facts.Lanes
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The address words

Every word the guest sums is a number's (`eOfNat192`, `wordN`), a sum of words the `XOR` of their
numbers (`eOfNat192_xor`). A hash's prefix is `P ‖ ADRS`, and its words hold their bytes, when word
`0` is the number of `P`'s first sixteen bytes, word `1` that of its last four and the address up to
the key pair (`spWord1`) and word `2` `adrs_words(w2, w3)` (`thPre_adr`). `be4 v`, the number of `v`'s
four bytes big-endian, is additive over `XOR` (`be4_xor`), so the pieces of an index that the hints
hand over add up to it.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref LeanVM.Core.Value
  LeanVM.Core.Value.Keccak

@[expose] public section

/-! ## `XOR` of numbers -/

/-- A value below `2^s` and a multiple of `2^s` `XOR` to their sum. -/
theorem xor_lt_mul {s q r : ℕ} (hr : r < 2 ^ s) : r ^^^ 2 ^ s * q = r + 2 ^ s * q := by
  rw [Nat.xor_comm, two_pow_mul_xor hr, Nat.add_comm]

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

/-- The `j`-th byte of a number. -/
theorem byte_xor (a b j : ℕ) : (a ^^^ b) / 2 ^ j % 256 = a / 2 ^ j % 256 ^^^ b / 2 ^ j % 256 := by
  rw [show (256 : ℕ) = 2 ^ 8 from rfl, Nat.xor_div_two_pow, Nat.xor_mod_two_pow]

/-- **The number of a 32-bit value's four bytes, big endian**: `be4 v` is `v`'s bytes in reverse. -/
def be4 (v : ℕ) : ℕ := v / 2 ^ 24 % 256 + 2 ^ 8 * (v / 2 ^ 16 % 256 + 2 ^ 8 * (v / 2 ^ 8 % 256 + 2 ^ 8 * (v % 256)))

theorem be4_lt (v : ℕ) : be4 v < 2 ^ 32 := by
  unfold be4; omega

theorem be4_xor (a b : ℕ) : be4 (a ^^^ b) = be4 a ^^^ be4 b := by
  unfold be4
  have h0 : (a ^^^ b) % 256 = a % 256 ^^^ b % 256 := by simpa using byte_xor a b 0
  rw [byte_xor a b 24, byte_xor a b 16, byte_xor a b 8, h0, xor_nested, xor_nested, xor_nested]
  all_goals omega

/-! ## Words as numbers -/

/-- The word of two 64-bit limbs is their 128-bit number's. -/
theorem word_eq {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) : word a b = eOfNat192 (a + 2 ^ 64 * b) := by
  have e1 : (a + 2 ^ 64 * b) % 2 ^ 64 = a := by omega
  have e2 : (a + 2 ^ 64 * b) / 2 ^ 64 = b := by omega
  have e3 : (a + 2 ^ 64 * b) / 2 ^ 128 = 0 := by omega
  rw [eOfNat192, e2, e3, ← K.ofBits_mod (a + 2 ^ 64 * b), e1]
  rfl

theorem eOfNat192_limb2 {n : ℕ} (h : n < 2 ^ 128) : (eOfNat192 n).limb 2 = 0 := by
  rw [eOfNat192, ofLimbs_limb2, Nat.div_eq_of_lt h]
  rfl

theorem cellBytes_eOfNat192_lt {n : ℕ} (h : n < 2 ^ 128) : cellBytes (eOfNat192 n) = leBytes n 16 := by
  rw [cellBytes_eq_leBytes, cellNat_eOfNat192 h]

/-- **`y` times a `K` word** shifts its number by `64` bits. -/
theorem y_mul_eOfNat192 {N : ℕ} (h : N < 2 ^ 64) : y * eOfNat192 N = eOfNat192 (2 ^ 64 * N) := by
  rw [eOfNat192_two_pow_64_mul h, eOfNat192_of_lt h, eOfNat]
  have := ofK_add_y_mul_ofK 0 (K.ofBits N)
  rwa [ofK_zero, zero_add] at this

theorem leNat_nil : leNat ([] : List UInt8) = 0 := rfl

theorem leNat_append (a b : List UInt8) : leNat (a ++ b) = leNat a + 256 ^ a.length * leNat b := by
  induction a with
  | nil => simp [leNat]
  | cons x a ih =>
    rw [List.cons_append, leNat_cons, ih, leNat_cons, List.length_cons, pow_succ]
    ring

theorem toUInt8_toNat (n : ℕ) : n.toUInt8.toNat = n % 256 := toNat_uint8_ofNat n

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

@[simp] theorem spv_length_bigEndian' (w x : ℕ) : (HashSig.bigEndian w x).length = w := by
  simp [HashSig.bigEndian]

theorem wordN_zero : (0 : E) = wordN (adrsW 0 0) := by
  rw [show adrsW 0 0 = 0 from rfl, wordN_eq, eOfNat192_zero]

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

/-- The word of a byte string's number holds it. -/
theorem word_of_leNat {B : List UInt8} (hB : B.length ≤ 24) :
    WordHolds B.length (eOfNat192 (leNat B)) ∧ firstBytes B.length (eOfNat192 (leNat B)) = B :=
  ⟨wordHolds_eOfNat192 hB (leNat_lt B), by rw [firstBytes_eOfNat192 _ hB, leBytes_leNat]⟩

/-! ## Prefixes from an address's numbers -/

/-- A value below `2^8` is its own big-endian number's top byte. -/
theorem be4_small {v : ℕ} (h : v < 256) : be4 v = 2 ^ 24 * v := by
  unfold be4; omega

theorem be4_zero : be4 0 = 0 := by unfold be4; omega

/-- **A hash's word `1` as a number**: `P`'s last four bytes `p4`, the layer, the tree, the type and the
key pair, big endian. -/
def spWord1 (p4 layer tree type kp : ℕ) : ℕ :=
  p4 + 2 ^ 32 * layer + 2 ^ 72 * be4 tree + 2 ^ 104 * type + 2 ^ 112 * be4 kp

/-- **A prefix from its words' numbers**: word `0` is `P`'s first sixteen bytes, word `1` its last four
and the address up to the key pair, word `2` the address words. The words hold their bytes. -/
theorem thPre_adr {P : List UInt8} (hP : P.length = 20) {c0 t a : E} {layer tree type kp w2 w3 : ℕ}
    (hl : layer < 256) (ht32 : tree < 2 ^ 32) (hty : type < 256) (hw2 : w2 < 256)
    (hc0 : c0 = eOfNat192 (leNat P % 2 ^ 128))
    (ht : t = eOfNat192 (spWord1 (leNat P / 2 ^ 128) layer tree type kp)) (ha : a = wordN (adrsW w2 w3)) :
    ThHolds c0 t a ∧ thPre c0 t a = P ++ HashSig.address layer tree type kp w2 w3 := by
  obtain ⟨n0, n1⟩ := leNat_take_eq P (k := 16) (by omega)
  rw [show (256 : ℕ) ^ 16 = 2 ^ 128 by norm_num] at n0 n1
  have l0 : (P.take 16).length = 16 := by simp [hP]
  obtain ⟨B, hB⟩ : ∃ B, B = P.drop 16 ++ HashSig.bigEndian 1 layer ++ HashSig.bigEndian 8 tree ++
    HashSig.bigEndian 1 type ++ HashSig.bigEndian 4 kp := ⟨_, rfl⟩
  have l1 : B.length = 18 := by simp [hB, hP]
  have hN : spWord1 (leNat P / 2 ^ 128) layer tree type kp = leNat B := by
    simp only [hB, leNat_append, n1, List.length_append, List.length_drop, hP, spv_length_bigEndian',
      leNat_bigEndian_one, leNat_bigEndian_eight ht32, leNat_bigEndian_four, Nat.mod_eq_of_lt hl,
      Nat.mod_eq_of_lt hty, spWord1]
    norm_num
    ring
  have w0 := word_of_leNat (B := P.take 16) (by omega)
  have w1 := word_of_leNat (B := B) (by omega)
  rw [l0, n0, ← hc0] at w0
  rw [l1, ← hN, ← ht] at w1
  rw [ha]
  exact ⟨⟨w0.1, w1.1, adrsW_holds hw2 _⟩, thPre_address w0.2 (w1.2.trans hB) (adrsW_bytes hw2 _)⟩

/-! ## The index's pieces -/

/-- Top window `w`'s bits of the top leaf, at their place in it (`spTopBits`). -/
def topPart (top w : ℕ) : ℕ := top / 2 ^ (7 * w) % 2 ^ (7 - w / 2) * 2 ^ (7 * w)

/-- The top leaf's three windows' bits, disjoint, make it. -/
theorem top_xor {top : ℕ} (h : top < 2 ^ 20) :
    topPart top 0 ^^^ topPart top 1 ^^^ topPart top 2 = top := by
  have e0 : topPart top 0 < 2 ^ 7 := by unfold topPart; omega
  have e1 : topPart top 1 = 2 ^ 7 * (top / 2 ^ 7 % 2 ^ 7) := by unfold topPart; omega
  have e2 : topPart top 2 = 2 ^ 14 * (top / 2 ^ 14 % 2 ^ 6) := by unfold topPart; omega
  rw [e1, xor_lt_mul e0, e2, xor_lt_mul (by unfold topPart at *; omega)]
  unfold topPart
  omega

theorem spBeTree_eq (v : ℕ) : spBeTree v = 2 ^ 8 * be4 v := by unfold spBeTree be4; ring

/-- **What the hinted index pieces hold** (`sp_index`): the leaves, and per top window its parts of
the bottom tree's and the middle tree's bytes and of the top key pair's. -/
structure IdxHx (ρ : SphName → E) (l0 l1 top : ℕ) : Prop where
  h0 : ρ (.hx 0) = eOfNat192 l0
  h1 : ρ (.hx 1) = eOfNat192 l1
  tree : ∀ w < 3, ρ (.hx (2 + 4 * w)) = eOfNat192 (2 ^ 8 * be4 (32 * topPart top w))
  mid : ∀ w < 3, ρ (.hx (3 + 4 * w)) = eOfNat192 (2 ^ 8 * be4 (topPart top w))
  hi : ∀ w < 3, ρ (.hx (4 + 4 * w)) = eOfNat192 (topPart top w / 2 ^ 16 % 256 * 2 ^ 56)
  lo : ∀ w < 3, ρ (.hx (5 + 4 * w)) = eOfNat192 (topPart top w / 2 ^ 8 % 256 + topPart top w % 256 * 2 ^ 8)

variable {ρ : SphName → E}

/-- **The bottom tree's number**: the windows' parts and the middle leaf make `32 top + l1`. -/
theorem tree_xor {top l1 : ℕ} (ht : top < 2 ^ 20) (hl : l1 < 32) :
    2 ^ 8 * be4 (32 * topPart top 0) ^^^ 2 ^ 8 * be4 (32 * topPart top 1) ^^^ 2 ^ 8 * be4 (32 * topPart top 2) ^^^
      2 ^ 32 * l1 = 2 ^ 8 * be4 (32 * top + l1) := by
  have e : 2 ^ 32 * l1 = 2 ^ 8 * be4 l1 := by
    rw [be4_small (by omega)]; ring
  rw [e, ← mul_two_pow_xor, ← mul_two_pow_xor, ← mul_two_pow_xor, ← be4_xor, ← be4_xor, ← be4_xor,
    show 32 * topPart top 0 ^^^ 32 * topPart top 1 ^^^ 32 * topPart top 2 ^^^ l1 = 32 * top + l1 by
      rw [show (32 : ℕ) = 2 ^ 5 from rfl, ← mul_two_pow_xor, ← mul_two_pow_xor, top_xor ht, Nat.xor_comm,
        xor_lt_mul hl, Nat.add_comm]]

/-- **The middle tree's number**: the windows' parts make `top`. -/
theorem mid_xor {top : ℕ} (ht : top < 2 ^ 20) :
    2 ^ 8 * be4 (topPart top 0) ^^^ 2 ^ 8 * be4 (topPart top 1) ^^^ 2 ^ 8 * be4 (topPart top 2) =
      2 ^ 8 * be4 top := by
  rw [← mul_two_pow_xor, ← mul_two_pow_xor, ← be4_xor, ← be4_xor, top_xor ht]

/-- A byte of the top leaf's windows' parts. -/
theorem byte_parts {top : ℕ} (ht : top < 2 ^ 20) (j : ℕ) :
    topPart top 0 / 2 ^ j % 256 ^^^ topPart top 1 / 2 ^ j % 256 ^^^ topPart top 2 / 2 ^ j % 256 =
      top / 2 ^ j % 256 := by
  rw [← byte_xor, ← byte_xor, top_xor ht]

theorem eOfNat192_xor3 (a b c : ℕ) :
    eOfNat192 a + eOfNat192 b + eOfNat192 c = eOfNat192 (a ^^^ b ^^^ c) := by
  rw [eOfNat192_xor, eOfNat192_xor]

theorem word_eq0 {n : ℕ} (h : n < 2 ^ 64) : word n 0 = eOfNat192 n := by
  rw [word_eq h (by norm_num)]; simp

theorem word_mul_eOfNat192 {s v : ℕ} (h : 2 ^ s * v < 2 ^ 64) :
    word (2 ^ s) 0 * eOfNat192 v = eOfNat192 (2 ^ s * v) := by
  have hv : v < 2 ^ 64 := lt_of_le_of_lt (Nat.le_mul_of_pos_left v (Nat.two_pow_pos s)) h
  rw [eOfNat192_of_lt hv, eOfNat192_of_lt h]
  exact eOfNat_two_pow_mul h

/-- A constant `2^s` of any limb times a `K` word. -/
theorem wordN_mul_eOfNat192 {s v : ℕ} (hs : s < 192) (h : 2 ^ (s % 64) * v < 2 ^ 64) :
    wordN (2 ^ s) * eOfNat192 v = eOfNat192 (2 ^ s * v) := by
  have hv : v < 2 ^ 64 := lt_of_le_of_lt (Nat.le_mul_of_pos_left v (Nat.two_pow_pos _)) h
  rw [wordN_eq, eOfNat192_of_lt hv]
  exact coordBasis_mul_eOfNat hs h

theorem xor_pow {s r : ℕ} (hr : r < 2 ^ s) : r ^^^ 2 ^ s = r + 2 ^ s := by
  simpa using xor_lt_mul (s := s) (q := 1) hr

theorem hi_xor {top : ℕ} (ht : top < 2 ^ 20) :
    topPart top 0 / 2 ^ 16 % 256 * 2 ^ 56 ^^^ topPart top 1 / 2 ^ 16 % 256 * 2 ^ 56 ^^^
      topPart top 2 / 2 ^ 16 % 256 * 2 ^ 56 = top / 2 ^ 16 % 256 * 2 ^ 56 := by
  rw [Nat.mul_comm _ (2 ^ 56), Nat.mul_comm _ (2 ^ 56), Nat.mul_comm _ (2 ^ 56), Nat.mul_comm _ (2 ^ 56),
    ← mul_two_pow_xor, ← mul_two_pow_xor, byte_parts ht]

theorem lo_xor {top : ℕ} (ht : top < 2 ^ 20) :
    (topPart top 0 / 2 ^ 8 % 256 + topPart top 0 % 256 * 2 ^ 8) ^^^
      (topPart top 1 / 2 ^ 8 % 256 + topPart top 1 % 256 * 2 ^ 8) ^^^
      (topPart top 2 / 2 ^ 8 % 256 + topPart top 2 % 256 * 2 ^ 8) =
    top / 2 ^ 8 % 256 + top % 256 * 2 ^ 8 := by
  have b8 := byte_parts ht 8
  have b0 := byte_parts ht 0
  simp only [pow_zero, Nat.div_one] at b0
  have h0 : ∀ w, topPart top w / 2 ^ 8 % 256 < 2 ^ 8 := fun w => by omega
  rw [Nat.mul_comm _ (2 ^ 8), Nat.mul_comm _ (2 ^ 8), Nat.mul_comm _ (2 ^ 8), xor_nested (h0 0) (h0 1),
    xor_nested (Nat.xor_lt_two_pow (h0 0) (h0 1)) (h0 2), b8, b0, Nat.mul_comm (2 ^ 8)]

/-! ## Word `1` -/

/-- **A type's constant added to word `1`** at type zero. -/
theorem addType {p4 layer tree kp ty : ℕ} (hp : p4 < 2 ^ 32) (hl : layer < 256) (hty : ty < 256) :
    eOfNat192 (spWord1 p4 layer tree 0 kp) + wordN (ty * 2 ^ 104) = eOfNat192 (spWord1 p4 layer tree ty kp) := by
  have ht := be4_lt tree
  rw [wordN_eq, ← eOfNat192_xor]
  congr 1
  have e : spWord1 p4 layer tree 0 kp =
      (p4 + 2 ^ 32 * layer + 2 ^ 72 * be4 tree) + 2 ^ 104 * (2 ^ 8 * be4 kp) := by unfold spWord1; ring
  rw [e, show ty * 2 ^ 104 = 0 + 2 ^ 104 * ty by ring, xor_nested (by omega) (by positivity), Nat.xor_zero,
    Nat.xor_comm (2 ^ 8 * be4 kp), xor_lt_mul (by omega)]
  unfold spWord1
  ring

/-- **The bottom layer's word `1`** at key pair zero, `h[4] + y (hx[2] + hx[6] + hx[10] + x^32 hx[1])`:
the tree `32 top + l1`. -/
theorem tc0_eval {p4 l0 l1 top : ℕ} (hp4 : ρ (.h 4) = eOfNat192 p4) (hp : p4 < 2 ^ 32)
    (hx : IdxHx ρ l0 l1 top) (ht : top < 2 ^ 20) (hl : l1 < 32) :
    (spTc 0 : Tm SphName).eval ρ = eOfNat192 (spWord1 p4 0 (32 * top + l1) 0 0) := by
  have e : (spTc 0 : Tm SphName).eval ρ = ρ (.h 4) + y * (ρ (.hx 2) + ρ (.hx 6) + ρ (.hx 10) +
      word (2 ^ 32) 0 * ρ (.hx 1)) := rfl
  rw [e, hp4, hx.h1, (hx.tree 0 (by norm_num) : ρ (.hx 2) = _), (hx.tree 1 (by norm_num) : ρ (.hx 6) = _),
    (hx.tree 2 (by norm_num) : ρ (.hx 10) = _), word_mul_eOfNat192 (by omega), eOfNat192_xor3,
    ← eOfNat192_xor, tree_xor ht hl, y_mul_eOfNat192 (by have := be4_lt (32 * top + l1); omega),
    ← eOfNat192_xor, xor_lt_mul (by omega : p4 < 2 ^ 64), spWord1, be4_zero]
  congr 1
  ring

/-- **The middle layer's word `1`** at key pair zero, `h[4] + 2^32 + y (hx[3] + hx[7] + hx[11])`: the
tree `top`. -/
theorem tc1_eval {p4 l0 l1 top : ℕ} (hp4 : ρ (.h 4) = eOfNat192 p4) (hp : p4 < 2 ^ 32)
    (hx : IdxHx ρ l0 l1 top) (ht : top < 2 ^ 20) :
    (spTc 1 : Tm SphName).eval ρ = eOfNat192 (spWord1 p4 1 top 0 0) := by
  have e : (spTc 1 : Tm SphName).eval ρ = ρ (.h 4) + word (2 ^ 32) 0 +
      y * (ρ (.hx 3) + ρ (.hx 7) + ρ (.hx 11)) := rfl
  rw [e, hp4, word_eq0 (by norm_num), (hx.mid 0 (by norm_num) : ρ (.hx 3) = _),
    (hx.mid 1 (by norm_num) : ρ (.hx 7) = _), (hx.mid 2 (by norm_num) : ρ (.hx 11) = _),
    eOfNat192_xor3, mid_xor ht, y_mul_eOfNat192 (by have := be4_lt top; omega),
    eOfNat192_xor3, xor_pow (by omega), xor_lt_mul (by omega : p4 + 2 ^ 32 < 2 ^ 64), spWord1, be4_zero]
  congr 1
  ring

/-- A lower layer's key pair's word `1`: its leaf's byte in the top limb. -/
theorem tk_low {p4 l tree leaf : ℕ} (hp : p4 < 2 ^ 32) (hl : l < 256) (hleaf : leaf < 256) :
    eOfNat192 (spWord1 p4 l tree 0 0) + wordN (2 ^ 136) * eOfNat192 leaf =
      eOfNat192 (spWord1 p4 l tree 0 leaf) := by
  have ht := be4_lt tree
  rw [wordN_mul_eOfNat192 (by norm_num) (by norm_num; omega), ← eOfNat192_xor]
  unfold spWord1
  rw [be4_zero, be4_small hleaf, xor_lt_mul (by omega)]
  congr 1
  ring

/-- **The bottom layer's key pair's word `1`** (`tk0`). -/
theorem tk0_eval {p4 l0 l1 top : ℕ} (hp4 : ρ (.h 4) = eOfNat192 p4) (hp : p4 < 2 ^ 32)
    (hx : IdxHx ρ l0 l1 top) (ht : top < 2 ^ 20) (hl0 : l0 < 32) (hl : l1 < 32) :
    (spTk 0 : Tm SphName).eval ρ = eOfNat192 (spWord1 p4 0 (32 * top + l1) 0 l0) := by
  have e : (spTk 0 : Tm SphName).eval ρ = (spTc 0 : Tm SphName).eval ρ + wordN (2 ^ 136) * ρ (.hx 0) := rfl
  rw [e, tc0_eval hp4 hp hx ht hl, hx.h0, tk_low hp (by norm_num) (by omega)]

/-- **The middle layer's key pair's word `1`** (`tk1`). -/
theorem tk1_eval {p4 l0 l1 top : ℕ} (hp4 : ρ (.h 4) = eOfNat192 p4) (hp : p4 < 2 ^ 32)
    (hx : IdxHx ρ l0 l1 top) (ht : top < 2 ^ 20) (hl : l1 < 32) :
    (spTk 1 : Tm SphName).eval ρ = eOfNat192 (spWord1 p4 1 top 0 l1) := by
  have e : (spTk 1 : Tm SphName).eval ρ = (spTc 1 : Tm SphName).eval ρ + wordN (2 ^ 136) * ρ (.hx 1) := rfl
  rw [e, tc1_eval hp4 hp hx ht, hx.h1, tk_low hp (by norm_num) (by omega)]

/-- **The top layer's key pair's word `1`** (`tk2`), `h[4] + 2^33 + y (hx[4] + hx[8] + hx[12]) +
y^2 (hx[5] + hx[9] + hx[13])`: the tree `0` and the key pair `top`. -/
theorem tk2_eval {p4 l0 l1 top : ℕ} (hp4 : ρ (.h 4) = eOfNat192 p4) (hp : p4 < 2 ^ 32)
    (hx : IdxHx ρ l0 l1 top) (ht : top < 2 ^ 20) :
    (spTk 2 : Tm SphName).eval ρ = eOfNat192 (spWord1 p4 2 0 0 top) := by
  have e : (spTk 2 : Tm SphName).eval ρ = ρ (.h 4) + word (2 ^ 33) 0 +
      y * (ρ (.hx 4) + ρ (.hx 8) + ρ (.hx 12)) + wordN (2 ^ 128) * (ρ (.hx 5) + ρ (.hx 9) + ρ (.hx 13)) := rfl
  have hb : be4 top = 2 ^ 8 * (top / 2 ^ 16 % 256) + 2 ^ 16 * (top / 2 ^ 8 % 256 + top % 256 * 2 ^ 8) := by
    unfold be4; omega
  rw [e, hp4, word_eq0 (by norm_num), (hx.hi 0 (by norm_num) : ρ (.hx 4) = _),
    (hx.hi 1 (by norm_num) : ρ (.hx 8) = _), (hx.hi 2 (by norm_num) : ρ (.hx 12) = _),
    (hx.lo 0 (by norm_num) : ρ (.hx 5) = _), (hx.lo 1 (by norm_num) : ρ (.hx 9) = _),
    (hx.lo 2 (by norm_num) : ρ (.hx 13) = _), eOfNat192_xor3, eOfNat192_xor3, hi_xor ht, lo_xor ht,
    y_mul_eOfNat192 (by omega), wordN_mul_eOfNat192 (by norm_num) (by norm_num; omega), eOfNat192_xor3,
    show (2 : ℕ) ^ 33 = 2 ^ 32 * 2 from rfl, xor_lt_mul (by omega : p4 < 2 ^ 32), xor_lt_mul (by omega),
    ← eOfNat192_xor, xor_lt_mul (by omega), spWord1, be4_zero, hb]
  congr 1
  ring

theorem spForsType_eq : spForsType = 3 * 2 ^ 104 := rfl
theorem spRootsType_eq : spRootsType = 4 * 2 ^ 104 := rfl
theorem spTreeType_eq : spTreeType = 2 * 2 ^ 104 := rfl

theorem tf_eval {p4 l0 l1 top : ℕ} (hp4 : ρ (.h 4) = eOfNat192 p4) (hp : p4 < 2 ^ 32)
    (hx : IdxHx ρ l0 l1 top) (ht : top < 2 ^ 20) (hl0 : l0 < 32) (hl : l1 < 32) :
    (spTf : Tm SphName).eval ρ = eOfNat192 (spWord1 p4 0 (32 * top + l1) 3 l0) := by
  have e : (spTf : Tm SphName).eval ρ = (spTk 0 : Tm SphName).eval ρ + wordN spForsType := rfl
  rw [e, tk0_eval hp4 hp hx ht hl0 hl, spForsType_eq, addType hp (by norm_num) (by norm_num)]

theorem tr_eval {p4 l0 l1 top : ℕ} (hp4 : ρ (.h 4) = eOfNat192 p4) (hp : p4 < 2 ^ 32)
    (hx : IdxHx ρ l0 l1 top) (ht : top < 2 ^ 20) (hl0 : l0 < 32) (hl : l1 < 32) :
    (spTr : Tm SphName).eval ρ = eOfNat192 (spWord1 p4 0 (32 * top + l1) 4 l0) := by
  have e : (spTr : Tm SphName).eval ρ = (spTk 0 : Tm SphName).eval ρ + wordN spRootsType := rfl
  rw [e, tk0_eval hp4 hp hx ht hl0 hl, spRootsType_eq, addType hp (by norm_num) (by norm_num)]

theorem tl0_eval {p4 l0 l1 top : ℕ} (hp4 : ρ (.h 4) = eOfNat192 p4) (hp : p4 < 2 ^ 32)
    (hx : IdxHx ρ l0 l1 top) (ht : top < 2 ^ 20) (hl : l1 < 32) :
    (spTl 0 : Tm SphName).eval ρ = eOfNat192 (spWord1 p4 0 (32 * top + l1) 2 0) := by
  have e : (spTl 0 : Tm SphName).eval ρ = (spTc 0 : Tm SphName).eval ρ + wordN spTreeType := rfl
  rw [e, tc0_eval hp4 hp hx ht hl, spTreeType_eq, addType hp (by norm_num) (by norm_num)]

theorem tl1_eval {p4 l0 l1 top : ℕ} (hp4 : ρ (.h 4) = eOfNat192 p4) (hp : p4 < 2 ^ 32)
    (hx : IdxHx ρ l0 l1 top) (ht : top < 2 ^ 20) :
    (spTl 1 : Tm SphName).eval ρ = eOfNat192 (spWord1 p4 1 top 2 0) := by
  have e : (spTl 1 : Tm SphName).eval ρ = (spTc 1 : Tm SphName).eval ρ + wordN spTreeType := rfl
  rw [e, tc1_eval hp4 hp hx ht, spTreeType_eq, addType hp (by norm_num) (by norm_num)]

theorem tl2_eval {p4 : ℕ} (hp4 : ρ (.h 4) = eOfNat192 p4) (hp : p4 < 2 ^ 32) :
    (spTl 2 : Tm SphName).eval ρ = eOfNat192 (spWord1 p4 2 0 2 0) := by
  have e : (spTl 2 : Tm SphName).eval ρ = ρ (.h 4) + word (2 ^ 33) 0 + wordN spTreeType := rfl
  have h : p4 ^^^ 2 ^ 33 = spWord1 p4 2 0 0 0 := by
    rw [xor_pow (by omega), spWord1, be4_zero]; ring
  rw [e, hp4, word_eq0 (by norm_num), ← eOfNat192_xor, h, spTreeType_eq, addType hp (by norm_num) (by norm_num)]

/-! ## A node's address words -/

/-- `adrs_words(z, v)` from the parts of `v`: the words of an `XOR`'s parts add. -/
theorem adrsW_xor {z : ℕ} (hz : z < 256) (a b : ℕ) :
    wordN (adrsW 0 a) + wordN (adrsW z b) = wordN (adrsW z (a ^^^ b)) := by
  rw [adrsW_zero, wordN_adrsW hz, wordN_adrsW hz, beW_xor, ← wordN_add]
  ring

theorem indexWord_eq (v : ℕ) : Prover.indexWord v = wordN (adrsW 0 v) := by
  have h4 : beW v = 2 ^ 32 * be4 v := by unfold beW be4; ring
  have hb := be4_lt v
  rw [adrsW_zero, wordN_eq, h4, Prover.indexWord, sph_lowBytesWord_eq, List.take_of_length_le (by simp),
    leNat_append, leNat_bigEndian_four, List.length_replicate,
    show leNat (List.replicate 4 0) = 0 from rfl, show (256 : ℕ) ^ 4 = 2 ^ 32 by norm_num, zero_add,
    word_eq0 (by omega)]

/-- Three pieces: a multiple of `2^s`, a value below it, and the tree's high part. -/
theorem xor_pieces {s t h ch y : ℕ} (hy : y < 2 ^ s) (hh : h < 2 ^ (t - s)) (hst : s ≤ t) :
    2 ^ s * h ^^^ (2 ^ t * ch + y) = 2 ^ t * ch + 2 ^ s * h + y := by
  have hyt : y < 2 ^ t := lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) hst)
  have h2 : 2 ^ s * (h + 1) ≤ 2 ^ t := by
    rw [show t = s + (t - s) by omega, pow_add]; exact Nat.mul_le_mul_left _ hh
  rw [Nat.mul_succ] at h2
  have e1 : 2 ^ t * ch + y = 2 ^ t * ch ^^^ y := (two_pow_mul_xor hyt).symm
  have e2 : 2 ^ s * h ^^^ y = 2 ^ s * h + y := two_pow_mul_xor hy
  rw [e1, show 2 ^ s * h ^^^ (2 ^ t * ch ^^^ y) = 2 ^ t * ch ^^^ (2 ^ s * h ^^^ y) by ac_rfl, e2,
    two_pow_mul_xor (by omega)]
  ring

theorem spHeight_eq : spHeight = 10 := rfl

theorem spHalf_eq : spHalf = 5 := rfl

/-- **A FORS tree's low half and the high half's part**: node `z`'s index is the pieces' `XOR`. -/
theorem fors_xor {ch z b h : ℕ} (hz : z ≤ 5) (hb : b < 32) (hh : h < 32) :
    32 * h / 2 ^ z ^^^ (ch * 2 ^ (10 - z) + b / 2 ^ z) = ch * 2 ^ (10 - z) + (32 * h + b) / 2 ^ z := by
  have hpos : 0 < 2 ^ z := Nat.two_pow_pos z
  have e32 : 32 * h = 2 ^ z * (2 ^ (5 - z) * h) := by
    rw [← Nat.mul_assoc, ← pow_add, show z + (5 - z) = 5 by omega]
    norm_num
  have hbz : b / 2 ^ z < 2 ^ (5 - z) := by
    rw [Nat.div_lt_iff_lt_mul hpos, ← pow_add, show 5 - z + z = 5 by omega]
    omega
  have hhz : h < 2 ^ (10 - z - (5 - z)) := by
    rw [show 10 - z - (5 - z) = 5 by omega]; omega
  rw [e32, Nat.mul_div_cancel_left _ hpos, Nat.mul_add_div hpos, Nat.mul_comm ch,
    xor_pieces hbz hhz (by omega)]
  ring

/-- A high-half node's index, from the high half alone. -/
theorem fors_high_div {z b h : ℕ} (hz : 5 ≤ z) (hb : b < 32) :
    (32 * h + b) / 2 ^ z = h / 2 ^ (z - 5) := by
  rw [show z = 5 + (z - 5) by omega, pow_add, Nat.add_sub_cancel_left, ← Nat.div_div_eq_div_mul]
  congr 1
  omega

/-- **A FORS low node's address words**: the high half's part and the arm's constant. -/
theorem forsLow_a {ch z b h : ℕ} (hz : z ≤ 5) (hb : b < 32) (hh : h < 32)
    (hfq : ρ (.fq ch z) = Prover.indexWord (32 * h / 2 ^ z)) :
    (Tm.add (sv (.fq ch z)) (cn (adrsW z (ch * 2 ^ (spHeight - z) + b / 2 ^ z))) : Tm SphName).eval ρ =
      wordN (adrsW z (ch * 2 ^ (10 - z) + (32 * h + b) / 2 ^ z)) := by
  rw [spHeight_eq]
  show ρ (.fq ch z) + wordN _ = _
  rw [hfq, indexWord_eq, adrsW_xor (by omega), fors_xor hz hb hh]

/-- The hinted `Q` cells of the top windows (`sp_top_q`): cell `k` is window `1`'s part of the
nodes' indices `1` to `7`, then window `2`'s `1` to `14`. -/
def qH (top k : ℕ) : E :=
  Prover.indexWord (if k < 7 then topPart top 1 / 2 ^ (k + 1) else topPart top 2 / 2 ^ (k - 6))

/-- The top leaf's windows, shifted, `XOR` to the top leaf shifted. -/
theorem top_div {top : ℕ} (ht : top < 2 ^ 20) (z : ℕ) :
    topPart top 0 / 2 ^ z ^^^ topPart top 1 / 2 ^ z ^^^ topPart top 2 / 2 ^ z = top / 2 ^ z := by
  rw [← Nat.xor_div_two_pow, ← Nat.xor_div_two_pow, top_xor ht]

theorem topPart_div {top w r : ℕ} :
    topPart top w / 2 ^ (7 * w + r + 1) = top / 2 ^ (7 * w) % 2 ^ (7 - w / 2) / 2 ^ (r + 1) := by
  unfold topPart
  rw [show 2 ^ (7 * w + r + 1) = 2 ^ (r + 1) * 2 ^ (7 * w) by rw [← pow_add]; congr 1; omega]
  exact Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)

theorem topPart0_div {top z : ℕ} (hz : 7 ≤ z) : topPart top 0 / 2 ^ z = 0 := by
  have : topPart top 0 < 2 ^ 7 := by unfold topPart; omega
  exact Nat.div_eq_of_lt (lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) hz))

theorem topPart1_div {top z : ℕ} (hz : 14 ≤ z) : topPart top 1 / 2 ^ z = 0 := by
  have : topPart top 1 < 2 ^ 14 := by unfold topPart; omega
  exact Nat.div_eq_of_lt (lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) hz))

/-- **A top window's node's address words**: `adrs_words(z, b >> (r + 1))` plus the `Q` cells of the
windows above. -/
theorem topA {top w r b z : ℕ} (hw : w < 3) (hr : r < 7 - w / 2) (ht : top < 2 ^ 20)
    (hb : b = top / 2 ^ (7 * w) % 2 ^ (7 - w / 2)) (hz : z = spTopLo w + r + 1)
    (hq : ∀ k, ρ (.q k) = qH top k) :
    ((List.range' (w + 1) (2 - w)).foldl
      (fun acc u => Tm.add acc (sv (.q ((u - 1) * 7 + z - 1)))) (cn (adrsW z (b / 2 ^ (r + 1)))) :
        Tm SphName).eval ρ = wordN (adrsW z (top / 2 ^ z)) := by
  have hz' : z = 7 * w + r + 1 := hz
  have hY : b / 2 ^ (r + 1) = topPart top w / 2 ^ z := by
    rw [hb, hz']; exact (topPart_div (top := top) (w := w) (r := r)).symm
  have hz20 : z < 256 := by omega
  have hd := top_div ht z
  rw [hY]
  interval_cases w
  · rw [show List.range' (0 + 1) (2 - 0) = [1, 2] from rfl]
    simp only [List.foldl_cons, List.foldl_nil, Tm.eval]
    rw [hq, hq, show (1 - 1) * 7 + z - 1 = r by omega, show (2 - 1) * 7 + z - 1 = 7 + r by omega]
    have hr7 : r < 7 := by omega
    have hr7' : ¬ 7 + r < 7 := by omega
    simp only [qH, hr7, hr7', ↓reduceIte, indexWord_eq]
    rw [show r + 1 = z by omega, show 7 + r - 6 = z by omega, add_comm, add_comm (wordN (adrsW z _)),
      adrsW_xor hz20, adrsW_xor hz20, ← hd]
    congr 2
    ac_rfl
  · rw [show List.range' (1 + 1) (2 - 1) = [2] from rfl]
    simp only [List.foldl_cons, List.foldl_nil, Tm.eval]
    rw [hq, show (2 - 1) * 7 + z - 1 = 7 + (7 + r) by omega]
    have hr7' : ¬ 7 + (7 + r) < 7 := by omega
    simp only [qH, hr7', ↓reduceIte, indexWord_eq]
    rw [show 7 + (7 + r) - 6 = z by omega, add_comm, adrsW_xor hz20, ← hd, topPart0_div (by omega),
      Nat.zero_xor, Nat.xor_comm]
  · rw [show List.range' (2 + 1) (2 - 2) = [] from rfl]
    simp only [List.foldl_nil]
    show wordN _ = _
    rw [← hd, topPart0_div (by omega), topPart1_div (by omega), Nat.zero_xor, Nat.zero_xor]

end
end LeanVM.Guest.B1.Sig
