/-
  LeanVM.Guest.B1.Sig.SpValues

  The words of leanSPHINCS's addresses: the numbers a hash's cells hold, as `XOR`s of the guest's
  constants and hinted cells, and the bytes of the prefix `P ‖ ADRS` they spell.
-/

module

public import LeanVM.Guest.B1.Sig.SharedSph
public import LeanVM.Guest.B1.Sig.SphincsRef
import LeanVM.Guest.Value.Tower
import LeanVM.Facts.Lanes
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The address words

Every word the guest sums is a 192-bit number's (`eOfNat192`), a sum of words the `XOR` of their
numbers (`eOfNat192_xor`), and a cell's bytes the little-endian bytes of its number
(`cellBytes_eOfNat192`). A hash's prefix `thPre c0 t a` is `P ‖ ADRS` exactly when the three
cells' numbers make the number of those 42 bytes (`thPre_of_nums`); `be4 v`, the number of `v`'s
four bytes big-endian, carries a number into the address (`adrNum_eq`), and is additive over
`XOR` (`be4_xor`), so the pieces of an index the hints hand over add up to it.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref LeanVM.Guest.Value
  LeanVM.Guest.Value.Keccak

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

/-- A 128-bit constant's word is the number's. -/
theorem wordN_eq {n : ℕ} (h : n < 2 ^ 128) : wordN n = eOfNat192 n := by
  rw [wordN, word, eOfNat192, Nat.div_eq_of_lt h, K.ofBits_mod]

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

theorem cellBytes_eOfNat192 {n : ℕ} (h : n < 2 ^ 128) : cellBytes (eOfNat192 n) = leBytes n 16 := by
  rw [cellBytes_eq_leBytes, cellNat_eOfNat192 h]

/-- **`y` times a `K` word** shifts its number by `64` bits. -/
theorem y_mul_eOfNat192 {N : ℕ} (h : N < 2 ^ 64) : y * eOfNat192 N = eOfNat192 (2 ^ 64 * N) := by
  rw [eOfNat192_two_pow_64_mul h, eOfNat192_of_lt h, eOfNat]
  have := ofK_add_y_mul_ofK 0 (K.ofBits N)
  rwa [ofK_zero, zero_add] at this

theorem yW_eq : yW = y := rfl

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

@[simp] theorem length_bigEndian' (w x : ℕ) : (HashSig.bigEndian w x).length = w := by
  simp [HashSig.bigEndian]

/-- **The number of an address's 22 bytes**, the layer and the type below `2^8`, the tree below
`2^32`. -/
theorem leNat_address {layer tree type kp w2 w3 : ℕ} (hl : layer < 256) (ht : tree < 2 ^ 32)
    (hty : type < 256) :
    leNat (HashSig.address layer tree type kp w2 w3) =
      layer + 2 ^ 40 * be4 tree + 2 ^ 72 * type + 2 ^ 80 * be4 kp + 2 ^ 112 * be4 w2 + 2 ^ 144 * be4 w3 := by
  simp only [HashSig.address, leNat_append, length_bigEndian', Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hty,
    leNat_bigEndian_one, leNat_bigEndian_eight ht, leNat_bigEndian_four]
  norm_num
  ring

theorem leBytes_take (n : ℕ) {j k : ℕ} (h : j ≤ k) : (leBytes n k).take j = leBytes n j := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  simp only [List.getElem_take, getElem_leBytes]

/-- Three cells' bytes: the numbers of two cells and of a cell's first ten bytes are one number's
42 bytes. -/
theorem leBytes_three {Nc Nt Na : ℕ} (hc : Nc < 2 ^ 128) (ht : Nt < 2 ^ 128) (_ha : Na < 2 ^ 80) :
    leBytes Nc 16 ++ leBytes Nt 16 ++ leBytes Na 10 = leBytes (Nc + 2 ^ 128 * Nt + 2 ^ 256 * Na) 42 := by
  have e1 := leBytes_append (Nc + 2 ^ 128 * Nt + 2 ^ 256 * Na) 16 26
  have e2 := leBytes_append ((Nc + 2 ^ 128 * Nt + 2 ^ 256 * Na) / 256 ^ 16) 16 10
  rw [show 16 + 26 = 42 from rfl] at e1
  rw [show 16 + 10 = 26 from rfl] at e2
  rw [← e1, ← e2]
  have h256 : (256 : ℕ) ^ 16 = 2 ^ 128 := by norm_num
  have a0 : leBytes (Nc + 2 ^ 128 * Nt + 2 ^ 256 * Na) 16 = leBytes Nc 16 := by
    rw [← leBytes_mod _ 16, h256]
    congr 1
    omega
  have a1 : leBytes ((Nc + 2 ^ 128 * Nt + 2 ^ 256 * Na) / 256 ^ 16) 16 = leBytes Nt 16 := by
    rw [← leBytes_mod _ 16, h256]
    congr 1
    omega
  have a2 : leBytes ((Nc + 2 ^ 128 * Nt + 2 ^ 256 * Na) / 256 ^ 16 / 256 ^ 16) 10 = leBytes Na 10 := by
    rw [h256]
    congr 1
    omega
  rw [a0, a1, a2, List.append_assoc]

/-- **A prefix from three cells' numbers**: when the cells hold numbers whose three-cell number is
that of `P ‖ ADRS`'s 42 bytes. -/
theorem thPre_of_nums {c0 t a : E} {Nc Nt Na : ℕ} {B : List UInt8} (hc : c0 = eOfNat192 Nc)
    (ht : t = eOfNat192 Nt) (ha : a = eOfNat192 Na) (hNc : Nc < 2 ^ 128) (hNt : Nt < 2 ^ 128)
    (hNa : Na < 2 ^ 80) (hB : B.length = 42) (hM : Nc + 2 ^ 128 * Nt + 2 ^ 256 * Na = leNat B) :
    thPre c0 t a = B := by
  have hNa' : Na < 2 ^ 128 := lt_of_lt_of_le hNa (Nat.pow_le_pow_right (by norm_num) (by norm_num))
  have hA : (K.toBytes (a.limb 0)).length = 8 := by rw [kBytes_eq]; simp
  have e10 : K.toBytes (a.limb 0) ++ (K.toBytes (a.limb 1)).take 2 = (cellBytes a).take 10 := by
    rw [cellBytes, List.take_append, List.take_of_length_le (l := K.toBytes (a.limb 0)) (by omega), hA]
  have e : thPre c0 t a = leBytes Nc 16 ++ leBytes Nt 16 ++ leBytes Na 10 := by
    rw [show thPre c0 t a = cellBytes c0 ++ cellBytes t ++ (cellBytes a).take 10 by
      rw [thPre, ← e10, List.append_assoc (cellBytes c0 ++ cellBytes t)], hc, ht, ha,
      cellBytes_eOfNat192 hNc, cellBytes_eOfNat192 hNt, cellBytes_eOfNat192 hNa',
      leBytes_take Na (show 10 ≤ 16 by omega)]
  rw [e, leBytes_three hNc hNt hNa, hM, ← hB]
  exact leBytes_leNat B

/-! ## Prefixes from an address's number -/

/-- A value below `2^8` is its own big-endian number's top byte. -/
theorem be4_small {v : ℕ} (h : v < 256) : be4 v = 2 ^ 24 * v := by
  unfold be4; omega

theorem be4_zero : be4 0 = 0 := by unfold be4; omega

/-- **The address's number**: its 22 bytes little-endian, the layer, the tree, the type, the key
pair and the two words. -/
def spAdr (layer tree type kp w2 w3 : ℕ) : ℕ :=
  layer + 2 ^ 40 * be4 tree + 2 ^ 72 * type + 2 ^ 80 * be4 kp + 2 ^ 112 * be4 w2 + 2 ^ 144 * be4 w3

theorem leNat_address' {layer tree type kp w2 w3 : ℕ} (hl : layer < 256) (ht : tree < 2 ^ 32)
    (hty : type < 256) :
    leNat (HashSig.address layer tree type kp w2 w3) = spAdr layer tree type kp w2 w3 :=
  leNat_address hl ht hty

theorem spAdr_lt (layer tree type kp w2 w3 : ℕ) (hl : layer < 256) (hty : type < 256) :
    spAdr layer tree type kp w2 w3 < 2 ^ 176 := by
  have := be4_lt tree
  have := be4_lt kp
  have := be4_lt w2
  have := be4_lt w3
  unfold spAdr
  omega

/-- **A prefix from the numbers of its cells**: the cell `c0` is `P`'s first sixteen bytes, `t` its
last four and the address's first twelve, `a` the address's last ten. -/
theorem thPre_adr {P : List UInt8} (hP : P.length = 20) {c0 t a : E} {layer tree type kp w2 w3 : ℕ}
    (hl : layer < 256) (ht32 : tree < 2 ^ 32) (hty : type < 256)
    (hc0 : c0 = eOfNat192 (leNat P % 2 ^ 128))
    (ht : t = eOfNat192 (leNat P / 2 ^ 128 + 2 ^ 32 * (spAdr layer tree type kp w2 w3 % 2 ^ 96)))
    (ha : a = eOfNat192 (spAdr layer tree type kp w2 w3 / 2 ^ 96)) :
    thPre c0 t a = P ++ HashSig.address layer tree type kp w2 w3 := by
  have hA := spAdr_lt layer tree type kp w2 w3 hl hty
  have hPl : leNat P < 2 ^ 160 := by
    have := leNat_lt P
    rwa [hP, show (256 : ℕ) ^ 20 = 2 ^ 160 by norm_num] at this
  have hAl : (HashSig.address layer tree type kp w2 w3).length = 22 := by simp [HashSig.address]
  refine thPre_of_nums hc0 ht ha (by omega) (by omega) (by omega) (by simp [hP, hAl]) ?_
  rw [leNat_append, hP, leNat_address' hl ht32 hty,
    show (256 : ℕ) ^ 20 = 2 ^ 160 by norm_num]
  omega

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

theorem spBeWord_eq (v : ℕ) : spBeWord v = 2 ^ 48 * be4 v := by unfold spBeWord be4; ring

theorem spBeWord_lt (v : ℕ) : spBeWord v < 2 ^ 80 := by
  rw [spBeWord_eq]; have := be4_lt v; omega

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

theorem topPart_lt {top : ℕ} (w : ℕ) (hw : w < 3) : topPart top w < 2 ^ 21 := by
  interval_cases w <;> unfold topPart <;> omega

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

/-- **The bottom layer's T cell** `h[4] + y (hx[2] + hx[6] + hx[10] + x^32 hx[1])` holds `P`'s last
four bytes and the tree `32 top + l1`. -/
theorem tc0_eval {p4 l0 l1 top : ℕ} (hp4 : ρ (.h 4) = eOfNat192 p4) (hp : p4 < 2 ^ 32)
    (hx : IdxHx ρ l0 l1 top) (ht : top < 2 ^ 20) (hl : l1 < 32) :
    (spTc 0 : Tm SphName).eval ρ = eOfNat192 (p4 + 2 ^ 72 * be4 (32 * top + l1)) := by
  have e : (spTc 0 : Tm SphName).eval ρ = ρ (.h 4) + yW * (ρ (.hx 2) + ρ (.hx 6) + ρ (.hx 10) +
      word (2 ^ 32) 0 * ρ (.hx 1)) := rfl
  rw [e, hp4, hx.h1, (hx.tree 0 (by norm_num) : ρ (.hx 2) = _), (hx.tree 1 (by norm_num) : ρ (.hx 6) = _),
    (hx.tree 2 (by norm_num) : ρ (.hx 10) = _), word_mul_eOfNat192 (by omega), eOfNat192_xor3,
    ← eOfNat192_xor, tree_xor ht hl, yW_eq, y_mul_eOfNat192 (by have := be4_lt (32 * top + l1); omega),
    ← eOfNat192_xor, xor_lt_mul (by omega : p4 < 2 ^ 64)]
  congr 1
  ring

theorem xor_pow {s r : ℕ} (hr : r < 2 ^ s) : r ^^^ 2 ^ s = r + 2 ^ s := by
  simpa using xor_lt_mul (s := s) (q := 1) hr

/-- **The middle layer's T cell** `h[4] + 2^32 + y (hx[3] + hx[7] + hx[11])`: the tree `top`. -/
theorem tc1_eval {p4 l0 l1 top : ℕ} (hp4 : ρ (.h 4) = eOfNat192 p4) (hp : p4 < 2 ^ 32)
    (hx : IdxHx ρ l0 l1 top) (ht : top < 2 ^ 20) :
    (spTc 1 : Tm SphName).eval ρ = eOfNat192 (p4 + 2 ^ 32 + 2 ^ 72 * be4 top) := by
  have e : (spTc 1 : Tm SphName).eval ρ = ρ (.h 4) + word (2 ^ 32) 0 +
      yW * (ρ (.hx 3) + ρ (.hx 7) + ρ (.hx 11)) := rfl
  rw [e, hp4, word_eq0 (by norm_num), (hx.mid 0 (by norm_num) : ρ (.hx 3) = _),
    (hx.mid 1 (by norm_num) : ρ (.hx 7) = _), (hx.mid 2 (by norm_num) : ρ (.hx 11) = _),
    eOfNat192_xor3, mid_xor ht, yW_eq, y_mul_eOfNat192 (by have := be4_lt top; omega),
    eOfNat192_xor3, xor_pow (by omega), xor_lt_mul (by omega : p4 + 2 ^ 32 < 2 ^ 64)]
  congr 1
  ring

theorem hi_xor {top : ℕ} (ht : top < 2 ^ 20) :
    topPart top 0 / 2 ^ 16 % 256 * 2 ^ 56 ^^^ topPart top 1 / 2 ^ 16 % 256 * 2 ^ 56 ^^^
      topPart top 2 / 2 ^ 16 % 256 * 2 ^ 56 = top / 2 ^ 16 % 256 * 2 ^ 56 := by
  rw [Nat.mul_comm _ (2 ^ 56), Nat.mul_comm _ (2 ^ 56), Nat.mul_comm _ (2 ^ 56), Nat.mul_comm _ (2 ^ 56),
    ← mul_two_pow_xor, ← mul_two_pow_xor, byte_parts ht]

/-- **The top layer's T cell** `h[4] + 2^33 + y (hx[4] + hx[8] + hx[12])`: the key pair's second
byte. -/
theorem tc2_eval {p4 l0 l1 top : ℕ} (hp4 : ρ (.h 4) = eOfNat192 p4) (hp : p4 < 2 ^ 32)
    (hx : IdxHx ρ l0 l1 top) (ht : top < 2 ^ 20) :
    (spTc 2 : Tm SphName).eval ρ = eOfNat192 (p4 + 2 ^ 33 + 2 ^ 120 * (top / 2 ^ 16 % 256)) := by
  have e : (spTc 2 : Tm SphName).eval ρ = ρ (.h 4) + word (2 ^ 33) 0 +
      yW * (ρ (.hx 4) + ρ (.hx 8) + ρ (.hx 12)) := rfl
  rw [e, hp4, word_eq0 (by norm_num), (hx.hi 0 (by norm_num) : ρ (.hx 4) = _),
    (hx.hi 1 (by norm_num) : ρ (.hx 8) = _), (hx.hi 2 (by norm_num) : ρ (.hx 12) = _),
    eOfNat192_xor3, hi_xor ht, yW_eq, y_mul_eOfNat192 (by omega), eOfNat192_xor3,
    show (2 : ℕ) ^ 33 = 2 ^ 32 * 2 from rfl, xor_lt_mul (by omega : p4 < 2 ^ 32), xor_lt_mul (by omega)]
  congr 1
  ring

/-- **The bottom key pair's cell** `x^8 hx[0]`. -/
theorem kp0_eval {l0 l1 top : ℕ} (hx : IdxHx ρ l0 l1 top) (hl : l0 < 32) :
    (spKp 0 : Tm SphName).eval ρ = eOfNat192 (2 ^ 8 * l0) := by
  have e : (spKp 0 : Tm SphName).eval ρ = word (2 ^ 8) 0 * ρ (.hx 0) := rfl
  rw [e, hx.h0, word_mul_eOfNat192 (by omega)]

/-- **The middle key pair's cell** `x^8 hx[1]`. -/
theorem kp1_eval {l0 l1 top : ℕ} (hx : IdxHx ρ l0 l1 top) (hl : l1 < 32) :
    (spKp 1 : Tm SphName).eval ρ = eOfNat192 (2 ^ 8 * l1) := by
  have e : (spKp 1 : Tm SphName).eval ρ = word (2 ^ 8) 0 * ρ (.hx 1) := rfl
  rw [e, hx.h1, word_mul_eOfNat192 (by omega)]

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

/-- **The top key pair's cell** `hx[5] + hx[9] + hx[13]`: the top leaf's last two bytes. -/
theorem kp2_eval {l0 l1 top : ℕ} (hx : IdxHx ρ l0 l1 top) (ht : top < 2 ^ 20) :
    (spKp 2 : Tm SphName).eval ρ = eOfNat192 (top / 2 ^ 8 % 256 + top % 256 * 2 ^ 8) := by
  have e : (spKp 2 : Tm SphName).eval ρ = ρ (.hx 5) + ρ (.hx 9) + ρ (.hx 13) := rfl
  rw [e, (hx.lo 0 (by norm_num) : ρ (.hx 5) = _), (hx.lo 1 (by norm_num) : ρ (.hx 9) = _),
    (hx.lo 2 (by norm_num) : ρ (.hx 13) = _), eOfNat192_xor3, lo_xor ht]

/-! ## A node's address cell -/

/-- The address cell's number, from the address's: its key pair's low two bytes, the height and the
index. -/
theorem adrA {layer tree type kp w2 w3 : ℕ} (hl : layer < 256) (hty : type < 256) (hkp : kp < 256)
    (hw2 : w2 < 256) :
    spAdr layer tree type kp w2 w3 / 2 ^ 96 = 2 ^ 8 * kp + 2 ^ 40 * w2 + 2 ^ 48 * be4 w3 := by
  have h1 := be4_lt tree
  have h2 := be4_small hkp
  have h3 := be4_small hw2
  have h4 := be4_lt w3
  unfold spAdr
  omega

/-- The T cell's low `96` bits of the address's number, a key pair below `2^8`. -/
theorem adrT {layer tree type kp w2 w3 : ℕ} (hl : layer < 256) (hty : type < 256) (hkp : kp < 256)
    (hw2 : w2 < 256) :
    spAdr layer tree type kp w2 w3 % 2 ^ 96 = layer + 2 ^ 40 * be4 tree + 2 ^ 72 * type := by
  have h1 := be4_lt tree
  have h2 := be4_small hkp
  have h3 := be4_small hw2
  have h4 := be4_lt w3
  unfold spAdr
  omega

/-- A word's address part: the height's byte and the index's, `XOR`ed. -/
theorem eval_inner (z v : ℕ) (hz : z < 256) :
    (spInner z v : Tm SphName).eval ρ = eOfNat192 (2 ^ 40 * z ^^^ 2 ^ 48 * be4 v) := by
  have h1 : 2 ^ 48 * be4 v < 2 ^ 128 := by have := be4_lt v; omega
  by_cases h0 : z = 0
  · subst h0
    simp only [spInner, ↓reduceIte, Tm.eval]
    show wordN (spBeWord v) = _
    rw [wordN_eq (by have := spBeWord_lt v; omega), spBeWord_eq, Nat.mul_zero, Nat.zero_xor]
  · simp only [spInner, h0, ↓reduceIte, Tm.eval]
    show wordN (z * 2 ^ 40) + wordN (spBeWord v) = _
    rw [wordN_eq (by omega), wordN_eq (by have := spBeWord_lt v; omega), ← eOfNat192_xor, spBeWord_eq,
      Nat.mul_comm z]

theorem indexWord_eq (v : ℕ) : Prover.indexWord v = eOfNat192 (2 ^ 48 * be4 v) := by
  rw [Prover.indexWord, cellOfBytes_eq]
  simp only [HashSig.bigEndian, List.range_succ, List.range_zero, List.nil_append, List.reverse_cons,
    List.reverse_nil, List.map_cons, List.map_nil, List.cons_append, List.replicate]
  simp only [List.take, List.drop, leNat_cons, leNat_nil, toUInt8_toNat, UInt8.toNat_ofNat]
  simp only [show (256 : ℕ) ^ 3 = 2 ^ 24 from rfl, show (256 : ℕ) ^ 2 = 2 ^ 16 from rfl,
    show (256 : ℕ) ^ 1 = 2 ^ 8 from rfl, pow_zero, Nat.div_one]
  rw [show ∀ a b, cellOf a b = word a b from fun _ _ => rfl, word_eq]
  · unfold be4
    congr 1
    omega
  · omega
  · omega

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

/-- Three disjoint ranges of an address cell's number. -/
theorem xor_a3 {u z c : ℕ} (hu : u < 2 ^ 40) (hz : z < 2 ^ 8) :
    u ^^^ 2 ^ 40 * z ^^^ 2 ^ 48 * c = u + 2 ^ 40 * z + 2 ^ 48 * c := by
  rw [xor_lt_mul hu, xor_lt_mul (by omega)]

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

/-- **A FORS low node's address cell**: the key pair, the high half's part, the arm's constants. -/
theorem forsLow_a {l0 ch z b h : ℕ} (hz : z ≤ 5) (hb : b < 32) (hh : h < 32) (hl0 : l0 < 32)
    (hkp : (spKp 0 : Tm SphName).eval ρ = eOfNat192 (2 ^ 8 * l0))
    (hfq : ρ (.fq ch z) = Prover.indexWord (32 * h / 2 ^ z)) :
    (Tm.add (Tm.add (spKp 0) (sv (.fq ch z))) (spInner z (ch * 2 ^ (spHeight - z) + b / 2 ^ z)) :
        Tm SphName).eval ρ =
      eOfNat192 (2 ^ 8 * l0 + 2 ^ 40 * z + 2 ^ 48 * be4 (ch * 2 ^ (10 - z) + (32 * h + b) / 2 ^ z)) := by
  rw [spHeight_eq]
  show (spKp 0 : Tm SphName).eval ρ + ρ (.fq ch z) + (spInner z _ : Tm SphName).eval ρ = _
  rw [hkp, hfq, indexWord_eq, eval_inner z _ (by omega), eOfNat192_xor3]
  congr 1
  have hXY := fors_xor (ch := ch) hz hb hh
  have e : 2 ^ 48 * be4 (32 * h / 2 ^ z) ^^^ 2 ^ 48 * be4 (ch * 2 ^ (10 - z) + b / 2 ^ z) =
      2 ^ 48 * be4 (ch * 2 ^ (10 - z) + (32 * h + b) / 2 ^ z) := by
    rw [← mul_two_pow_xor, ← be4_xor, hXY]
  calc _ = (2 ^ 8 * l0 ^^^ 2 ^ 40 * z) ^^^ (2 ^ 48 * be4 (32 * h / 2 ^ z) ^^^
        2 ^ 48 * be4 (ch * 2 ^ (10 - z) + b / 2 ^ z)) := by ac_rfl
    _ = _ := by rw [e]; exact xor_a3 (by omega) (by omega)

/-- **A FORS high node's address cell**: the key pair and the arm's constants. -/
theorem forsHigh_a {l0 ch z b h : ℕ} (hz5 : 5 < z) (hz : z ≤ 10) (hb : b < 32) (hl0 : l0 < 32)
    (hkp : (spKp 0 : Tm SphName).eval ρ = eOfNat192 (2 ^ 8 * l0)) :
    (Tm.add (spKp 0) (spInner z (ch * 2 ^ (spHeight - z) + h / 2 ^ (z - spHalf))) : Tm SphName).eval ρ =
      eOfNat192 (2 ^ 8 * l0 + 2 ^ 40 * z + 2 ^ 48 * be4 (ch * 2 ^ (10 - z) + (32 * h + b) / 2 ^ z)) := by
  rw [spHeight_eq, spHalf_eq, fors_high_div hz5.le hb]
  show (spKp 0 : Tm SphName).eval ρ + (spInner z _ : Tm SphName).eval ρ = _
  rw [hkp, eval_inner z _ (by omega), ← eOfNat192_xor]
  congr 1
  rw [← Nat.xor_assoc]
  exact xor_a3 (by omega) (by omega)

/-- **A lower layer's node address cell** `z x^40 + be_word(b >> z)`. -/
theorem lowPath_a {z v : ℕ} (hz : z < 256) :
    (spInner z v : Tm SphName).eval ρ = eOfNat192 (2 ^ 8 * 0 + 2 ^ 40 * z + 2 ^ 48 * be4 v) := by
  rw [eval_inner z v hz, xor_lt_mul (by omega)]
  congr 1
  omega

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

/-- **A top window's node address cell** `z x^40 + be_word(b >> (r + 1))` plus the `Q` cells of the
windows above. -/
theorem topA {top w r b z : ℕ} (hw : w < 3) (hr : r < 7 - w / 2) (ht : top < 2 ^ 20)
    (hb : b = top / 2 ^ (7 * w) % 2 ^ (7 - w / 2)) (hz : z = spTopLo w + r + 1)
    (hq : ∀ k, ρ (.q k) = qH top k) :
    ((List.range' (w + 1) (2 - w)).foldl
      (fun acc u => Tm.add acc (sv (.q ((u - 1) * 7 + z - 1)))) (spInner z (b / 2 ^ (r + 1))) :
        Tm SphName).eval ρ =
    eOfNat192 (2 ^ 8 * 0 + 2 ^ 40 * z + 2 ^ 48 * be4 (top / 2 ^ z)) := by
  have hz' : z = 7 * w + r + 1 := hz
  have hY : b / 2 ^ (r + 1) = topPart top w / 2 ^ z := by
    rw [hb, hz']; exact (topPart_div (top := top) (w := w) (r := r)).symm
  have hz20 : z < 256 := by omega
  have hC : 2 ^ 40 * z < 2 ^ 48 := by omega
  interval_cases w
  · have e : List.range' (0 + 1) (2 - 0) = [1, 2] := rfl
    rw [e]
    simp only [List.foldl_cons, List.foldl_nil, Tm.eval]
    rw [hq, hq, eval_inner _ _ hz20, show (1 - 1) * 7 + z - 1 = r by omega,
      show (2 - 1) * 7 + z - 1 = 7 + r by omega]
    have hr7 : r < 7 := by omega
    have hr7' : ¬ 7 + r < 7 := by omega
    simp only [qH, hr7, hr7', ↓reduceIte, indexWord_eq, eOfNat192_xor3]
    congr 1
    rw [hY, show r + 1 = z by omega, show 7 + r - 6 = z by omega]
    have h : 2 ^ 48 * be4 (topPart top 0 / 2 ^ z) ^^^ 2 ^ 48 * be4 (topPart top 1 / 2 ^ z) ^^^
        2 ^ 48 * be4 (topPart top 2 / 2 ^ z) = 2 ^ 48 * be4 (top / 2 ^ z) := by
      rw [← mul_two_pow_xor, ← mul_two_pow_xor, ← be4_xor, ← be4_xor, top_div ht]
    calc _ = 2 ^ 40 * z ^^^ (2 ^ 48 * be4 (topPart top 0 / 2 ^ z) ^^^ 2 ^ 48 * be4 (topPart top 1 / 2 ^ z) ^^^
          2 ^ 48 * be4 (topPart top 2 / 2 ^ z)) := by ac_rfl
      _ = _ := by rw [h, xor_lt_mul hC]; omega
  · have e : List.range' (1 + 1) (2 - 1) = [2] := rfl
    rw [e]
    simp only [List.foldl_cons, List.foldl_nil, Tm.eval]
    rw [hq, eval_inner _ _ hz20, show (2 - 1) * 7 + z - 1 = 7 + (7 + r) by omega]
    have hr7' : ¬ 7 + (7 + r) < 7 := by omega
    simp only [qH, hr7', ↓reduceIte, indexWord_eq]
    rw [← eOfNat192_xor]
    congr 1
    rw [show 7 + (7 + r) - 6 = z by omega, hY]
    have h : 2 ^ 48 * be4 (topPart top 1 / 2 ^ z) ^^^ 2 ^ 48 * be4 (topPart top 2 / 2 ^ z) =
        2 ^ 48 * be4 (top / 2 ^ z) := by
      rw [← mul_two_pow_xor, ← be4_xor, ← top_div ht, topPart0_div (by omega), Nat.zero_xor]
    calc _ = 2 ^ 40 * z ^^^ (2 ^ 48 * be4 (topPart top 1 / 2 ^ z) ^^^ 2 ^ 48 * be4 (topPart top 2 / 2 ^ z)) := by
          ac_rfl
      _ = _ := by rw [h, xor_lt_mul hC]; omega
  · have e : List.range' (2 + 1) (2 - 2) = [] := rfl
    rw [e]
    simp only [List.foldl_nil]
    rw [eval_inner _ _ hz20, hY, xor_lt_mul hC]
    congr 1
    have : top / 2 ^ z = topPart top 2 / 2 ^ z := by
      rw [← top_div ht, topPart0_div (by omega), topPart1_div (by omega), Nat.zero_xor, Nat.zero_xor]
    rw [this]
    omega

/-! ## The T cells with their types -/

theorem spForsType_eq : spForsType = 3 * 2 ^ 104 := rfl
theorem spRootsType_eq : spRootsType = 4 * 2 ^ 104 := rfl
theorem spTreeType_eq : spTreeType = 2 * 2 ^ 104 := rfl

/-- A type's constant added to a T cell below `2^104`. -/
theorem addType {N ty : ℕ} (hN : N < 2 ^ 104) (hty : ty < 256) :
    eOfNat192 N + wordN (ty * 2 ^ 104) = eOfNat192 (N + ty * 2 ^ 104) := by
  rw [wordN_eq (by omega), ← eOfNat192_xor, Nat.mul_comm ty, xor_lt_mul hN]

theorem tc0_lt {p4 top l1 : ℕ} (hp : p4 < 2 ^ 32) : p4 + 2 ^ 72 * be4 (32 * top + l1) < 2 ^ 104 := by
  have := be4_lt (32 * top + l1); omega

theorem tf_eval {p4 l0 l1 top : ℕ} (hp4 : ρ (.h 4) = eOfNat192 p4) (hp : p4 < 2 ^ 32)
    (hx : IdxHx ρ l0 l1 top) (ht : top < 2 ^ 20) (hl : l1 < 32) :
    (spTf : Tm SphName).eval ρ = eOfNat192 (p4 + 2 ^ 72 * be4 (32 * top + l1) + 3 * 2 ^ 104) := by
  have e : (spTf : Tm SphName).eval ρ = (spTc 0 : Tm SphName).eval ρ + wordN spForsType := rfl
  rw [e, tc0_eval hp4 hp hx ht hl, spForsType_eq, addType (tc0_lt hp) (by norm_num)]

theorem tr_eval {p4 l0 l1 top : ℕ} (hp4 : ρ (.h 4) = eOfNat192 p4) (hp : p4 < 2 ^ 32)
    (hx : IdxHx ρ l0 l1 top) (ht : top < 2 ^ 20) (hl : l1 < 32) :
    (spTr : Tm SphName).eval ρ = eOfNat192 (p4 + 2 ^ 72 * be4 (32 * top + l1) + 4 * 2 ^ 104) := by
  have e : (spTr : Tm SphName).eval ρ = (spTc 0 : Tm SphName).eval ρ + wordN spRootsType := rfl
  rw [e, tc0_eval hp4 hp hx ht hl, spRootsType_eq, addType (tc0_lt hp) (by norm_num)]

theorem tl0_eval {p4 l0 l1 top : ℕ} (hp4 : ρ (.h 4) = eOfNat192 p4) (hp : p4 < 2 ^ 32)
    (hx : IdxHx ρ l0 l1 top) (ht : top < 2 ^ 20) (hl : l1 < 32) :
    (spTl 0 : Tm SphName).eval ρ = eOfNat192 (p4 + 2 ^ 72 * be4 (32 * top + l1) + 2 * 2 ^ 104) := by
  have e : (spTl 0 : Tm SphName).eval ρ = (spTc 0 : Tm SphName).eval ρ + wordN spTreeType := rfl
  rw [e, tc0_eval hp4 hp hx ht hl, spTreeType_eq, addType (tc0_lt hp) (by norm_num)]

theorem tl1_eval {p4 l0 l1 top : ℕ} (hp4 : ρ (.h 4) = eOfNat192 p4) (hp : p4 < 2 ^ 32)
    (hx : IdxHx ρ l0 l1 top) (ht : top < 2 ^ 20) :
    (spTl 1 : Tm SphName).eval ρ = eOfNat192 (p4 + 2 ^ 32 + 2 ^ 72 * be4 top + 2 * 2 ^ 104) := by
  have e : (spTl 1 : Tm SphName).eval ρ = (spTc 1 : Tm SphName).eval ρ + wordN spTreeType := rfl
  have := be4_lt top
  rw [e, tc1_eval hp4 hp hx ht, spTreeType_eq, addType (by omega) (by norm_num)]

theorem tl2_eval {p4 : ℕ} (hp4 : ρ (.h 4) = eOfNat192 p4) (hp : p4 < 2 ^ 32) :
    (spTl 2 : Tm SphName).eval ρ = eOfNat192 (p4 + 2 ^ 33 + 2 * 2 ^ 104) := by
  have e : (spTl 2 : Tm SphName).eval ρ = ρ (.h 4) + word (2 ^ 33) 0 + wordN spTreeType := rfl
  rw [e, hp4, word_eq0 (by norm_num), ← eOfNat192_xor, xor_pow (by omega), spTreeType_eq,
    addType (by omega) (by norm_num)]

/-- **A prefix from its cells' numbers**, the key pair below `2^8`. -/
theorem pre_of {P : List UInt8} (hP : P.length = 20) {c0 t a : E} {p4 layer tree type kp w2 w3 : ℕ}
    (hl : layer < 256) (ht32 : tree < 2 ^ 32) (hty : type < 256) (hkp : kp < 256) (hw2 : w2 < 256)
    (hc0 : c0 = eOfNat192 (leNat P % 2 ^ 128)) (hp4 : leNat P / 2 ^ 128 = p4)
    (ht : t = eOfNat192 (p4 + 2 ^ 32 * (layer + 2 ^ 40 * be4 tree + 2 ^ 72 * type)))
    (ha : a = eOfNat192 (2 ^ 8 * kp + 2 ^ 40 * w2 + 2 ^ 48 * be4 w3)) :
    thPre c0 t a = P ++ HashSig.address layer tree type kp w2 w3 := by
  refine thPre_adr hP hl ht32 hty hc0 ?_ ?_
  · rw [ht, hp4, adrT hl hty hkp hw2]
  · rw [ha, adrA hl hty hkp hw2]

end
end LeanVM.Guest.B1.Sig
