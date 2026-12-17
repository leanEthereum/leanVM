/-
  LeanVM.Guest.B1.Sig.Addr

  The prefix of an addressed hash's row, `EP0`, a T cell and an address word, as the schemes'
  `P ‖ A`, and the leanXMSS guest's address words.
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

A row's first `42` input bytes are `thPre c0 t a`: the claim's cell `EP0` (`P`'s first sixteen
bytes), the T cell (`P`'s last four bytes, the layer, the tree, the type, the key pair's first two
bytes) and the address word's low limb and its high limb's first two bytes (the key pair's last two
bytes, `w2`, `w3`, big endian). Given those bytes they are `P ‖ address` (`thPre_address`, FIPS
205's `HashSig.address`; `thPre_xmss`, at layer and tree zero, leanXMSS's addresses).

The guest's cells, as numbers (`wordN n`, the word whose low two limbs spell `n`): the T cells
(`tcell_bytes`), the address word of a chain step (`chainAddr_bytes`) and of a node
(`nodeAddr_word`, from the windows of the index and the hinted cells above them, `beW` being the
guest's `adrs_words(0, v)`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Core LeanVM.Guest LeanVM.Core.Value LeanVM.Core.Value.Keccak LeanVM.Protocol.Verifier

@[expose] public section

/-! ## The prefix -/

/-- The address word's bytes in a row: its low limb and its high limb's first two bytes. -/
def addrBytes (a : E) : List UInt8 := K.toBytes (a.limb 0) ++ (K.toBytes (a.limb 1)).take 2

theorem thPre_eq (c0 t a : E) : thPre c0 t a = cellBytes c0 ++ cellBytes t ++ addrBytes a := by
  simp [thPre, addrBytes, List.append_assoc]

/-- **A row's prefix is `P ‖ address`** when `EP0` holds `P`'s first sixteen bytes, the T cell the
last four, the layer, the tree, the type and the key pair's first two bytes, and the address word
the key pair's last two bytes, `w2` and `w3`. -/
theorem thPre_address {c0 t a : E} {P : List UInt8} {layer tree type keyPair w2 w3 : ℕ}
    (h0 : cellBytes c0 = P.take 16)
    (h1 : cellBytes t = P.drop 16 ++ HashSig.bigEndian 1 layer ++ HashSig.bigEndian 8 tree ++
      HashSig.bigEndian 1 type ++ (HashSig.bigEndian 4 keyPair).take 2)
    (h2 : addrBytes a =
      (HashSig.bigEndian 4 keyPair).drop 2 ++ HashSig.bigEndian 4 w2 ++ HashSig.bigEndian 4 w3) :
    thPre c0 t a = P ++ HashSig.address layer tree type keyPair w2 w3 := by
  rw [thPre_eq, h0, h1, h2, HashSig.address]
  conv_rhs => rw [← List.take_append_drop 16 P]
  have := List.take_append_drop 2 (HashSig.bigEndian 4 keyPair)
  simp only [List.append_assoc]
  rw [← this]
  simp only [List.append_assoc]
  rw [List.take_append_drop]

/-- **A leanXMSS row's prefix**: `thPre_address` at layer and tree zero. -/
theorem thPre_xmss {c0 t a : E} {P : HashSig.PublicParameter} {type keyPair w2 w3 : ℕ}
    (h0 : cellBytes c0 = (HashSig.littleEndianBytes 20 P).take 16)
    (h1 : cellBytes t = (HashSig.littleEndianBytes 20 P).drop 16 ++ HashSig.bigEndian 1 0 ++
      HashSig.bigEndian 8 0 ++ HashSig.bigEndian 1 type ++ (HashSig.bigEndian 4 keyPair).take 2)
    (h2 : addrBytes a =
      (HashSig.bigEndian 4 keyPair).drop 2 ++ HashSig.bigEndian 4 w2 ++ HashSig.bigEndian 4 w3) :
    thPre c0 t a = HashSig.littleEndianBytes 20 P ++ HashSig.address 0 0 type keyPair w2 w3 :=
  thPre_address h0 h1 h2

/-! ## Numbers as words and bytes -/

theorem wordN_add (a b : ℕ) : wordN a + wordN b = wordN (a ^^^ b) := by
  simp only [wordN, word, add_limbs, ← K.ofBits_xor, Nat.xor_self, Nat.xor_mod_two_pow,
    Nat.xor_div_two_pow]

theorem word_eq_wordN {n : ℕ} (h : n < 2 ^ 64) : word n 0 = wordN n := by
  simp only [wordN, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]

theorem leBytes_zero (k : ℕ) : leBytes 0 k = List.replicate k 0 := by
  simp [leBytes, List.ofFn_const]

theorem leBytes_take {n j k : ℕ} (h : j ≤ k) : (leBytes n k).take j = leBytes n j := by
  have := leBytes_append n j (k - j)
  rw [show j + (k - j) = k by omega] at this
  rw [← this, List.take_left' (by simp)]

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

/-- A cell holding a number below `2^128`: its bytes. -/
theorem cellBytes_wordN {n : ℕ} (h : n < 2 ^ 128) : cellBytes (wordN n) = leBytes n 16 := by
  have h1 : n / 2 ^ 64 % 2 ^ 64 = n / 2 ^ 64 := Nat.mod_eq_of_lt (by omega)
  rw [cellBytes, wordN, word]
  simp only [ofLimbs_limb0, ofLimbs_limb1, kBytes_eq, kToNat_ofBits, Nat.mod_mod, h1]
  rw [show n % 2 ^ 64 = n % 256 ^ 8 by norm_num, leBytes_mod, show n / 2 ^ 64 = n / 256 ^ 8 by norm_num,
    leBytes_append]

/-- **An address word holding a number below `2^128`**: its row bytes are the number's first ten. -/
theorem addrBytes_wordN {n : ℕ} (h : n < 2 ^ 128) : addrBytes (wordN n) = leBytes n 10 := by
  have h1 : n / 2 ^ 64 % 2 ^ 64 = n / 2 ^ 64 := Nat.mod_eq_of_lt (by omega)
  rw [addrBytes, wordN, word]
  simp only [ofLimbs_limb0, ofLimbs_limb1, kBytes_eq, kToNat_ofBits, Nat.mod_mod, h1]
  rw [leBytes_take (by norm_num), show n % 2 ^ 64 = n % 256 ^ 8 by norm_num, leBytes_mod,
    show n / 2 ^ 64 = n / 256 ^ 8 by norm_num, leBytes_append]

/-- **The high limb condition** of `th_one_holds`: a number below `2^80` is below `2^16` in the
high limb. -/
theorem wordN_limb1_shr16 {n : ℕ} (h : n < 2 ^ 80) : ((wordN n).limb 1).lane >>> 16 = 0 := by
  have h1 : n / 2 ^ 64 < 2 ^ 16 := by omega
  apply UInt64.toNat_inj.mp
  rw [wordN, word]
  simp only [ofLimbs_limb1, K.ofBits, UInt64.toNat_shiftRight, UInt64.toNat_ofNat]
  have h2 : (UInt64.ofNat (n / 2 ^ 64)).toNat = n / 2 ^ 64 := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [Nat.shiftRight_eq_div_pow, h2, show 16 % 2 ^ 64 % 64 = 16 by norm_num, Nat.div_eq_of_lt h1]

/-! ## Big-endian bytes -/

theorem bigEndian_one (x : ℕ) : HashSig.bigEndian 1 x = [(x / 256 ^ 0).toUInt8] := rfl

theorem bigEndian_four (x : ℕ) : HashSig.bigEndian 4 x =
    [(x / 256 ^ 3).toUInt8, (x / 256 ^ 2).toUInt8, (x / 256 ^ 1).toUInt8, (x / 256 ^ 0).toUInt8] :=
  rfl

theorem bigEndian_eight_zero : HashSig.bigEndian 8 0 = List.replicate 8 0 := by decide

theorem bigEndian_zero_nine : HashSig.bigEndian 1 0 ++ HashSig.bigEndian 8 0 = List.replicate 9 0 := by
  decide

theorem bigEndian_four_take {e : ℕ} :
    (HashSig.bigEndian 4 e).take 2 = [UInt8.ofNat (e / 2 ^ 24 % 256), UInt8.ofNat (e / 2 ^ 16 % 256)] := by
  rw [bigEndian_four]
  simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true, Nat.toUInt8,
    uint8_ofNat_eq_iff]
  norm_num

theorem bigEndian_four_drop {e : ℕ} :
    (HashSig.bigEndian 4 e).drop 2 = [UInt8.ofNat (e / 2 ^ 8 % 256), UInt8.ofNat (e % 256)] := by
  rw [bigEndian_four]
  simp only [List.drop_succ_cons, List.drop_zero, List.cons.injEq, and_true, Nat.toUInt8,
    uint8_ofNat_eq_iff]
  norm_num

theorem bigEndian_four_small {x : ℕ} (h : x < 256) :
    HashSig.bigEndian 4 x = [0, 0, 0, UInt8.ofNat x] := by
  rw [bigEndian_four]
  simp only [List.cons.injEq, and_true, Nat.toUInt8]
  refine ⟨?_, ?_, ?_, by norm_num⟩ <;> apply UInt8.toNat_inj.mp <;>
    simp only [toNat_uint8_ofNat] <;> norm_num <;> omega

/-! ## The guest's cells -/

/-- `adrs_words(0, v)`: `BE32(v)` at bits `48` to `80`, its first two bytes at cell 2's bits `48` to
`64`, its last two at `64` to `80`. -/
def beW (v : ℕ) : ℕ :=
  v / 2 ^ 24 % 256 * 2 ^ 48 + v / 2 ^ 16 % 256 * 2 ^ 56 + v / 2 ^ 8 % 256 * 2 ^ 64 + v % 256 * 2 ^ 72

/-- Byte `k` of `v`. -/
abbrev bAt (v k : ℕ) : ℕ := v / 2 ^ (8 * k) % 256

theorem beW_horner (v : ℕ) :
    beW v = 2 ^ 48 * (2 ^ 8 * (2 ^ 8 * (2 ^ 8 * bAt v 0 + bAt v 1) + bAt v 2) + bAt v 3) := by
  simp only [beW, bAt]
  norm_num
  ring

theorem bAt_lt (v k : ℕ) : bAt v k < 2 ^ 8 := Nat.mod_lt _ (by norm_num)

theorem beW_lt (v : ℕ) : beW v < 2 ^ 80 := by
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
theorem node_const_xor {z : ℕ} (hz : z < 256) (v : ℕ) : z * 2 ^ 40 + beW v = beW v ^^^ z * 2 ^ 40 := by
  rw [beW_horner, two_pow_mul_xor (s := 48) (by omega)]
  ring

/-! ### A chain step's address word -/

/-- The key pair's last two bytes as the guest's `kp`: byte `1` of the index low, byte `0` above. -/
def kpNum (e : ℕ) : ℕ := e / 2 ^ 8 % 2 ^ 8 + 2 ^ 8 * (e % 2 ^ 8)

/-- A step's address constant `adrsW i j` for a word `j` below `256`: `w2 = i` at bit `40`, the last
byte of `BE32(j)` at bit `72`. -/
theorem adrsW_small {i j : ℕ} (hj : j < 256) : adrsW i j = i * 2 ^ 40 + j * 2 ^ 72 := by
  have h1 : j / 2 ^ 24 = 0 := Nat.div_eq_of_lt (by omega)
  have h2 : j / 2 ^ 16 = 0 := Nat.div_eq_of_lt (by omega)
  have h3 : j / 2 ^ 8 = 0 := Nat.div_eq_of_lt (by omega)
  unfold adrsW
  rw [h1, h2, h3, Nat.mod_eq_of_lt hj]
  simp

/-- A chain step's address constants add up to `adrsW i j`: the step's word `adrsW 0 j` and the
chain's `adrsW i 0`, disjoint bits. -/
theorem adrsW_add {i j : ℕ} (hj : j < 256) : adrsW 0 j + adrsW i 0 = adrsW i j := by
  rw [adrsW_small hj (i := 0), adrsW_small hj (i := i), adrsW_small (i := i) (j := 0) (by norm_num)]
  ring

open LeanVM.Guest.Ref LeanVM.Core in
/-- **A chain step's address cell** `ja[j]` plus the chain's word: the key pair's cell plus
`adrsW i j`, for `i`, `j` below `256` (the step's and the chain's constants have disjoint bits). -/
theorem chainStepAddr_eval {X : Type} {ρ : X → E} {kp : Tm X} {i j : ℕ} (hi : i < 256) (hj : j < 256) :
    (chainStepAddr kp i j).eval ρ = kp.eval ρ + wordN (adrsW i j) := by
  have hx : adrsW 0 j ^^^ adrsW i 0 = adrsW 0 j + adrsW i 0 := by
    rw [adrsW_small hj, adrsW_small (show 0 < 256 by norm_num),
      show 0 * 2 ^ 40 + j * 2 ^ 72 = 2 ^ 72 * j by ring,
      show i * 2 ^ 40 + 0 * 2 ^ 72 = i * 2 ^ 40 by ring, two_pow_mul_xor (by omega)]
  have h00 : wordN (adrsW 0 0) = 0 := rfl
  unfold chainStepAddr stepWord
  by_cases hi0 : i = 0
  · subst hi0
    by_cases hj0 : j = 0
    · subst hj0
      simp [h00]
    · simp [hj0, Tm.eval]
  · by_cases hj0 : j = 0
    · subst hj0
      simp only [hi0, ↓reduceIte, Tm.eval, cn]
    · simp only [hi0, hj0, ↓reduceIte, Tm.eval, cn, add_assoc]
      rw [wordN_add, hx, adrsW_add hj]

/-- **A chain step's address word**: the key pair's cell plus `adrsW i j`, for `i`, `j` below
`256`: the key pair's last two bytes, `w2 = i`, `w3 = j`, big endian. -/
theorem chainAddr_bytes {e i j : ℕ} (hi : i < 256) (hj : j < 256) {a : E}
    (ha : a = wordN (kpNum e) + wordN (adrsW i j)) :
    addrBytes a =
      (HashSig.bigEndian 4 e).drop 2 ++ HashSig.bigEndian 4 i ++ HashSig.bigEndian 4 j := by
  rw [adrsW_small hj] at ha
  have hn : kpNum e ^^^ (i * 2 ^ 40 + j * 2 ^ 72) = kpNum e + (i * 2 ^ 40 + j * 2 ^ 72) := by
    rw [show i * 2 ^ 40 + j * 2 ^ 72 = 2 ^ 40 * (i + 2 ^ 32 * j) by ring, Nat.xor_comm,
      two_pow_mul_xor (by unfold kpNum; omega)]
    ring
  have hlt : kpNum e + (i * 2 ^ 40 + j * 2 ^ 72) < 2 ^ 80 := by unfold kpNum; omega
  rw [ha, wordN_add, hn, addrBytes_wordN (by omega)]
  have : kpNum e + (i * 2 ^ 40 + j * 2 ^ 72) = leNum [e / 2 ^ 8 % 256, e % 256, 0, 0, 0, i, 0, 0, 0, j] := by
    simp only [leNum, kpNum]
    norm_num
    omega
  rw [this, show (10 : ℕ) = [e / 2 ^ 8 % 256, e % 256, 0, 0, 0, i, 0, 0, 0, j].length from rfl,
    leBytes_leNum (by simp; omega), bigEndian_four_drop, bigEndian_four_small hi,
    bigEndian_four_small hj]
  simp

theorem leBytes_one (x : ℕ) : leBytes x 1 = [UInt8.ofNat x] := by simp [leBytes]

theorem word_two_eq_wordN {a b : ℕ} (ha : a < 2 ^ 64) :
    word a b = wordN (a + 2 ^ 64 * b) := by
  simp only [wordN]
  have e1 : (a + 2 ^ 64 * b) % 2 ^ 64 = a := by omega
  have e2 : (a + 2 ^ 64 * b) / 2 ^ 64 = b := by omega
  rw [e1, e2]

theorem word_eq_eOfNat (n : ℕ) : word n 0 = eOfNat n := by
  rw [eOfNat_eq_ofLimbs]; rfl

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

/-! ### The T cells -/

/-- The type constants `LX_LEAF_TYPE`, `LX_NODE_TYPE`: the type at byte `13` of a cell. -/
def tType (ty : ℕ) : E := word 0 (ty * 2 ^ 40)

/-- **The key pair's T cell**: `tc = h4 + y (x^48 b3 + x^56 b2)`, `P`'s last four bytes `h4` and the
key pair's first two bytes. -/
theorem tc_word {p4 b3 b2 : ℕ} (hp : p4 < 2 ^ 64) (h3 : b3 < 256) (h2 : b2 < 256) :
    word p4 0 + y * (gen ^ 48 * word b3 0 + gen ^ 56 * word b2 0) =
      wordN (p4 + 2 ^ 112 * b3 + 2 ^ 120 * b2) := by
  rw [word_eq_eOfNat, word_eq_eOfNat, word_eq_eOfNat, gen_pow_eq_eOfNat (by norm_num),
    gen_pow_eq_eOfNat (by norm_num), eOfNat_two_pow_mul (by omega), eOfNat_two_pow_mul (by omega),
    ← eOfNat_xor, Nat.xor_comm, two_pow_mul_xor (s := 56) (by omega)]
  rw [show eOfNat p4 = ofK (K.ofBits p4) from rfl, show eOfNat (2 ^ 56 * b2 + 2 ^ 48 * b3) =
    ofK (K.ofBits (2 ^ 56 * b2 + 2 ^ 48 * b3)) from rfl, ofK_add_y_mul_ofK]
  have : E.ofLimbs (K.ofBits p4) (K.ofBits (2 ^ 56 * b2 + 2 ^ 48 * b3)) 0 =
      word p4 (2 ^ 56 * b2 + 2 ^ 48 * b3) := rfl
  rw [this, word_two_eq_wordN hp]
  congr 1
  ring

/-- **`tpk = tc + LX_LEAF_TYPE`**. -/
theorem tpk_word {p4 ty b3 b2 : ℕ} (hp : p4 < 2 ^ 32) (hty : ty < 256) :
    wordN (p4 + 2 ^ 112 * b3 + 2 ^ 120 * b2) + tType ty =
      wordN (p4 + 2 ^ 104 * ty + 2 ^ 112 * b3 + 2 ^ 120 * b2) := by
  rw [tType, word_two_eq_wordN (by norm_num), wordN_add]
  congr 1
  rw [show p4 + 2 ^ 112 * b3 + 2 ^ 120 * b2 = 2 ^ 104 * (2 ^ 8 * (b3 + 2 ^ 8 * b2)) + p4 by ring,
    show 0 + 2 ^ 64 * (ty * 2 ^ 40) = 2 ^ 104 * ty + 0 by ring,
    xor_split (by omega) (by positivity), Nat.xor_zero, two_pow_mul_xor (s := 8) (by omega)]
  ring

/-- **`tt = h4 + LX_NODE_TYPE`**. -/
theorem tt_word {p4 ty : ℕ} (hp : p4 < 2 ^ 32) :
    word p4 0 + tType ty = wordN (p4 + 2 ^ 104 * ty) := by
  rw [tType, word_eq_wordN (by omega), word_two_eq_wordN (by norm_num), wordN_add,
    show 0 + 2 ^ 64 * (ty * 2 ^ 40) = 2 ^ 104 * ty by ring, Nat.xor_comm,
    two_pow_mul_xor (by omega), Nat.add_comm]

/-- **A T cell's bytes**: `P`'s last four bytes, the layer and the tree (nine zero bytes), the type
and the key pair's first two bytes. -/
theorem tcell_bytes {p4 ty b3 b2 : ℕ} (hp : p4 < 2 ^ 32) (hty : ty < 256) (h3 : b3 < 256)
    (h2 : b2 < 256) {t : E} (ht : t = wordN (p4 + 2 ^ 104 * ty + 2 ^ 112 * b3 + 2 ^ 120 * b2)) :
    cellBytes t = leBytes p4 4 ++ List.replicate 9 0 ++
      [UInt8.ofNat ty, UInt8.ofNat b3, UInt8.ofNat b2] := by
  have e : p4 + 2 ^ 104 * ty + 2 ^ 112 * b3 + 2 ^ 120 * b2 =
      p4 + 256 ^ 4 * (0 + 256 ^ 9 * (ty + 256 ^ 1 * (b3 + 256 ^ 1 * b2))) := by norm_num; ring
  rw [ht, cellBytes_wordN (by omega), e, show (16 : ℕ) = 4 + (9 + (1 + (1 + 1))) from rfl,
    leBytes_add_mul _ _ _ _ (by norm_num; omega), leBytes_add_mul _ _ _ _ (by norm_num),
    leBytes_add_mul _ _ _ _ (by norm_num; omega), leBytes_add_mul _ _ _ _ (by norm_num; omega),
    leBytes_zero, leBytes_one, leBytes_one, leBytes_one]
  simp

/-- **A T cell's bytes, as the schemes' address**: the cell `tcell_bytes` describes, `P`'s last four
bytes `leBytes p4 4`, the layer and tree zero, the type and the key pair `e`'s first two bytes. -/
theorem tcell_thPre {P : List UInt8} {p4 e ty : ℕ} (hP : P.drop 16 = leBytes p4 4)
    (hp : p4 < 2 ^ 32) (hty : ty < 256) {t : E}
    (ht : t = wordN (p4 + 2 ^ 104 * ty + 2 ^ 112 * (e / 2 ^ 24 % 256) + 2 ^ 120 * (e / 2 ^ 16 % 256))) :
    cellBytes t = P.drop 16 ++ HashSig.bigEndian 1 0 ++ HashSig.bigEndian 8 0 ++
      HashSig.bigEndian 1 ty ++ (HashSig.bigEndian 4 e).take 2 := by
  rw [tcell_bytes hp hty (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num)) ht, hP,
    bigEndian_four_take, bigEndian_eight_zero]
  simp [bigEndian_one, Nat.toUInt8, List.replicate_succ]

/-! ### A node's address word -/

theorem beW_dvd (v : ℕ) : ∃ m, beW v = 2 ^ 48 * m ∧ m < 2 ^ 32 :=
  ⟨_, beW_horner v, by have := bAt_lt v 0; have := bAt_lt v 1; have := bAt_lt v 2
                       have := bAt_lt v 3; omega⟩

/-- A node's constant and its `BE32(v)` are disjoint: their `XOR` is their sum, below `2^80`. -/
theorem node_lt {z : ℕ} (hz : z < 256) (v : ℕ) : z * 2 ^ 40 + beW v < 2 ^ 80 := by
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

/-- `adrs_words(z, v)` is `z x^40` and the word `BE32(v)` apart: the two add. -/
theorem adrsW_eq (z v : ℕ) : adrsW z v = z * 2 ^ 40 + beW v := rfl

/-- The word `BE32(v)` is `adrs_words(0, v)`. -/
theorem beW3_eq (v : ℕ) : beW3 v = beW v := by
  simp only [beW3, adrsW, beW, Nat.zero_mul, Nat.zero_add]

/-- The word of `adrs_words(z, v)`, as the sum of its two parts' words. -/
theorem wordN_adrsW {z : ℕ} (hz : z < 256) (v : ℕ) :
    wordN (adrsW z v) = wordN (z * 2 ^ 40) + wordN (beW v) := by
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
`adrs_words(z, e >> z)`, whose bytes are `0 0 BE32(z) BE32(e >> z)` (`nodeAddr_bytes`). -/
theorem nodeAddr_word {b : ℕ → ℕ} (hb : ∀ u, u < 4 → b u < 256) {w s : ℕ} (hw : w < 4) (hs : s ≤ 8)
    {q : ℕ → E} (hq : ∀ u, w < u → u < 4 → q u = wordN (beW (b u * 2 ^ (8 * u - (8 * w + s))))) :
    wordN (adrsW (8 * w + s) (b w / 2 ^ s)) + ∑ u ∈ Finset.Ico (w + 1) 4, q u =
      wordN (adrsW (8 * w + s)
        ((b 0 + 2 ^ 8 * b 1 + 2 ^ 16 * b 2 + 2 ^ 24 * b 3) / 2 ^ (8 * w + s))) := by
  rw [wordN_adrsW (z := 8 * w + s) (by omega) (b w / 2 ^ s), adrsW_eq]
  exact nodeAddr_word_parts hb hw hs hq

/-- **A node's address word's bytes**: `w2 = z`, `w3 = v`, the key pair's last two bytes zero. -/
theorem nodeAddr_bytes {z v : ℕ} (hz : z < 256) :
    addrBytes (wordN (adrsW z v)) =
      (HashSig.bigEndian 4 0).drop 2 ++ HashSig.bigEndian 4 z ++ HashSig.bigEndian 4 v := by
  have hlt := node_lt hz v
  rw [adrsW_eq, addrBytes_wordN (by omega)]
  have : z * 2 ^ 40 + beW v = leNum [0, 0, 0, 0, 0, z, v / 2 ^ 24 % 256, v / 2 ^ 16 % 256,
      v / 2 ^ 8 % 256, v % 256] := by
    simp only [leNum, beW]
    norm_num
    omega
  rw [this, show (10 : ℕ) = [0, 0, 0, 0, 0, z, v / 2 ^ 24 % 256, v / 2 ^ 16 % 256,
      v / 2 ^ 8 % 256, v % 256].length from rfl, leBytes_leNum (by simp; omega), bigEndian_four_drop,
    bigEndian_four_small hz, bigEndian_four]
  simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.cons.injEq,
    Nat.toUInt8, uint8_ofNat_eq_iff]
  norm_num

/-- **The high limb condition** (`th_one_holds`) of a chain step's address word. -/
theorem chainAddr_shr16 {e i j : ℕ} (hi : i < 256) (hj : j < 256) {a : E}
    (ha : a = wordN (kpNum e) + wordN (adrsW i j)) : (a.limb 1).lane >>> 16 = 0 := by
  rw [adrsW_small hj] at ha
  have hn : kpNum e ^^^ (i * 2 ^ 40 + j * 2 ^ 72) = kpNum e + (i * 2 ^ 40 + j * 2 ^ 72) := by
    rw [show i * 2 ^ 40 + j * 2 ^ 72 = 2 ^ 40 * (i + 2 ^ 32 * j) by ring, Nat.xor_comm,
      two_pow_mul_xor (by unfold kpNum; omega)]
    ring
  rw [ha, wordN_add, hn]
  exact wordN_limb1_shr16 (by unfold kpNum; omega)

/-- **The high limb condition** of a node's address word. -/
theorem nodeAddr_shr16 {z v : ℕ} (hz : z < 256) {a : E} (ha : a = wordN (adrsW z v)) :
    (a.limb 1).lane >>> 16 = 0 := by
  rw [ha]; exact wordN_limb1_shr16 (node_lt hz v)

/-- **The key pair's cell as an address word** (the one-time key's hash): `w2 = w3 = 0`. -/
theorem kpAddr_bytes {e : ℕ} {a : E} (ha : a = wordN (kpNum e)) :
    addrBytes a = (HashSig.bigEndian 4 e).drop 2 ++ HashSig.bigEndian 4 0 ++ HashSig.bigEndian 4 0 :=
  chainAddr_bytes (i := 0) (j := 0) (by norm_num) (by norm_num) (by
    rw [ha, wordN_add]; simp [adrsW])

/-- **The high limb condition** of the key pair's cell. -/
theorem kpAddr_shr16 {e : ℕ} {a : E} (ha : a = wordN (kpNum e)) : (a.limb 1).lane >>> 16 = 0 := by
  rw [ha]; exact wordN_limb1_shr16 (by unfold kpNum; omega)

/-! ### A leanXMSS row's prefix -/

/-- **A chain step's row prefix**: `P ‖ address 0 0 ty e i j`, `ty` the chain type (the cell's
type byte, zero in the guest's `tc`). -/
theorem thPre_xmss_step {c0 t a : E} {P : HashSig.PublicParameter} {p4 e ty i j : ℕ}
    (hP : (HashSig.littleEndianBytes 20 P).drop 16 = leBytes p4 4) (hp : p4 < 2 ^ 32)
    (hty : ty < 256) (hi : i < 256) (hj : j < 256)
    (h0 : cellBytes c0 = (HashSig.littleEndianBytes 20 P).take 16)
    (ht : t = wordN (p4 + 2 ^ 104 * ty + 2 ^ 112 * (e / 2 ^ 24 % 256) + 2 ^ 120 * (e / 2 ^ 16 % 256)))
    (ha : a = wordN (kpNum e) + wordN (adrsW i j)) :
    thPre c0 t a = HashSig.littleEndianBytes 20 P ++ HashSig.address 0 0 ty e i j :=
  thPre_xmss h0 (tcell_thPre hP hp hty ht) (chainAddr_bytes hi hj ha)

/-- **The one-time key's row prefix**: `P ‖ address 0 0 ty e 0 0`. -/
theorem thPre_xmss_key {c0 t a : E} {P : HashSig.PublicParameter} {p4 e ty : ℕ}
    (hP : (HashSig.littleEndianBytes 20 P).drop 16 = leBytes p4 4) (hp : p4 < 2 ^ 32)
    (hty : ty < 256) (h0 : cellBytes c0 = (HashSig.littleEndianBytes 20 P).take 16)
    (ht : t = wordN (p4 + 2 ^ 104 * ty + 2 ^ 112 * (e / 2 ^ 24 % 256) + 2 ^ 120 * (e / 2 ^ 16 % 256)))
    (ha : a = wordN (kpNum e)) :
    thPre c0 t a = HashSig.littleEndianBytes 20 P ++ HashSig.address 0 0 ty e 0 0 :=
  thPre_xmss h0 (tcell_thPre hP hp hty ht) (kpAddr_bytes ha)

/-- **A node's row prefix**: `P ‖ address 0 0 ty 0 z v`, `t = h4 + LX_NODE_TYPE`. -/
theorem thPre_xmss_node {c0 t a : E} {P : HashSig.PublicParameter} {p4 ty z v : ℕ}
    (hP : (HashSig.littleEndianBytes 20 P).drop 16 = leBytes p4 4) (hp : p4 < 2 ^ 32)
    (hty : ty < 256) (hz : z < 256) (h0 : cellBytes c0 = (HashSig.littleEndianBytes 20 P).take 16)
    (ht : t = wordN (p4 + 2 ^ 104 * ty)) (ha : a = wordN (adrsW z v)) :
    thPre c0 t a = HashSig.littleEndianBytes 20 P ++ HashSig.address 0 0 ty 0 z v :=
  thPre_xmss h0 (tcell_thPre (e := 0) hP hp hty (by rw [ht]; simp)) (by rw [ha]; exact nodeAddr_bytes hz)

end
end LeanVM.Guest.B1.Sig
