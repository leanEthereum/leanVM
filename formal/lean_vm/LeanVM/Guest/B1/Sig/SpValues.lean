/-
  LeanVM.Guest.B1.Sig.SpValues

  The guest's compile-time address words `be_word` and `be24`, and the words an honest
  leanSPHINCS run gives the index's pieces, its T cells and its Q and G cells.
-/

module

public import Statement.LeanVmGuestProver
public import LeanVM.Guest.Word
import LeanVM.Guest.Value.Bits
import LeanVM.Guest.Value.FieldBits
import LeanVM.Semantics.KeccakBytes
import LeanVM.Parameters.Field
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# The address words of the guest's arms, and the index's words

`be_word(v, lo, z)` and `be24(v, lo)` of `guests/lean_ethereum.py`, verbatim (`beWordN`,
`be24N`): the integers whose bits a dispatch arm `SET`s into an address word's `w3` (lane bits `32`
to `64`) and a T cell's tree (lane bits `0` to `24`). As words they are the hints' `indexWord` and
`treeWord` of the same number (`word_beWordN`, `word_be24N`), both additive in it
(`indexWord_xor`, `treeWord_xor`).

The leanSPHINCS index's pieces, as `sphincsHints` splits a 28-bit index (`l₀`, `l₁`, `l₂`, `l₂`
above its bits `3` and `11`), spell the digest's bytes `20` to `23` the windows dispatch on
(`spIndex_bytes`); each window's arm rebuilds a piece from the next (`lowWord_split`); the guest's
`tree0` is the bottom tree's `treeWord` (`tree0_honest`), its `G` cells sum to the top leaf's
(`topG_sum`), and `key0`, `key1`, `key2` are each layer's tree and leaf words (`key0_honest`,
`key1_honest`, `key2_honest`). The `Q` cells the hints push are the arms' `be_word`s
(`forsQ_honest`, `topQ_honest`), and so are the `G` cells (`topG_honest`).

A layer's counter slot `[counter + 2^32, 0]` holds the counter's four bytes, then the padding's
`0x01` (`counter_slot`; `slotValue a b` is `placedBytes 0 a b`).

A node's address word `z x^24 + BE32(j) x^32` is what each arm's constant and the hinted cells above
it add up to: a FORS tree's low and high nodes (`forsLow_addr`, `forsHigh_addr`), a lower layer's
(`lowPath_addr`), the top layer's three windows' (`topW0_addr`, `topW1_addr`, `topW2_addr`, the top
leaf `topLeaf`). A key's lane `3`, its tree's and leaf's words plus a type, spells
`BE24(tree) ‖ t ‖ BE32(leaf)` (`keyLane_bytes`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Prover LeanVM.Protocol.Verifier
open LeanVM.Protocol.KeccakHash

@[expose] public section

/-- `be_word(v, lo, z)`: `BE32((v 2^lo) >> z)` at lane bits `32` to `64`. -/
def beWordN (v lo z : Nat) : Nat :=
  v * 2 ^ lo / 2 ^ z % 256 * 2 ^ 56 + v * 2 ^ lo / 2 ^ (z + 8) % 256 * 2 ^ 48 +
    v * 2 ^ lo / 2 ^ (z + 16) % 256 * 2 ^ 40 + v * 2 ^ lo / 2 ^ (z + 24) % 256 * 2 ^ 32

/-- `be24(v, lo)`: `BE24(v 2^lo)` at lane bits `0` to `24`. -/
def be24N (v lo : Nat) : Nat :=
  v * 2 ^ lo % 256 * 2 ^ 16 + v * 2 ^ lo / 2 ^ 8 % 256 * 2 ^ 8 + v * 2 ^ lo / 2 ^ 16 % 256

/-! ## Words of numbers -/

theorem word_add_word (a b c d : ℕ) : word a b + word c d = word (a ^^^ c) (b ^^^ d) := by
  rw [word, word, word, add_limbs, K.ofBits_xor, K.ofBits_xor, K.ofBits_zero, add_zero]

theorem word_mul_two_pow {a s : ℕ} (h : 2 ^ s * a < 2 ^ 64) :
    word a 0 * word (2 ^ s) 0 = word (2 ^ s * a) 0 := by
  rw [show word a 0 = ofK (K.ofBits a) from rfl, show word (2 ^ s) 0 = ofK (K.ofBits (2 ^ s)) from rfl,
    ← ofK_mul, mul_comm, Value.ofBits_two_pow_mul h]
  rfl

theorem word_add_low {a b s : ℕ} (hb : b < 2 ^ s) :
    word (2 ^ s * a) 0 + word b 0 = word (2 ^ s * a + b) 0 := by
  rw [word_add_word, Value.two_pow_mul_xor hb, Nat.xor_self]

theorem lowWord_eq (n : ℕ) : lowWord n = word n 0 := rfl

/-- `g^s` below the first reduction is the word `2^s`. -/
theorem gen_pow_word {s : ℕ} (hs : s < 64) : gen ^ s = word (2 ^ s) 0 := by
  rw [Value.gen_pow_eq_ofK, addressOfIndex, Value.g_pow_eq_ofBits hs]
  rfl

/-- **An arm's piece**: a number below `2^64` is its part above bit `n` times `x^n` plus its low
`n` bits. -/
theorem lowWord_split {a : ℕ} (n : ℕ) (ha : a < 2 ^ 64) :
    lowWord a = lowWord (a / 2 ^ n) * word (2 ^ n) 0 + lowWord (a % 2 ^ n) := by
  rw [lowWord_eq, lowWord_eq, lowWord_eq, word_mul_two_pow (lt_of_le_of_lt (Nat.mul_div_le a _) ha),
    word_add_low (Nat.mod_lt _ (by positivity)), Nat.div_add_mod]

/-- The `K` word of a lane, from the number it spells. -/
theorem ofK_ofLane {n : ℕ} {w : UInt64} (h : UInt64.ofNat n = w) : ofK (K.ofLane w) = word n 0 := by
  subst h; rfl

/-- The bytes of a lane holding four bytes at bits `32` to `64`, big endian. -/
theorem lane_be4 {b0 b1 b2 b3 k : ℕ} (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256)
    (hk : k < 8) : (b0 * 2 ^ 56 + b1 * 2 ^ 48 + b2 * 2 ^ 40 + b3 * 2 ^ 32) % 2 ^ 64 / 2 ^ (8 * k) % 256 =
      [0, 0, 0, 0, b3, b2, b1, b0].getD k 0 := by
  interval_cases k <;> simp <;> omega

/-- The bytes of a lane holding three bytes at bits `0` to `24`, big endian. -/
theorem lane_be3 {b0 b1 b2 k : ℕ} (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (hk : k < 8) :
    (b2 + b1 * 2 ^ 8 + b0 * 2 ^ 16) % 2 ^ 64 / 2 ^ (8 * k) % 256 = [b2, b1, b0, 0, 0, 0, 0, 0].getD k 0 := by
  interval_cases k <;> simp <;> omega

/-- **`indexWord v`** is the number of `BE32(v)` at lane bits `32` to `64`. -/
theorem indexWord_eq (v : ℕ) : indexWord v =
    word (v % 256 * 2 ^ 56 + v / 2 ^ 8 % 256 * 2 ^ 48 + v / 2 ^ 16 % 256 * 2 ^ 40 + v / 2 ^ 24 % 256 * 2 ^ 32) 0 := by
  refine ofK_ofLane (eq_of_bytes fun k hk => ?_)
  rw [byteOf_littleEndianLane _ hk]
  apply UInt8.toNat_inj.mp
  rw [byteOf_toNat _ _ hk, UInt64.toNat_ofNat', lane_be4 (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hk]
  interval_cases k <;> simp [HashSig.bigEndian]

/-- **`treeWord v`** is the number of `BE24(v)` at lane bits `0` to `24`. -/
theorem treeWord_eq (v : ℕ) : treeWord v = word (v / 2 ^ 16 % 256 + v / 2 ^ 8 % 256 * 2 ^ 8 + v % 256 * 2 ^ 16) 0 := by
  refine ofK_ofLane (eq_of_bytes fun k hk => ?_)
  rw [byteOf_littleEndianLane _ hk]
  apply UInt8.toNat_inj.mp
  rw [byteOf_toNat _ _ hk, UInt64.toNat_ofNat', lane_be3 (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))
    (Nat.mod_lt _ (by decide)) hk]
  interval_cases k <;> simp [HashSig.bigEndian]

/-- **`be_word(v, lo, z)` is the address word of `(v 2^lo) >> z`.** -/
theorem word_beWordN (v lo z : ℕ) : word (beWordN v lo z) 0 = indexWord (v * 2 ^ lo / 2 ^ z) := by
  rw [indexWord_eq, beWordN]
  simp only [Nat.pow_add, ← Nat.div_div_eq_div_mul]

/-- **`be24(v, lo)` is the tree word of `v 2^lo`.** -/
theorem word_be24N (v lo : ℕ) : word (be24N v lo) 0 = treeWord (v * 2 ^ lo) := by
  rw [treeWord_eq, be24N]
  congr 1
  omega

theorem toUInt8_xor (a b : ℕ) : (a ^^^ b).toUInt8 = a.toUInt8 ^^^ b.toUInt8 := by
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_xor, Nat.toUInt8, UInt8.toNat_ofNat']
  exact Nat.xor_mod_two_pow (n := 8)

/-- A byte of `XOR`ed numbers is the bytes' `XOR`. -/
theorem toUInt8_div_xor (a b j : ℕ) : ((a ^^^ b) / 2 ^ j).toUInt8 = (a / 2 ^ j).toUInt8 ^^^ (b / 2 ^ j).toUInt8 := by
  rw [← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_xor_distrib, toUInt8_xor]

/-- **`indexWord` is additive.** -/
theorem indexWord_xor (a b : ℕ) : indexWord (a ^^^ b) = indexWord a + indexWord b := by
  refine (congrArg ofK (show K.ofLane _ = K.ofLane _ + K.ofLane _ from
    congrArg K.ofLane (eq_of_bytes fun k hk => ?_))).trans (ofK_add _ _)
  rw [byteOf_xor, byteOf_littleEndianLane _ hk, byteOf_littleEndianLane _ hk,
    byteOf_littleEndianLane _ hk]
  interval_cases k <;> simp only [HashSig.bigEndian] <;> simp <;>
    first | exact toUInt8_div_xor a b 24 | exact toUInt8_div_xor a b 16 | exact toUInt8_div_xor a b 8

/-- **`treeWord` is additive.** -/
theorem treeWord_xor (a b : ℕ) : treeWord (a ^^^ b) = treeWord a + treeWord b := by
  refine (congrArg ofK (show K.ofLane _ = K.ofLane _ + K.ofLane _ from
    congrArg K.ofLane (eq_of_bytes fun k hk => ?_))).trans (ofK_add _ _)
  rw [byteOf_xor, byteOf_littleEndianLane _ hk, byteOf_littleEndianLane _ hk,
    byteOf_littleEndianLane _ hk]
  interval_cases k <;> simp only [HashSig.bigEndian] <;> simp <;>
    first | exact toUInt8_div_xor a b 16 | exact toUInt8_div_xor a b 8

/-- A mask of `k` bits from bit `lo` keeps the number's bits `lo` to `lo + k - 1`. -/
theorem and_mask (n k lo : ℕ) : n &&& (2 ^ k - 1) * 2 ^ lo = n / 2 ^ lo % 2 ^ k * 2 ^ lo := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  by_cases h : lo ≤ i
  · simp only [ge_iff_le, h, decide_true, Bool.true_and, Nat.sub_add_cancel h]
    cases n.testBit i <;> simp
  · simp [h]

/-! ## The counter slot -/

/-- **A slot holding a word of `K` below `2^64`**: its eight bytes, then zeros. -/
theorem placedBytes_word {N : ℕ} (h : N < 2 ^ 64) :
    placedBytes 0 (word N 0) 0 = (List.range 8).map (fun k => (N / 2 ^ (8 * k)).toUInt8) ++ List.replicate 10 0 := by
  have hb : ∀ k < 8, (UInt64.ofNat N >>> (8 * k).toUInt64).toUInt8 = (N / 2 ^ (8 * k)).toUInt8 := by
    intro k hk
    apply UInt8.toNat_inj.mp
    rw [show (UInt64.ofNat N >>> (8 * k).toUInt64).toUInt8 = byteOf (UInt64.ofNat N) k from rfl,
      byteOf_toNat _ _ hk, UInt64.toNat_ofNat', Nat.mod_eq_of_lt h]
    simp [Nat.toUInt8, UInt8.toNat_ofNat']
  simp only [placedBytes, K.toBytes, wordBytes, word, E.limb, Fin.val_zero, Nat.mul_zero,
    List.drop_zero]
  simp [K.ofBits, List.range_succ]
  exact ⟨hb 1 (by omega), hb 2 (by omega), hb 3 (by omega), hb 4 (by omega), hb 5 (by omega), hb 6 (by omega),
    hb 7 (by omega)⟩

/-- **The counter slot** `[counter + 2^32, 0]`, the counter `b0 + b1 g^8 + b2 g^16 + b3 g^24` of
four bytes' words: the four bytes, the padding's `0x01`, zeros. -/
theorem counter_slot (c : List UInt8) (hc : c.length = 4) :
    placedBytes 0 (word (c.getD 0 0).toNat 0 + word (c.getD 1 0).toNat 0 * word (2 ^ 8) 0 +
      word (c.getD 2 0).toNat 0 * word (2 ^ 16) 0 + word (c.getD 3 0).toNat 0 * word (2 ^ 24) 0 +
      word (2 ^ 32) 0) 0 = c ++ 1 :: List.replicate 13 0 := by
  match c, hc with
  | [c0, c1, c2, c3], _ =>
    have h0 := c0.toNat_lt
    have h1 := c1.toNat_lt
    have h2 := c2.toNat_lt
    have h3 := c3.toNat_lt
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [word_mul_two_pow (by omega), word_mul_two_pow (by omega), word_mul_two_pow (by omega),
      add_comm (word c0.toNat 0), word_add_low (by omega), add_comm (word (2 ^ 8 * c1.toNat + c0.toNat) 0),
      word_add_low (by omega), add_comm (word (2 ^ 16 * c2.toNat + (2 ^ 8 * c1.toNat + c0.toNat)) 0),
      word_add_low (by omega), add_comm,
      show (2 : ℕ) ^ 32 = 2 ^ 32 * 1 from rfl, word_add_low (by omega), placedBytes_word (by omega)]
    simp only [List.range_succ, List.range_zero, List.map_append, List.map_cons, List.map_nil]
    have e : ∀ (k : ℕ) (b : UInt8), k % 256 = b.toNat → k.toUInt8 = b := fun k b h =>
      UInt8.toNat_inj.mp (by rw [← h]; simp [Nat.toUInt8, UInt8.toNat_ofNat'])
    rw [e _ c0 (by omega), e _ c1 (by omega), e _ c2 (by omega), e _ c3 (by omega),
      e _ 1 (by simp; omega), e _ 0 (by simp; omega), e _ 0 (by simp; omega), e _ 0 (by simp; omega)]
    rfl

/-! ## Node address words -/

/-- `be_word` is a multiple of `2^32`: its bytes at lane bits `32` to `64`. -/
theorem beWordN_mul (v lo z : ℕ) : beWordN v lo z = 2 ^ 32 * (v * 2 ^ lo / 2 ^ z / 2 ^ 24 % 256 +
    v * 2 ^ lo / 2 ^ z / 2 ^ 16 % 256 * 2 ^ 8 + v * 2 ^ lo / 2 ^ z / 2 ^ 8 % 256 * 2 ^ 16 +
    v * 2 ^ lo / 2 ^ z % 256 * 2 ^ 24) := by
  rw [beWordN]
  simp only [Nat.pow_add, ← Nat.div_div_eq_div_mul]
  generalize v * 2 ^ lo / 2 ^ z = n
  omega

/-- `be_word(v, 0, z)` is `be_word(v >> z, 0, 0)`. -/
theorem beWordN_shift (v lo z : ℕ) : beWordN v lo z = beWordN (v * 2 ^ lo / 2 ^ z) 0 0 := by
  simp only [beWordN, pow_zero, Nat.mul_one, Nat.div_one, Nat.pow_add, ← Nat.div_div_eq_div_mul]

/-- A node's address word `z x^24 + BE32(j) x^32`: the height's word plus the index's. -/
theorem nodeAddr_word {z : ℕ} (hz : z < 2 ^ 8) (j : ℕ) :
    word (z * 2 ^ 24) 0 + indexWord j = word (z * 2 ^ 24 + beWordN j 0 0) 0 := by
  have e := word_beWordN j 0 0
  simp only [pow_zero, Nat.mul_one, Nat.div_one] at e
  rw [← e, beWordN_mul, add_comm, word_add_low (by omega), Nat.add_comm]

/-- A number's high part and low bits shift apart: `(a 2^k + c) >> z` is `(a 2^k) >> z` and
`c >> z` side by side, `c < 2^k`. -/
theorem shift_xor (a : ℕ) {c k : ℕ} (hc : c < 2 ^ k) (z : ℕ) :
    (a * 2 ^ k + c) / 2 ^ z = a * 2 ^ k / 2 ^ z ^^^ c / 2 ^ z := by
  by_cases hz : z ≤ k
  · have e : 2 ^ k = 2 ^ z * 2 ^ (k - z) := by rw [← pow_add]; congr 1; omega
    have hlt : c / 2 ^ z < 2 ^ (k - z) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show k - z + z = k by omega]; exact hc
    rw [e, show a * (2 ^ z * 2 ^ (k - z)) = 2 ^ z * (2 ^ (k - z) * a) by ring, Nat.mul_add_div (by positivity),
      Nat.mul_div_cancel_left _ (by positivity), Value.two_pow_mul_xor hlt]
  · have e : 2 ^ z = 2 ^ k * 2 ^ (z - k) := by rw [← pow_add]; congr 1; omega
    have h0 : c / 2 ^ z = 0 := Nat.div_eq_of_lt (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [h0, Nat.xor_zero, e, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Nat.mul_comm a,
      Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hc, Nat.add_zero, Nat.mul_div_cancel_left _ (by positivity)]

/-- `be_word`s of disjoint parts add as words: `indexWord` of the shifted parts side by side. -/
theorem beWordN_add (a : ℕ) {c k : ℕ} (hc : c < 2 ^ k) (z : ℕ) :
    word (beWordN (a * 2 ^ k) 0 z) 0 + word (beWordN c 0 z) 0 = indexWord ((a * 2 ^ k + c) / 2 ^ z) := by
  rw [word_beWordN, word_beWordN, ← indexWord_xor, shift_xor a hc z]
  simp

/-- A multiple of `2^k` and a number divide by `2^z ≤ 2^k` apart. -/
theorem div_add_high (a c : ℕ) {k z : ℕ} (hz : z ≤ k) : (a * 2 ^ k + c) / 2 ^ z = c / 2 ^ z + a * 2 ^ k / 2 ^ z := by
  have e : a * 2 ^ k = 2 ^ z * (a * 2 ^ (k - z)) := by
    rw [show 2 ^ k = 2 ^ z * 2 ^ (k - z) by rw [← pow_add]; congr 1; omega]; ring
  rw [e, Nat.mul_add_div (Nat.two_pow_pos z), Nat.mul_div_cancel_left _ (Nat.two_pow_pos z), Nat.add_comm]

/-- Two `be_word`s add bytewise when the low number's byte and the high number's low byte do not
carry. -/
theorem beWordN_add_nat {n1 n2 : ℕ} (h : n1 + n2 % 256 < 256) :
    beWordN n1 0 0 + beWordN n2 0 0 = beWordN (n1 + n2) 0 0 := by
  simp only [beWordN, pow_zero, Nat.mul_one, Nat.div_one]
  omega

/-- The arm's own bits and the tree's number add bytewise: no carry. -/
theorem beWordN_merge {ch b z : ℕ} (hb : b < 2 ^ 5) (hz : z ≤ 10) :
    beWordN b 0 z + beWordN ch 10 z = beWordN (ch * 2 ^ 10 + b) 0 z := by
  rw [beWordN_shift b, beWordN_shift ch, beWordN_shift (ch * 2 ^ 10 + b)]
  have e : (ch * 2 ^ 10 + b) * 2 ^ 0 / 2 ^ z = b * 2 ^ 0 / 2 ^ z + ch * 2 ^ 10 / 2 ^ z := by
    rw [pow_zero, Nat.mul_one, Nat.mul_one, div_add_high ch b (by omega : z ≤ 10)]
  rw [e]
  refine beWordN_add_nat ?_
  interval_cases z <;> norm_num <;> omega

/-- The height's word plus a `be_word`: the height's word and the shifted number's `indexWord`. -/
theorem height_beWordN {z : ℕ} (hz : z < 2 ^ 8) (m : ℕ) :
    word (z * 2 ^ 24 + beWordN m 0 z) 0 = word (z * 2 ^ 24) 0 + indexWord (m / 2 ^ z) := by
  have e := word_beWordN m 0 z
  simp only [pow_zero, Nat.mul_one] at e
  rw [← e, beWordN_mul, Nat.add_comm, ← word_add_low (by omega), add_comm]

/-- **A FORS tree's low node `z`'s address word**: the arm's constant `z x^24 + be_word(b, 0, z) +
be_word(ch, 10, z)` plus the high half's `fq[z] = be_word(h, 5, z)` is node `z`'s address, its index
`(ch 2^10 + 32 h + b) >> z`. -/
theorem forsLow_addr {ch h b z : ℕ} (hh : h < 2 ^ 5) (hb : b < 2 ^ 5) (hz : z ≤ 10) :
    word (z * 2 ^ 24 + beWordN b 0 z + beWordN ch 10 z) 0 + word (beWordN h 5 z) 0 =
      word (z * 2 ^ 24 + beWordN ((ch * 2 ^ 10 + h * 2 ^ 5 + b) / 2 ^ z) 0 0) 0 := by
  rw [Nat.add_assoc, beWordN_merge hb hz, height_beWordN (by omega), word_beWordN, add_assoc, ← indexWord_xor,
    nodeAddr_word (by omega)]
  congr 3
  have e1 := shift_xor ch (show b < 2 ^ 10 by omega) z
  have e2 := shift_xor ch (show h * 2 ^ 5 < 2 ^ 10 by omega) z
  have e3 := shift_xor (ch * 2 ^ 5 + h) hb z
  rw [show (ch * 2 ^ 5 + h) * 2 ^ 5 = ch * 2 ^ 10 + h * 2 ^ 5 by ring, e2] at e3
  rw [e1, e3, Nat.xor_assoc, Nat.xor_comm (b / 2 ^ z), ← Nat.xor_assoc]

/-- **A FORS tree's high node `z`'s address word**, `z ≥ 5`: the arm's constant
`z x^24 + be_word(h, 5, z) + be_word(ch, 10, z)` is node `z`'s address, whatever the low half `b`. -/
theorem forsHigh_addr {ch h b z : ℕ} (hh : h < 2 ^ 5) (hb : b < 2 ^ 5) (hz5 : 5 ≤ z) (hz : z ≤ 10) :
    word (z * 2 ^ 24 + beWordN h 5 z + beWordN ch 10 z) 0 =
      word (z * 2 ^ 24 + beWordN ((ch * 2 ^ 10 + h * 2 ^ 5 + b) / 2 ^ z) 0 0) 0 := by
  have hm : beWordN h 5 z + beWordN ch 10 z = beWordN (ch * 2 ^ 10 + h * 2 ^ 5) 0 z := by
    rw [beWordN_shift h, beWordN_shift ch, beWordN_shift (ch * 2 ^ 10 + h * 2 ^ 5)]
    have e : (ch * 2 ^ 10 + h * 2 ^ 5) * 2 ^ 0 / 2 ^ z = h * 2 ^ 5 / 2 ^ z + ch * 2 ^ 10 / 2 ^ z := by
      rw [pow_zero, Nat.mul_one, div_add_high ch _ hz]
    rw [e]
    refine beWordN_add_nat ?_
    clear e
    interval_cases z <;> norm_num <;> omega
  have e : (ch * 2 ^ 10 + h * 2 ^ 5 + b) / 2 ^ z = (ch * 2 ^ 10 + h * 2 ^ 5) / 2 ^ z := by
    rw [show 2 ^ z = 2 ^ 5 * 2 ^ (z - 5) by rw [← pow_add]; congr 1; omega, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul, show ch * 2 ^ 10 + h * 2 ^ 5 = 2 ^ 5 * (ch * 2 ^ 5 + h) by ring,
      Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt hb, Nat.add_zero, Nat.mul_div_cancel_left _ (by norm_num)]
  rw [Nat.add_assoc, hm, height_beWordN (by omega), nodeAddr_word (by omega), e]

/-- **A lower layer's node `z`'s address word**: the arm's constant `z x^24 + be_word(b mod 32, 0, z)`. -/
theorem lowPath_addr (b z : ℕ) :
    word (z * 2 ^ 24 + beWordN (b % 32) 0 z) 0 = word (z * 2 ^ 24 + beWordN (b % 32 / 2 ^ z) 0 0) 0 := by
  rw [beWordN_shift, pow_zero, Nat.mul_one]

/-- `be_word(v, lo, z)` is `be_word(v 2^lo, 0, z)`. -/
theorem beWordN_lo (v lo z : ℕ) : beWordN v lo z = beWordN (v * 2 ^ lo) 0 z := by
  rw [beWordN_shift, beWordN_shift (v * 2 ^ lo), pow_zero, Nat.mul_one]

/-- Low bits below the shift drop out. -/
theorem low_drop (a : ℕ) {c k z : ℕ} (hc : c < 2 ^ k) (hz : k ≤ z) : (a * 2 ^ k + c) / 2 ^ z = a * 2 ^ k / 2 ^ z := by
  rw [shift_xor a hc z, Nat.div_eq_of_lt (lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) hz)), Nat.xor_zero]

/-- The top leaf from its windows' bits: `b0` (`3` bits), `b1` (`8`), `b2`. -/
def topLeaf (b0 b1 b2 : ℕ) : ℕ := b2 * 2 ^ 11 + b1 * 2 ^ 3 + b0

theorem topLeaf_split (b0 b1 b2 z : ℕ) (hb0 : b0 < 2 ^ 3) (hb1 : b1 < 2 ^ 8) :
    topLeaf b0 b1 b2 / 2 ^ z = b2 * 2 ^ 11 / 2 ^ z ^^^ b1 * 2 ^ 3 / 2 ^ z ^^^ b0 / 2 ^ z := by
  rw [topLeaf, show b2 * 2 ^ 11 + b1 * 2 ^ 3 + b0 = (b2 * 2 ^ 8 + b1) * 2 ^ 3 + b0 by ring, shift_xor _ hb0,
    show (b2 * 2 ^ 8 + b1) * 2 ^ 3 = b2 * 2 ^ 11 + b1 * 2 ^ 3 by ring, shift_xor b2 (by omega : b1 * 2 ^ 3 < 2 ^ 11)]

/-- **The top layer's window `0` node `z`'s address word**: the arm's constant
`z x^24 + be_word(b0, 0, z)` plus `pa[z - 1] = qt[z - 1] + qt[z + 2]`, the windows above's parts. -/
theorem topW0_addr {b0 b1 b2 z : ℕ} (hb0 : b0 < 2 ^ 3) (hb1 : b1 < 2 ^ 8) (hz : z < 2 ^ 8) :
    word (z * 2 ^ 24 + beWordN b0 0 z) 0 + (word (beWordN b1 3 z) 0 + word (beWordN b2 11 z) 0) =
      word (z * 2 ^ 24 + beWordN (topLeaf b0 b1 b2 / 2 ^ z) 0 0) 0 := by
  rw [height_beWordN hz, word_beWordN, word_beWordN, ← indexWord_xor, add_assoc, ← indexWord_xor,
    nodeAddr_word hz, topLeaf_split b0 b1 b2 z hb0 hb1, Nat.xor_comm (b0 / 2 ^ z), Nat.xor_comm (b1 * 2 ^ 3 / 2 ^ z)]

/-- **The top layer's window `1` node `z`'s address word**, `z ≥ 3`: the arm's constant
`z x^24 + be_word(b1, 3, z)` plus `qt[z + 2]`, the top window's part. -/
theorem topW1_addr {b0 b1 b2 z : ℕ} (hb0 : b0 < 2 ^ 3) (hb1 : b1 < 2 ^ 8) (hz3 : 3 ≤ z) (hz : z < 2 ^ 8) :
    word (z * 2 ^ 24 + beWordN b1 3 z) 0 + word (beWordN b2 11 z) 0 =
      word (z * 2 ^ 24 + beWordN (topLeaf b0 b1 b2 / 2 ^ z) 0 0) 0 := by
  rw [beWordN_lo, height_beWordN hz, word_beWordN, add_assoc, ← indexWord_xor, nodeAddr_word hz,
    topLeaf_split b0 b1 b2 z hb0 hb1,
    Nat.div_eq_of_lt (lt_of_lt_of_le hb0 (Nat.pow_le_pow_right (by decide) hz3)), Nat.xor_zero, Nat.xor_comm]

/-- **The top layer's window `2` node `z`'s address word**, `z ≥ 11`: the arm's constant
`z x^24 + be_word(b2, 11, z)`. -/
theorem topW2_addr {b0 b1 b2 z : ℕ} (hb0 : b0 < 2 ^ 3) (hb1 : b1 < 2 ^ 8) (hz11 : 11 ≤ z) :
    word (z * 2 ^ 24 + beWordN b2 11 z) 0 = word (z * 2 ^ 24 + beWordN (topLeaf b0 b1 b2 / 2 ^ z) 0 0) 0 := by
  rw [beWordN_shift b2, topLeaf, Nat.add_assoc, low_drop b2 (by omega : b1 * 2 ^ 3 + b0 < 2 ^ 11) hz11]

/-! ## T cells -/

/-- **A key's lane `3`**: its tree's word and its leaf's, plus a type at byte `3`, spell
`BE24(tree) ‖ t ‖ BE32(leaf)`. -/
theorem keyLane_bytes (tree : ℕ) {t : ℕ} (ht8 : t < 2 ^ 8) (leaf : ℕ) :
    K.toBytes ((treeWord tree + indexWord leaf).limb 0 + K.ofBits (t * 2 ^ 24)) =
      HashSig.bigEndian 3 tree ++ HashSig.bigEndian 1 t ++ HashSig.bigEndian 4 leaf := by
  have hl : (HashSig.bigEndian 3 tree ++ HashSig.bigEndian 1 t ++ HashSig.bigEndian 4 leaf).length = 8 := by
    simp [HashSig.bigEndian]
  rw [K.toBytes, wordBytes_eq_map]
  refine List.ext_getElem (by rw [hl]; simp) fun k h1 h2 => ?_
  have hk : k < 8 := by simpa using h1
  rw [List.getElem_map, List.getElem_range]
  show byteOf ((littleEndianLane (HashSig.bigEndian 3 tree) 0 ^^^
    littleEndianLane (List.replicate 4 0 ++ HashSig.bigEndian 4 leaf) 0) ^^^ UInt64.ofNat (t * 2 ^ 24)) k = _
  rw [byteOf_xor, byteOf_xor, byteOf_littleEndianLane _ hk, byteOf_littleEndianLane _ hk]
  have ht : byteOf (UInt64.ofNat (t * 2 ^ 24)) k = if k = 3 then t.toUInt8 else 0 := by
    apply UInt8.toNat_inj.mp
    rw [byteOf_toNat _ _ hk, UInt64.toNat_ofNat']
    split_ifs with h3
    · subst h3; simp only [Nat.toUInt8, UInt8.toNat_ofNat', Nat.reducePow, Nat.reduceMul]; omega
    · simp only [UInt8.toNat_zero]
      rw [Nat.mod_eq_of_lt (show t * 2 ^ 24 < 2 ^ 64 by omega)]
      interval_cases k <;> first | exact absurd rfl h3 | (simp only [Nat.reducePow, Nat.reduceMul]; omega)
  rw [ht]
  interval_cases k <;> simp [HashSig.bigEndian]

/-! ## The index's pieces -/

section Index

variable {d20 d21 d22 d23 : ℕ}

/-- The index the digest's bytes `20` to `23` spell (`Sphincs.messageDigest`). -/
def spIndexOfBytes (d20 d21 d22 d23 : ℕ) : ℕ := (d20 * 2 ^ 16 + d21 * 2 ^ 8 + d22) % 2 ^ 23 * 2 ^ 5 + d23 % 2 ^ 5

/-- **The windows' bytes**: the bottom leaf is byte `23`'s low `5` bits, the middle leaf byte
`22`'s; the top leaf's bits `0` to `2` are byte `22`'s high `3`, its bits `3` to `10` byte `21`,
its bits `11` to `17` byte `20`'s low `7`. -/
theorem spIndex_bytes (h21 : d21 < 256) (h22 : d22 < 256) :
    let i := spIndexOfBytes d20 d21 d22 d23
    i % 2 ^ 5 = d23 % 2 ^ 5 ∧ i / 2 ^ 5 % 2 ^ 5 = d22 % 2 ^ 5 ∧ i / 2 ^ 10 % 2 ^ 3 = d22 / 2 ^ 5 ∧
      i / 2 ^ 10 / 2 ^ 3 % 2 ^ 8 = d21 ∧ i / 2 ^ 10 / 2 ^ 11 = d20 % 2 ^ 7 ∧ i < 2 ^ 28 := by
  simp only [spIndexOfBytes]
  omega

end Index

section Pieces

variable {index : ℕ}

/-- Char two: a word added twice cancels. -/
theorem add_add_self (a b : E) : a + b + a = b := by
  rw [add_comm a b, add_assoc, Value.e_add_self, add_zero]

/-- **The bottom tree's word** (`tree0`): with the pieces of a 28-bit index, the guest's
`H11 + x^8 (H3 + x^8 H11) + x^16 (L1 + x^5 (L2 + x^3 H3))` is `treeWord` of its tree, `index / 2^5`. -/
theorem tree0_honest (h : index < 2 ^ 28) :
    lowWord (index / 2 ^ 10 / 2 ^ 11) + word (2 ^ 8) 0 * (lowWord (index / 2 ^ 10 / 2 ^ 3) +
      word (2 ^ 8) 0 * lowWord (index / 2 ^ 10 / 2 ^ 11)) + word (2 ^ 16) 0 * (lowWord (index / 2 ^ 5 % 2 ^ 5) +
      word (2 ^ 5) 0 * (lowWord (index / 2 ^ 10) + word (2 ^ 3) 0 * lowWord (index / 2 ^ 10 / 2 ^ 3))) =
      treeWord (index / 2 ^ 5) := by
  have h11 : index / 2 ^ 10 / 2 ^ 3 / 2 ^ 8 = index / 2 ^ 10 / 2 ^ 11 := by omega
  have hH3 := lowWord_split 8 (a := index / 2 ^ 10 / 2 ^ 3) (by omega)
  have hL2 := lowWord_split 3 (a := index / 2 ^ 10) (by omega)
  rw [h11] at hH3
  have e1 : lowWord (index / 2 ^ 10 / 2 ^ 3) + word (2 ^ 8) 0 * lowWord (index / 2 ^ 10 / 2 ^ 11) =
      lowWord (index / 2 ^ 10 / 2 ^ 3 % 2 ^ 8) := by
    rw [hH3, mul_comm (lowWord (index / 2 ^ 10 / 2 ^ 11)), add_add_self]
  have e2 : lowWord (index / 2 ^ 10) + word (2 ^ 3) 0 * lowWord (index / 2 ^ 10 / 2 ^ 3) =
      lowWord (index / 2 ^ 10 % 2 ^ 3) := by
    rw [hL2, mul_comm (lowWord (index / 2 ^ 10 / 2 ^ 3)), add_add_self]
  rw [e1, e2]
  simp only [lowWord_eq]
  rw [mul_comm (word (2 ^ 8) 0), word_mul_two_pow (by omega), mul_comm (word (2 ^ 5) 0),
    word_mul_two_pow (by omega), add_comm (word (index / 2 ^ 5 % 2 ^ 5) 0), word_add_low (by omega),
    mul_comm (word (2 ^ 16) 0), word_mul_two_pow (by omega), add_comm (word (index / 2 ^ 10 / 2 ^ 11) 0),
    word_add_low (by omega), add_comm, word_add_low (by omega), treeWord_eq]
  congr 1
  omega

/-- A leaf word: `BE32(v)` at bytes `4` to `7` of a lane, `v < 2^8`, is `x^56 v`. -/
theorem indexWord_byte {v : ℕ} (hv : v < 2 ^ 8) : indexWord v = word (2 ^ 56) 0 * lowWord v := by
  rw [indexWord_eq, lowWord_eq, mul_comm (word (2 ^ 56) 0), word_mul_two_pow (by omega)]
  congr 1
  omega

/-- **Layer `0`'s key word** `key0 = tree0 + x^56 L0`: its tree's and its leaf's words. -/
theorem key0_honest {t0 : E} (ht : t0 = treeWord (index / 2 ^ 5)) :
    t0 + word (2 ^ 56) 0 * lowWord (index % 2 ^ 5) =
      treeWord (Sphincs.position index 0).1 + indexWord (Sphincs.position index 0).2 := by
  have hp : Sphincs.position index 0 = (index / 2 ^ 5, index % 2 ^ 5) := by
    simp [Sphincs.position, Sphincs.layerHeights]
  rw [ht, hp, indexWord_byte (v := index % 2 ^ 5) (by omega)]

/-- **Layer `1`'s key word** `key1 = top + x^56 L1`, `top` the top leaf's tree word. -/
theorem key1_honest {top : E} (ht : top = treeWord (index / 2 ^ 10)) :
    top + word (2 ^ 56) 0 * lowWord (index / 2 ^ 5 % 2 ^ 5) =
      treeWord (Sphincs.position index 1).1 + indexWord (Sphincs.position index 1).2 := by
  have hp : Sphincs.position index 1 = (index / 2 ^ 10, index / 2 ^ 5 % 2 ^ 5) := by
    simp only [Sphincs.position, Sphincs.layerHeights]
    norm_num [Nat.div_div_eq_div_mul]
  rw [ht, hp, indexWord_byte (v := index / 2 ^ 5 % 2 ^ 5) (by omega)]

/-- **Layer `2`'s key word** `key2 = x^40 top`: tree `0`, the top leaf `l₂ < 2^18`. -/
theorem key2_honest (h : index < 2 ^ 28) {top : E} (ht : top = treeWord (index / 2 ^ 10)) :
    word (2 ^ 40) 0 * top =
      treeWord (Sphincs.position index 2).1 + indexWord (Sphincs.position index 2).2 := by
  have hp : Sphincs.position index 2 = (0, index / 2 ^ 10) := by
    simp only [Sphincs.position, Sphincs.layerHeights]
    norm_num [Nat.div_div_eq_div_mul]
    omega
  rw [ht, hp, treeWord_eq, treeWord_eq, indexWord_eq, mul_comm, word_mul_two_pow (by omega), word_add_word]
  congr 1
  simp only [Nat.zero_div, Nat.zero_mod, zero_mul, add_zero, Nat.zero_xor]
  omega

/-! ## The `G` and `Q` cells -/

/-- **The `G` cells the hints push** (`sp_g`) are the window arms' `be24`s at the top leaf's
windows. -/
theorem topG_honest (l₂ : ℕ) :
    spTopWindows.map (fun mask => treeWord (l₂ &&& mask)) =
      [word (be24N (l₂ % 2 ^ 3) 0) 0, word (be24N (l₂ / 2 ^ 3 % 2 ^ 8) 3) 0,
        word (be24N (l₂ / 2 ^ 11 % 2 ^ 7) 11) 0] := by
  simp only [spTopWindows, List.map_cons, List.map_nil, word_be24N]
  rw [show (2 : ℕ) ^ 3 - 1 = (2 ^ 3 - 1) * 2 ^ 0 from rfl, and_mask, and_mask, and_mask, Nat.pow_zero,
    Nat.div_one]

/-- **The `G` cells sum to the top leaf's tree word** (`top`), `l₂ < 2^18`. -/
theorem topG_sum {l₂ : ℕ} (h : l₂ < 2 ^ 18) :
    word (be24N (l₂ % 2 ^ 3) 0) 0 + word (be24N (l₂ / 2 ^ 3 % 2 ^ 8) 3) 0 +
      word (be24N (l₂ / 2 ^ 11 % 2 ^ 7) 11) 0 = treeWord l₂ := by
  rw [word_be24N, word_be24N, word_be24N, ← treeWord_xor, ← treeWord_xor, Nat.pow_zero, Nat.mul_one,
    Nat.mul_comm (l₂ / 2 ^ 3 % 2 ^ 8), Nat.mul_comm (l₂ / 2 ^ 11 % 2 ^ 7), Nat.xor_comm (l₂ % 2 ^ 3),
    Value.two_pow_mul_xor (by omega), Nat.xor_comm _ (2 ^ 11 * _), Value.two_pow_mul_xor (by omega)]
  congr 1
  omega

/-- **A FORS tree's `Q` cells** (`sp_fors_q`): its leaf index's high half's part of node `z`'s
address word is the high arm's `be_word(h, 5, z)`. -/
theorem forsQ_honest (s z : ℕ) : indexWord (s / 2 ^ 5 * 2 ^ 5 / 2 ^ z) = word (beWordN (s / 2 ^ 5) 5 z) 0 :=
  (word_beWordN _ _ _).symm

/-- **The top layer's `Q` cells** (`sp_top_q`): window `1`'s parts of nodes `1` to `3`, then window
`2`'s of nodes `1` to `11`, are those windows' arms' `be_word`s. -/
theorem topQ_honest (l₂ : ℕ) :
    windowQ l₂ (spTopWindows.getD 1 0) 3 ++ windowQ l₂ (spTopWindows.getD 2 0) 11 =
      (List.range 3).map (fun z => word (beWordN (l₂ / 2 ^ 3 % 2 ^ 8) 3 (z + 1)) 0) ++
        (List.range 11).map (fun z => word (beWordN (l₂ / 2 ^ 11 % 2 ^ 7) 11 (z + 1)) 0) := by
  simp only [windowQ, spTopWindows, List.getD_cons_succ, List.getD_cons_zero, word_beWordN]
  rw [and_mask l₂ 8 3, and_mask l₂ 7 11]

end Pieces

end
end LeanVM.Guest.B1.Sig
