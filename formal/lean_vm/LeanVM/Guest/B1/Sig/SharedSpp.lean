/-
  LeanVM.Guest.B1.Sig.SharedSpp

  A tree node's address word and prefix: the word `z x^40 + BE32(j) x^48` the check's node rows
  read, and the prefix `P ‖ address` it makes with a T cell.
-/

module

public import LeanVM.Guest.B1.Sig.ClaimHint
public import LeanVM.Guest.B1.Sig.SphincsRef
public import LeanVM.Guest.B1.Sig.WotsRef
public import Statement.LeanSphincs
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# A tree node's prefix

A node `(z, j)` of a tree of the hypertree is hashed under the address `layer ‖ tree ‖ 2 ‖ 0 ‖ z ‖
j` (`HashSig.address`). The row `th_node` reads it as `P ‖ address` in `thPre`: `EP0` and the T cell
hold `P` and the first twelve bytes of the address (`SpTCell`), the address word `a`'s first ten
bytes (as a `K` pair) the key pair's last two bytes (zero), `z` and `j`, all big endian. That word
is the number `spNodeAddr z j = z 2^40 + BE32(j) 2^48` (`spBeWord`), and `thPre_node` shows
the prefix.

The number is an `XOR` too (`spNodeAddr_eq_xor`), and `spBeWord` distributes over it
(`spBeWord_xor`), so the arms' pieces of a word, constants and the `q` cells the windows above pin,
add up to the node's word (`wordN_add_wordN`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Value LeanVM.Guest.Value.Keccak LeanVM.Guest

@[expose] public section

/-! ## The prefix -/

theorem length_bigEndian' (w x : ℕ) : (HashSig.bigEndian w x).length = w := by simp [HashSig.bigEndian]

/-- **A tree node's address word** as a number: `z` at byte `5` of the cell, `BE32(j)` at bytes `6`
to `9`. -/
def spNodeAddr (z j : ℕ) : ℕ := z * 2 ^ 40 + spBeWord j

/-- **The T cell and `EP0`** of a tree's hashes (`spC0`, `spTl l`): `P`'s first sixteen bytes, then
its last four, the layer, the tree's eight bytes, the type `2` and the key pair's first two bytes
(zero). -/
structure SpTCell (c0 t : E) (P : List UInt8) (layer tree : ℕ) : Prop where
  c0 : cellBytes c0 = P.take 16
  t : cellBytes t = P.drop 16 ++ HashSig.bigEndian 1 layer ++ HashSig.bigEndian 8 tree ++
    HashSig.bigEndian 1 Sphincs.AddressType.tree ++ [0, 0]

/-- The number a word of a number below `2^128` holds. -/
theorem cellNat_wordN {n : ℕ} (h : n < 2 ^ 128) : cellNat (wordN n) = n := by
  simp only [cellNat, wordN, word, ofLimbs_limb0, ofLimbs_limb1, kToNat_ofBits]
  omega

theorem cellBytes_wordN {n : ℕ} (h : n < 2 ^ 128) : cellBytes (wordN n) = leBytes n 16 := by
  rw [cellBytes_eq_leBytes, cellNat_wordN h]

/-- A word's first ten bytes: its low limb and the first two bytes of its high limb. -/
theorem lane_take {n : ℕ} (h : n < 2 ^ 128) :
    K.toBytes ((wordN n).limb 0) ++ (K.toBytes ((wordN n).limb 1)).take 2 = leBytes n 10 := by
  have e : (cellBytes (wordN n)).take 10 = leBytes n 10 := by
    rw [cellBytes_wordN h, ← leBytes_append n 10 6, List.take_left' (length_leBytes n 10)]
  have l0 : (K.toBytes ((wordN n).limb 0)).length = 8 := by rw [kBytes_eq]; simp
  rw [← e, cellBytes, List.take_append, l0, List.take_of_length_le (show (K.toBytes ((wordN n).limb 0)).length ≤ 10 by omega)]

/-- Ten bytes of a packed number. -/
theorem leBytes_pack {z A B C : ℕ} (D : ℕ) (hz : z < 256) (hA : A < 256) (hB : B < 256) (hC : C < 256) :
    leBytes (z * 2 ^ 40 + A * 2 ^ 48 + B * 2 ^ 56 + C * 2 ^ 64 + D * 2 ^ 72) 10 =
      [0, 0, 0, 0, 0, UInt8.ofNat z, UInt8.ofNat A, UInt8.ofNat B, UInt8.ofNat C, UInt8.ofNat D] := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [getElem_leBytes]
  simp only [length_leBytes] at h1
  apply UInt8.toNat_inj.mp
  rw [toNat_uint8_ofNat]
  interval_cases i <;> simp <;> omega

/-- **A node's address word's bytes**: the key pair's last two (zero), `z` and `j` big endian. -/
theorem leBytes_nodeAddr {z j : ℕ} (hz : z < 256) :
    leBytes (spNodeAddr z j) 10 = [0, 0] ++ HashSig.bigEndian 4 z ++ HashSig.bigEndian 4 j := by
  have e4 : ∀ x, HashSig.bigEndian 4 x =
      [(x / 256 ^ 3).toUInt8, (x / 256 ^ 2).toUInt8, (x / 256 ^ 1).toUInt8, (x / 256 ^ 0).toUInt8] :=
    fun _ => rfl
  have hp : spNodeAddr z j = z * 2 ^ 40 + j / 2 ^ 24 % 256 * 2 ^ 48 + j / 2 ^ 16 % 256 * 2 ^ 56 +
      j / 2 ^ 8 % 256 * 2 ^ 64 + j % 256 * 2 ^ 72 := by
    simp only [spNodeAddr, spBeWord]
    ring
  rw [hp, leBytes_pack _ hz (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)), e4, e4, Nat.div_eq_of_lt (show z < 256 ^ 3 by omega),
    Nat.div_eq_of_lt (show z < 256 ^ 2 by omega), Nat.div_eq_of_lt (show z < 256 ^ 1 by omega)]
  simp [Nat.toUInt8, uint8_ofNat_eq_iff]

/-- **A tree node's prefix** is `P ‖ address`. -/
theorem thPre_node {c0 t : E} {P : List UInt8} {l tree z j : ℕ}
    (hc : SpTCell c0 t P l tree) (hz : z < 256) :
    thPre c0 t (wordN (spNodeAddr z j)) =
      P ++ HashSig.address l tree Sphincs.AddressType.tree 0 z j := by
  have hlt : spNodeAddr z j < 2 ^ 128 := by
    simp only [spNodeAddr, spBeWord]
    omega
  rw [thPre, hc.c0, hc.t, List.append_assoc (P.take 16 ++ _), lane_take hlt, leBytes_nodeAddr hz]
  have e0 : HashSig.bigEndian 4 0 = [0, 0, 0, 0] := rfl
  rw [HashSig.address, e0]
  conv_rhs => rw [← List.take_append_drop 16 P]
  simp only [List.append_assoc, List.cons_append, List.nil_append]

/-! ## The word as an `XOR` -/

/-- The word of an `XOR` is the sum of the words. -/
theorem wordN_add_wordN (a b : ℕ) : wordN a + wordN b = wordN (a ^^^ b) := by
  rw [wordN, wordN, wordN, word_add_word, Nat.xor_mod_two_pow]
  congr 1
  simp only [← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib]

theorem spBeWord_eq (v : ℕ) : spBeWord v = 2 ^ 48 * (v / 2 ^ 24 % 256 + v / 2 ^ 16 % 256 * 2 ^ 8 +
    v / 2 ^ 8 % 256 * 2 ^ 16 + v % 256 * 2 ^ 24) := by
  unfold spBeWord
  ring

/-- **A node's address word is the `XOR` of its parts**: `z` at byte `5` and `BE32(j)`. -/
theorem spNodeAddr_eq_xor {z : ℕ} (hz : z < 256) (j : ℕ) : spNodeAddr z j = z * 2 ^ 40 ^^^ spBeWord j := by
  rw [spNodeAddr, spBeWord_eq, Nat.xor_comm, two_pow_mul_xor (by omega)]
  omega

theorem spBeWord_lt (v : ℕ) : spBeWord v < 2 ^ 80 := by
  unfold spBeWord
  omega

theorem spp_xor_mul_two_pow (a b s : ℕ) : (a ^^^ b) * 2 ^ s = a * 2 ^ s ^^^ b * 2 ^ s := by
  simp only [← Nat.shiftLeft_eq, Nat.shiftLeft_xor_distrib]

/-- Four bytes at their places. -/
theorem pack4_xor {x3 x2 x1 x0 y3 y2 y1 y0 : ℕ} (hx3 : x3 < 256) (hx2 : x2 < 256) (hx1 : x1 < 256)
    (hy3 : y3 < 256) (hy2 : y2 < 256) (hy1 : y1 < 256) :
    (x3 ^^^ y3) + (x2 ^^^ y2) * 2 ^ 8 + (x1 ^^^ y1) * 2 ^ 16 + (x0 ^^^ y0) * 2 ^ 24 =
      (x3 + x2 * 2 ^ 8 + x1 * 2 ^ 16 + x0 * 2 ^ 24) ^^^ (y3 + y2 * 2 ^ 8 + y1 * 2 ^ 16 + y0 * 2 ^ 24) := by
  have pk : ∀ a3 a2 a1 a0 : ℕ, a3 < 256 → a2 < 256 → a1 < 256 →
      a3 + a2 * 2 ^ 8 + a1 * 2 ^ 16 + a0 * 2 ^ 24 = a0 * 2 ^ 24 ^^^ (a1 * 2 ^ 16 ^^^ (a2 * 2 ^ 8 ^^^ a3)) := by
    intro a3 a2 a1 a0 h3 h2 h1
    have s1 : 2 ^ 8 * a2 ^^^ a3 = 2 ^ 8 * a2 + a3 := two_pow_mul_xor (by omega)
    have s2 : 2 ^ 16 * a1 ^^^ (2 ^ 8 * a2 + a3) = 2 ^ 16 * a1 + (2 ^ 8 * a2 + a3) := two_pow_mul_xor (by omega)
    have s3 : 2 ^ 24 * a0 ^^^ (2 ^ 16 * a1 + (2 ^ 8 * a2 + a3)) = 2 ^ 24 * a0 + (2 ^ 16 * a1 + (2 ^ 8 * a2 + a3)) :=
      two_pow_mul_xor (by omega)
    rw [mul_comm a2, mul_comm a1, mul_comm a0, s1, s2, s3]
    omega
  have hs := spp_xor_mul_two_pow
  rw [pk _ _ _ _ hx3 hx2 hx1, pk _ _ _ _ hy3 hy2 hy1, pk _ _ _ _ (Nat.xor_lt_two_pow (n := 8) hx3 hy3)
    (Nat.xor_lt_two_pow (n := 8) hx2 hy2) (Nat.xor_lt_two_pow (n := 8) hx1 hy1), hs, hs, hs]
  ac_rfl

/-- **`BE32` distributes over `XOR`.** -/
theorem spBeWord_xor (a b : ℕ) : spBeWord (a ^^^ b) = spBeWord a ^^^ spBeWord b := by
  have h : ∀ k : ℕ, (a ^^^ b) / 2 ^ k % 256 = a / 2 ^ k % 256 ^^^ b / 2 ^ k % 256 := fun k => by
    rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftRight_eq_div_pow,
      ← Nat.shiftRight_eq_div_pow, Nat.shiftRight_xor_distrib, Nat.xor_mod_two_pow]
  have h0 := h 0
  simp only [pow_zero, Nat.div_one] at h0
  rw [spBeWord_eq, spBeWord_eq, spBeWord_eq, h 24, h 16, h 8, h0, pack4_xor (Nat.mod_lt _ (by omega))
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    (Nat.mod_lt _ (by omega))]
  rw [mul_comm (2 ^ 48), mul_comm (2 ^ 48), mul_comm (2 ^ 48), spp_xor_mul_two_pow]

end
end LeanVM.Guest.B1.Sig
