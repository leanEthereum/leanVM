/-
  LeanVM.Guest.B1.Sig.SharedSpp

  The words of `P ‖ ADRS` that every addressed hash of leanSPHINCS reads.
-/

module

public import LeanVM.Guest.B1.Sig.Addr
public import Common.LeanSphincs.OverPermutation
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# A hash's prefix

Every addressed hash reads `P ‖ ADRS` in its row's first three words (`thPre`). Word `0` is `P`'s
first sixteen bytes; word `1` is `P`'s last four, the layer, the tree, the type and the key pair, the
type added to a word whose type byte is zero (`SpCells`); word `2` is the address words, the number
`adrsW z v`. So the prefix is `P ‖ ADRS` (`SpCells.pre`), and the three words hold their bytes
(`SpCells.holds`).

The address words of a node whose place several windows spell are a sum: `adrs_words` is linear over
`XOR` in its second word (`wordN_adrsW_add`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest
open LeanVM.Core.Value.Keccak

@[expose] public section

/-- **Words `0` and `1` of a hash's prefix**, the type byte zero: `c0` is `P`'s first sixteen bytes, `t`
`P`'s last four, the layer, the tree, a zero byte and the key pair, and both hold no other byte. -/
structure SpCells (c0 t : E) (P : List UInt8) (layer tree keyPair : ℕ) : Prop where
  len : P.length = 20
  c0_holds : WordHolds 16 c0
  c0 : firstBytes 16 c0 = P.take 16
  t_holds : WordHolds 18 t
  t : firstBytes 18 t = P.drop 16 ++ HashSig.bigEndian 1 layer ++ HashSig.bigEndian 8 tree ++
    0 :: HashSig.bigEndian 4 keyPair

theorem zipWith_xor_zero : ∀ {A : List UInt8} {n : ℕ}, A.length = n → List.zipWith (· ^^^ ·) A (List.replicate n 0) = A
  | [], _, h => by subst h; rfl
  | a :: A, _, h => by subst h; simp [List.replicate_succ, zipWith_xor_zero (A := A) rfl]

/-- The word of a type `ty`, byte `13` of word `1`. -/
theorem firstBytes_type {ty : ℕ} (h : ty < 256) :
    firstBytes 18 (wordN (ty * 2 ^ 104)) = List.replicate 13 0 ++ UInt8.ofNat ty :: List.replicate 4 0 := by
  rw [firstBytes_wordN _ (by norm_num)]
  apply List.ext_getElem (by simp)
  intro k hk _
  rw [getElem_leBytes]
  simp only [length_leBytes] at hk
  apply UInt8.toNat_inj.mp
  interval_cases k <;> simp <;> omega

section Cells

variable {c0 t : E} {P : List UInt8} {layer tree keyPair : ℕ}

/-- **Word `1` with its type**. -/
theorem SpCells.t_type (h : SpCells c0 t P layer tree keyPair) {ty : ℕ} (hty : ty < 256) :
    firstBytes 18 (t + wordN (ty * 2 ^ 104)) = P.drop 16 ++ HashSig.bigEndian 1 layer ++
      HashSig.bigEndian 8 tree ++ HashSig.bigEndian 1 ty ++ HashSig.bigEndian 4 keyPair := by
  have hA : (P.drop 16 ++ HashSig.bigEndian 1 layer ++ HashSig.bigEndian 8 tree).length = 13 := by
    simp [h.len, HashSig.bigEndian]
  have hX : (HashSig.bigEndian 4 keyPair).length = 4 := by simp [HashSig.bigEndian]
  rw [firstBytes_add, h.t, firstBytes_type hty, List.zipWith_append (by rw [hA, List.length_replicate]),
    List.zipWith_cons_cons, zipWith_xor_zero hA, zipWith_xor_zero hX, UInt8.zero_xor]
  simp [HashSig.bigEndian, Nat.toUInt8]

/-- **A row's first three words hold their bytes.** -/
theorem SpCells.holds (h : SpCells c0 t P layer tree keyPair) {ty z : ℕ} (hty : ty < 256) (hz : z < 256) (v : ℕ) :
    ThHolds c0 (t + wordN (ty * 2 ^ 104)) (wordN (adrsW z v)) :=
  ⟨h.c0_holds, h.t_holds.add (wordHolds_wordN (by norm_num) (by norm_num; omega)), adrsW_holds hz v⟩

/-- **A row's prefix is `P ‖ ADRS`**, of type `ty` and address words `z` and `v`. -/
theorem SpCells.pre (h : SpCells c0 t P layer tree keyPair) {ty z : ℕ} (hty : ty < 256) (hz : z < 256) (v : ℕ) :
    thPre c0 (t + wordN (ty * 2 ^ 104)) (wordN (adrsW z v)) = P ++ HashSig.address layer tree ty keyPair z v :=
  thPre_address h.c0 (h.t_type hty) (adrsW_bytes hz v)

/-- A type-`0` row's words, a chain's: word `1` alone. -/
theorem SpCells.holds_chain (h : SpCells c0 t P layer tree keyPair) {z : ℕ} (hz : z < 256) (v : ℕ) :
    ThHolds c0 t (wordN (adrsW z v)) := ⟨h.c0_holds, h.t_holds, adrsW_holds hz v⟩

theorem SpCells.pre_chain (h : SpCells c0 t P layer tree keyPair) {z : ℕ} (hz : z < 256) (v : ℕ) :
    thPre c0 t (wordN (adrsW z v)) = P ++ HashSig.address layer tree 0 keyPair z v := by
  have e := h.pre (ty := 0) (by norm_num) hz v
  rwa [Nat.zero_mul, show wordN 0 = 0 from rfl, add_zero] at e

/-- **The prefix of a hash whose address words are zero**: the encoding's, a key's. -/
theorem SpCells.pre_zero (h : SpCells c0 t P layer tree keyPair) {ty : ℕ} (hty : ty < 256) :
    thPre c0 (t + wordN (ty * 2 ^ 104)) 0 = P ++ HashSig.address layer tree ty keyPair :=
  h.pre hty (z := 0) (by norm_num) 0

theorem SpCells.holds_zero (h : SpCells c0 t P layer tree keyPair) {ty : ℕ} (hty : ty < 256) :
    ThHolds c0 (t + wordN (ty * 2 ^ 104)) 0 := h.holds hty (z := 0) (by norm_num) 0

end Cells

/-- **The address words of a node are linear in its second word**: the arms' pieces of a node's place,
an arm's constant and the hinted words the other arms pin, add up to the node's. -/
theorem wordN_adrsW_add {z : ℕ} (hz : z < 256) (a b : ℕ) :
    wordN (adrsW z a) + wordN (adrsW 0 b) = wordN (adrsW z (a ^^^ b)) := by
  rw [wordN_adrsW hz, wordN_adrsW hz, adrsW_zero, beW_xor, ← wordN_add, add_assoc]

end
end LeanVM.Guest.B1.Sig
