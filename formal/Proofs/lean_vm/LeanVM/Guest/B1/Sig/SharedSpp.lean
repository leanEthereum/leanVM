/-
  LeanVM.Guest.B1.Sig.SharedSpp

  The words of `P ‖ ADRS` that every addressed hash of leanSPHINCS reads.
-/

module

public import LeanVM.Guest.B1.Sig.Addr
public import Common.LeanSphincs.OverPermutation
import LeanVM.Core.Value.Tower
import Mathlib.Tactic.NormNum

/-!
# A hash's prefix

Every addressed hash reads `P ‖ ADRS` in its row's first three words (`thPre`). Word `0` is the number of
`P`'s first sixteen bytes; word `1` is `addrWord1`, `P`'s last four bytes, the layer, the tree, the type
and the key pair, the type added to a word whose type byte is zero (`SpCells`); word `2` is the address
words, the number `adrsW z v`. So the prefix is `P ‖ ADRS` and the three words hold their bytes
(`SpCells.row`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest
open LeanVM.Core.Value LeanVM.Core.Value.Keccak

@[expose] public section

/-- **Words `0` and `1` of a hash's prefix**, the type byte zero: `c0` is `P`'s first sixteen bytes, `t`
`P`'s last four, the layer, the tree, a zero byte and the key pair. -/
structure SpCells (c0 t : E) (P : List UInt8) (layer tree keyPair : ℕ) : Prop where
  len : P.length = 20
  layer_lt : layer < 256
  tree_lt : tree < 2 ^ 32
  c0 : c0 = eOfNat192 (leNat P % 2 ^ 128)
  t : t = eOfNat192 (addrWord1 (leNat P / 2 ^ 128) layer tree 0 keyPair)

section Cells

variable {c0 t : E} {P : List UInt8} {layer tree keyPair : ℕ}

/-- **A row's first three words**, of type `ty` and address words `z` and `v`, hold their bytes and spell
`P ‖ ADRS`. -/
theorem SpCells.row (h : SpCells c0 t P layer tree keyPair) {ty z : ℕ} (hty : ty < 256) (hz : z < 256) (v : ℕ) :
    ThHolds c0 (t + wordN (ty * 2 ^ 104)) (wordN (adrsW z v)) ∧
      thPre c0 (t + wordN (ty * 2 ^ 104)) (wordN (adrsW z v)) = P ++ HashSig.address layer tree ty keyPair z v :=
  thPre_adr h.len h.layer_lt h.tree_lt hty hz h.c0
    (by rw [h.t, addType (leNat_high_lt h.len) h.layer_lt hty]) rfl

/-- **A row's prefix is `P ‖ ADRS`**, of type `ty` and address words `z` and `v`. -/
theorem SpCells.pre (h : SpCells c0 t P layer tree keyPair) {ty z : ℕ} (hty : ty < 256) (hz : z < 256) (v : ℕ) :
    thPre c0 (t + wordN (ty * 2 ^ 104)) (wordN (adrsW z v)) = P ++ HashSig.address layer tree ty keyPair z v :=
  (h.row hty hz v).2

/-- A type-`0` row's words, a chain's: word `1` alone. -/
theorem SpCells.row_chain (h : SpCells c0 t P layer tree keyPair) {z : ℕ} (hz : z < 256) (v : ℕ) :
    ThHolds c0 t (wordN (adrsW z v)) ∧
      thPre c0 t (wordN (adrsW z v)) = P ++ HashSig.address layer tree 0 keyPair z v :=
  thPre_adr h.len h.layer_lt h.tree_lt (by norm_num) hz h.c0 h.t rfl

/-- **The prefix of a hash whose address words are zero**: the encoding's, a key's. -/
theorem SpCells.pre_zero (h : SpCells c0 t P layer tree keyPair) {ty : ℕ} (hty : ty < 256) :
    thPre c0 (t + wordN (ty * 2 ^ 104)) 0 = P ++ HashSig.address layer tree ty keyPair :=
  h.pre hty (z := 0) (by norm_num) 0

end Cells

end
end LeanVM.Guest.B1.Sig
