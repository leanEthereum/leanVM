/-
  LeanVM.Guest.B1.Sig.SpLayerValues

  What leanSPHINCS's layer reads off its names, and its hashes' prefixes.
-/

module

public import LeanVM.Guest.B1.Sig.SpLayerRef
public import LeanVM.Guest.B1.Sig.Codeword
public import LeanVM.Guest.B1.Sig.ThRow
public import LeanVM.Guest.B1.Sig.Addr
public import Common.LeanSphincs.OverPermutation
import LeanVM.Core.Value.Tower
import Mathlib.Tactic.NormNum

/-!
# What `sp_layer` reads off its names

In a layer's call (a valuation `ρl` of `LName`): chain `i`'s digit is the arm its dispatch takes
(`spDigit`), and chain `i`'s value is the signature's: its hinted start, or at its top digit, which the
call does not walk, the end the key reads in its stream (`spChainValue`). The counter's four bytes are its word's (`spCounterBytes`).

The call's words `c0` and `t` spell `P ‖ ADRS` (`HashWords`), so the encoding's, the key's and each chain
step's prefixes are the scheme's (`sl_rowE`, `sl_rowPk`, `HashWords.row_chain`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Value.Keccak

@[expose] public section

/-! ## The layer's values -/

/-- In a layer's call, chain `i`'s digit: the arm its dispatch takes. -/
noncomputable def spDigit (ρl : LName → E) (i : ℕ) : ℕ := logG (ρl (.dig i)) 16

/-- Chain `i`'s end, value `i` of the key's stream. -/
def slEnd (ρl : LName → E) (i : ℕ) : List UInt8 := streamValue (fun k => ρl (.st k)) i

/-- In a layer's call, chain `i`'s value in the signature: its hinted start, or at its top digit,
which the call does not walk, its end the key reads. -/
noncomputable def spChainValue (ρl : LName → E) (i : ℕ) : List UInt8 :=
  if spDigit ρl i = 15 then slEnd ρl i else wordValue (ρl (.start i))

/-- The four bytes of a counter's word. -/
def spCounterBytes (ctr : E) : List UInt8 := firstBytes 4 ctr

/-- Layer `l`'s chains' values. -/
noncomputable def spChainBytes (ρl : LName → E) : HashSig.HashInput :=
  (List.range Sphincs.chainCount).flatMap fun i => spChainValue ρl i

theorem length_spChainValue (ρl : LName → E) (i : ℕ) : (spChainValue ρl i).length = 20 := by
  unfold spChainValue slEnd
  split
  · exact length_streamValue _ _
  · exact length_wordValue _

theorem length_spCounterBytes (ctr : E) : (spCounterBytes ctr).length = 4 :=
  length_firstBytes (by norm_num) _

/-- **The counter and the padding** `ctr + 2^32`, a counter below `2^32`: its four bytes, `0x01`, zeros. -/
theorem sl_counter {ctr : E} (h : ∃ n < 2 ^ 32, ctr = word n 0) :
    WordHolds 20 (ctr + word (2 ^ 32) 0) ∧
      wordValue (ctr + word (2 ^ 32) 0) = spCounterBytes ctr ++ 1 :: List.replicate 15 0 := by
  obtain ⟨n, hn, rfl⟩ := h
  have hx : n ^^^ 2 ^ 32 = n + 256 ^ 4 * 1 := xor_pow hn
  rw [spCounterBytes, word_eq_wordN (by omega), word_eq_wordN (by norm_num), wordN_add, hx]
  refine ⟨wordHolds_wordN (by norm_num) (by norm_num; omega), ?_⟩
  rw [wordValue, firstBytes_wordN _ (by norm_num), firstBytes_wordN _ (by norm_num), show 20 = 4 + 16 from rfl,
    leBytes_add_mul _ _ _ _ (by norm_num; omega)]
  exact congrArg _ (by decide)

/-- The bytes of a hinted counter's word. -/
theorem spCounterBytes_low {cb : List UInt8} (h : cb.length = 4) : spCounterBytes (Prover.lowBytesWord cb) = cb := by
  have hlt := leNat_lt cb
  have hb := leBytes_leNat cb
  rw [h] at hlt hb
  norm_num at hlt
  rw [spCounterBytes, lowBytesWord_eq (by omega), word_eq_wordN (by omega), firstBytes_wordN _ (by norm_num), hb]

/-! ## The prefixes -/

theorem spEncType_eq : spEncType = Sphincs.OverPermutation.AddressType.encoding * 2 ^ 104 := by
  simp only [spEncType, Sphincs.OverPermutation.AddressType.encoding]
  decide +kernel

theorem spPkType_eq : spPkType = Sphincs.OverPermutation.AddressType.wotsPublicKey * 2 ^ 104 := by
  simp only [spPkType, Sphincs.OverPermutation.AddressType.wotsPublicKey]
  decide +kernel

/-- **The encoding row's first three words** hold `P ‖ ADRS(encoding)`. -/
theorem sl_rowE {ρ : LName → E} {P : HashSig.HashInput} {l tree leaf : ℕ} (hc : HashWords (ρ .c0) (ρ .t) P l tree leaf) :
    ThHolds (ρ .c0) (ρ .t + wordN spEncType) 0 ∧ thPre (ρ .c0) (ρ .t + wordN spEncType) 0 =
      P ++ HashSig.address l tree Sphincs.OverPermutation.AddressType.encoding leaf := by
  rw [spEncType_eq]
  exact hc.row_zero (by decide)

/-- **The key's first three words** hold `P ‖ ADRS(WOTS_PK)`. -/
theorem sl_rowPk {ρ : LName → E} {P : HashSig.HashInput} {l tree leaf : ℕ} (hc : HashWords (ρ .c0) (ρ .t) P l tree leaf) :
    ThHolds (ρ .c0) (ρ .t + wordN spPkType) 0 ∧ thPre (ρ .c0) (ρ .t + wordN spPkType) 0 =
      P ++ HashSig.address l tree Sphincs.OverPermutation.AddressType.wotsPublicKey leaf := by
  rw [spPkType_eq]
  exact hc.row_zero (by decide)

end
end LeanVM.Guest.B1.Sig
