/-
  LeanVM.Guest.B1.Sig.SpLayerMeaning

  `sp_layer`'s meaning: when its commands hold, the word it returns is the leaf the layer's
  WOTS+C signature reaches.
-/

module

public import LeanVM.Guest.B1.Sig.SpLayerDigits
public import LeanVM.Guest.B1.Sig.ChainRows
public import LeanVM.Guest.B1.Sig.KeyStream
import LeanVM.Guest.B1.Sig.SpVerifyParts

/-!
# `sp_layer`, its meaning

Whenever `sp_layer`'s commands hold (`Cmd.SatList rd ρ spLayerRef.body`), the call's words `c0` and `t`
spell `P ‖ ADRS` of layer `l`, tree `tree` and key pair `leaf` (`HashWords`) and its counter is below
`2^32`, the leaf's value is `wotsPublicKeyFromSignature` of the signed value and the signature the call
carries: its counter, then each chain's value (`spCounterBytes`, `spChainBytes`, a chain's value its
hinted start or, at its top digit, the end the key reads).

* `sl_digits_sound` (`B1/Sig/SpLayerDigits`): the dispatches' arms are the digits the encoding row's
  output spells, they sum to the target;
* `sl_chain_end`: each chain walked from its digit reaches its end;
* `sl_key`: the leaf is the truncated hash of the prefix and the ends.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref
open LeanVM.Core.Value.Keccak LeanVM.Protocol.KeccakHash

@[expose] public section

variable {rd : Reader} {ρ : LName → E}

/-- **A chain's end** is the walk from its digit, from the value the signature carries. -/
theorem sl_chain_walk {P : HashSig.HashInput} {l tree leaf i : ℕ} (hc : HashWords (ρ .c0) (ρ .t) P l tree leaf)
    (hi : i < 256) (hd : spDigit ρ i ≤ spSteps) (hs : Cmd.SatList rd ρ (slChain i (spDigit ρ i))) :
    slEnd ρ i = kWalk (fun j => P ++ HashSig.address l tree Sphincs.OverPermutation.AddressType.chain leaf i j)
      (spDigit ρ i) (spSteps - spDigit ρ i) (spChainValue ρ i) := by
  rw [spChainValue, slEnd]
  exact wotsChain_sound (c0 := lv .c0) (tc := lv .t) (val := slVal i (spDigit ρ i)) (st := fun k => lv (.st k)) hd
    (fun j => hc.row_chain hi j) hs

/-- **A chain reaches its end**: from the value the signature carries at its digit, leanSPHINCS's
`chain` reaches the end the key reads. -/
theorem sl_chain_end {P : HashSig.HashInput} {l tree leaf i : ℕ} (hc : HashWords (ρ .c0) (ρ .t) P l tree leaf)
    (hi : i < 256) (hk : spDigit ρ i < 16) (hs : Cmd.SatList rd ρ (slChain i (spDigit ρ i))) :
    Id.run (Sphincs.OverPermutation.chain (m := Id) keccakF1600 P l tree leaf i (spChainValue ρ i) (spDigit ρ i) 15) =
      slEnd ρ i := by
  have hd : spDigit ρ i ≤ spSteps := Nat.le_of_lt_succ hk
  have e := sp_chain_kWalk hc.len l tree leaf i (spSteps - spDigit ρ i) (spDigit ρ i) _ (length_spChainValue ρ i)
  rw [Nat.add_sub_cancel' hd] at e
  rw [sl_chain_walk hc hi hd hs]
  exact e

/-- **The key's rows are sound**: the leaf holds the truncated hash of the prefix and the chain ends. -/
theorem sl_key (hs : Cmd.SatList rd ρ slKey) :
    wordValue (ρ .leaf) =
      kHash (thPre (ρ .c0) (ρ .t + wordN spPkType) 0 ++ (List.range spV).flatMap (slEnd ρ)) := by
  have h : ρ .leaf = _ := streamHash_sound streamOk_40 hs
  rw [h, wordValue_valueWord (length_kHash _)]
  rfl

/-- **`sp_layer` is sound**: when the call's words are layer `l`'s at `(tree, leaf)` under `P` and its
counter is below `2^32`, the layer's WOTS+C signature (the counter and the chains' values the call reads)
on the signed value reaches the leaf the call returns. -/
theorem sl_sound (hs : Cmd.SatList rd ρ spLayerRef.body) (hctr : ∃ n < 2 ^ 32, ρ .ctr = word n 0)
    {P : HashSig.HashInput} {l tree leaf : ℕ} (hc : HashWords (ρ .c0) (ρ .t) P l tree leaf) :
    Id.run (Sphincs.OverPermutation.wotsPublicKeyFromSignature (m := Id) keccakF1600 P l tree leaf
        (wordValue (ρ .m)) (spCounterBytes (ρ .ctr) ++ spChainBytes ρ)) = some (wordValue (ρ .leaf)) := by
  obtain ⟨hdig, hsum, harm⟩ := sl_digits_sound hs hctr hc
  have hlen := length_spCounterBytes (ρ .ctr)
  have hchunks : Sphincs.OverPermutation.chunks (spChainBytes ρ) HashSig.valueBytes = (List.range spV).map (spChainValue ρ) :=
    chunks_flatMap (by decide) (length_spChainValue ρ) _
  have hends : Id.run (((List.range spV).map fun i => (spChainValue ρ i, i)).mapM fun (value, i) =>
      Sphincs.OverPermutation.chain (m := Id) keccakF1600 P l tree leaf i value
        (((List.range spV).map (spDigit ρ)).getD i 0) (Sphincs.chainLength - 1)) =
      (List.range spV).map (slEnd ρ) := by
    rw [mapM_id, List.map_map]
    refine List.map_congr_left fun i hi => ?_
    have hi := List.mem_range.mp hi
    have hgd : ((List.range spV).map (spDigit ρ)).getD i 0 = spDigit ρ i := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]; rfl
    show Id.run (Sphincs.OverPermutation.chain (m := Id) keccakF1600 P l tree leaf i (spChainValue ρ i) _ 15) = _
    rw [hgd]
    exact sl_chain_end hc (by simp only [spV] at hi; omega) (harm i hi).1 (harm i hi).2
  have hkey : wordValue (ρ .leaf) = Id.run (Sphincs.OverPermutation.tweakableHash (m := Id) keccakF1600 P
      (HashSig.address l tree Sphincs.OverPermutation.AddressType.wotsPublicKey leaf)
      ((List.range spV).map (slEnd ρ)).flatten) := by
    simp only [spLayerRef, Cmd.satList_append] at hs
    rw [sl_key hs.2, (sl_rowPk hc).2, ← List.flatMap_def]
    rfl
  rw [hkey, ← hends, ← zipIdx_map_range, ← hchunks]
  unfold Sphincs.OverPermutation.wotsPublicKeyFromSignature
  rw [List.take_left' hlen, List.drop_left' hlen]
  simp only [Id.run_bind, Id.run_map, hdig, hsum, ne_eq, not_true_eq_false, ↓reduceIte]

end
end LeanVM.Guest.B1.Sig
