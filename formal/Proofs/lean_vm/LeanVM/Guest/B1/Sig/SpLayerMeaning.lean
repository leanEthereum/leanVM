/-
  LeanVM.Guest.B1.Sig.SpLayerMeaning

  `sp_layer`'s meaning: when its commands hold, the leaf slot it returns is the leaf the layer's
  WOTS+C signature reaches.
-/

module

public import LeanVM.Guest.B1.Sig.SpLayerDigits
public import LeanVM.Guest.B1.Sig.SpLayerChain
public import LeanVM.Guest.B1.Sig.SpLayerKey

/-!
# `sp_layer`, its meaning

Whenever `sp_layer`'s commands hold (`Cmd.SatList rd ρ spLayerRef.body`) and the call's cells `c0`,
`t` and `kp` spell `P ‖ ADRS` of layer `l`, tree `tree` and key pair `leaf` (`SpLayerCells`), with
the counter's bytes read through the window table (`SlBytes`) and the stream's last cell `last_lo +
y (last_w + x^16)` built of words of `K` the second of which is below `2^16`, the leaf slot's value
is `wotsPublicKeyFromSignature` of the signed slot's value and the signature the call carries: its
counter, then each chain's value (`spCounterBytes`, `spChainBytes`, a chain's value its hinted start
or, at its top digit, the end the key reads).

* `sl_digits_sound` (`B1/Sig/SpLayerDigits`): the dispatches' arms are the digits the encoding row's
  output spells, they sum to the target;
* `sl_chain_end` (`B1/Sig/SpLayerChain`): each chain walked from its digit reaches its end;
* `sl_key` (`B1/Sig/SpLayerKey`): the leaf slot is the truncated hash of the prefix and the ends.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash

@[expose] public section

variable {rd : Reader} {ρ : LName → E}

/-- `n` pieces of `k` bytes, cut in chunks of `k`, are the pieces. -/
theorem spl_take_drop_flatMap {f : ℕ → HashSig.HashInput} {k : ℕ} (hf : ∀ i, (f i).length = k) :
    ∀ n i, i < n → (((List.range n).flatMap f).drop (k * i)).take k = f i
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    have hA : ((List.range n).flatMap f).length = k * n := by
      simp [List.length_flatMap, hf, Nat.mul_comm]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    by_cases hi : i < n
    · have h1 : k * (i + 1) ≤ k * n := Nat.mul_le_mul_left k hi
      rw [Nat.mul_succ] at h1
      rw [List.drop_append_of_le_length (by rw [hA]; omega),
        List.take_append_of_le_length (by rw [List.length_drop, hA]; omega)]
      exact spl_take_drop_flatMap hf n i hi
    · have : i = n := by omega
      subst this
      rw [List.drop_left' (by rw [hA]), List.take_of_length_le (by rw [hf])]

theorem spl_chunks_flatMap {f : ℕ → HashSig.HashInput} {k : ℕ} (hk : 0 < k)
    (hf : ∀ i, (f i).length = k) (n : ℕ) :
    Sphincs.OverPermutation.chunks ((List.range n).flatMap f) k = (List.range n).map f := by
  unfold Sphincs.OverPermutation.chunks
  have hl : ((List.range n).flatMap f).length = k * n := by
    simp [List.length_flatMap, hf, Nat.mul_comm]
  rw [hl, show (k * n + k - 1) / k = n by
    rw [show k * n + k - 1 = (k - 1) + k * n by omega, Nat.add_mul_div_left _ _ hk,
      Nat.div_eq_of_lt (by omega), Nat.zero_add]]
  exact List.map_congr_left fun i hi => spl_take_drop_flatMap hf n i (List.mem_range.mp hi)

/-- **The layer's WOTS+C signature reaches the hash of the chain ends**: with the encoding's and the
chains' prefixes, the counter encodes the signed value and each chain reaches its end. -/
theorem sl_wots_ends (hB : SlBytes ρ) (hs : Cmd.SatList rd ρ spLayerRef.body) {P : HashSig.HashInput}
    {l tree leaf : ℕ} (hc : SpLayerCells ρ P l tree leaf) :
    Id.run (Sphincs.OverPermutation.wotsPublicKeyFromSignature (m := Id) keccakF1600 P l tree leaf
        (slotValue (ρ (.m 0)) (ρ (.m 1))) (spCounterBytes ρ ++ spChainBytes ρ)) =
      some (Id.run (Sphincs.OverPermutation.tweakableHash (m := Id) keccakF1600 P
        (HashSig.address l tree Sphincs.OverPermutation.AddressType.wotsPublicKey leaf)
        ((List.range spV).flatMap (slEnd ρ)))) := by
  obtain ⟨hdig, hsum, harm⟩ := sl_digits_sound hB hs hc.len (sl_preE hc)
  have hlen : (spCounterBytes ρ).length = 4 := by simp [spCounterBytes]
  have hchunks : Sphincs.OverPermutation.chunks (spChainBytes ρ) HashSig.valueBytes = (List.range spV).map (spChainValue ρ) :=
    spl_chunks_flatMap (by native_decide) (length_spChainValue ρ) _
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
    exact sl_chain_end hc.len (fun j hj => sl_preC hc (by simp only [spV] at hi; omega)
      (by simp only [spSteps] at hj; omega)) (harm i hi).1 (harm i hi).2
  have hflat : ((List.range spV).map (slEnd ρ)).flatten = (List.range spV).flatMap (slEnd ρ) := by
    rw [List.flatMap_def]
  rw [← hflat, ← hends, ← zipIdx_map_range, ← hchunks]
  unfold Sphincs.OverPermutation.wotsPublicKeyFromSignature
  rw [List.take_left' hlen, List.drop_left' hlen]
  simp only [Id.run_bind, Id.run_map, hdig, hsum, ne_eq, not_true_eq_false, ↓reduceIte]

/-- **`sp_layer` is sound**: when the call's cells are layer `l`'s at `(tree, leaf)` under `P`, the
layer's WOTS+C signature (the counter and the chains' values the call reads) on the signed slot
reaches the leaf slot the call returns. -/
theorem sl_sound (hB : SlBytes ρ) (hs : Cmd.SatList rd ρ spLayerRef.body) {P : HashSig.HashInput}
    {l tree leaf : ℕ} (hc : SpLayerCells ρ P l tree leaf) (hlo : IsInK (ρ .lo)) (hlw : IsInK (ρ .lw))
    (hlw16 : ((ρ .lw).limb 0).lane >>> 16 = 0) :
    Id.run (Sphincs.OverPermutation.wotsPublicKeyFromSignature (m := Id) keccakF1600 P l tree leaf
        (slotValue (ρ (.m 0)) (ρ (.m 1))) (spCounterBytes ρ ++ spChainBytes ρ)) =
      some (slotValue (ρ (.leaf 0)) (ρ (.leaf 1))) := by
  rw [sl_wots_ends hB hs hc]
  simp only [spLayerRef, Cmd.satList_append, Cmd.satList_cons, Cmd.satList_nil, and_true] at hs
  obtain ⟨-, hkey⟩ := hs
  rw [sl_key hkey (sl_lastCell hlo hlw hlw16)]
  have hpk := sl_prePk hc
  simp only [Tm.eval] at hpk
  rw [hpk]
  rfl

end
end LeanVM.Guest.B1.Sig
