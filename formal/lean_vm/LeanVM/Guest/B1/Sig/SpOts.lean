/-
  LeanVM.Guest.B1.Sig.SpOts

  What `sp_wots` checks is the statement's one-time leaf.
-/

module

public import LeanVM.Guest.B1.Sig.SpEncDigits
public import LeanVM.Guest.B1.Sig.SpLeafBridge

/-!
# `sp_wots`, the statement's one-time leaf

A call of `sp_wots` at the one-time key `(layer, tree, leaf)`'s address cells (`spSeedLo`,
`spC1`, `spC2`), its encoding cells the window at byte `4` of the encoding hash `D` of the
message and the counter, checks the leaf the statement's `otsLeaf` recovers from the chain starts:
**`otsLeaf_of_ok`**. The digits are `base_2b` of `D` (`base2bDigits_eq`), their sum the target
(`SpWotsOk`), so the encoding decodes; each chain is walked from its digit to the end
(`spChainN_eq`); the leaf is `T_v` of the tips (`spLeafV_eq`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Value

@[expose] public section

/-- In `Id`, `sequenceFin` is the computations' results. -/
theorem sequenceFin_id' {α : Type} :
    ∀ {n : ℕ} (f : Fin n → Id α), HashSig.OverPermutation.sequenceFin f = f
  | 0, f => funext fun i => i.elim0
  | n + 1, f => by
    have ih := sequenceFin_id' fun i : Fin n => f i.succ
    funext i
    show (if h : i.val = 0 then f 0
      else (HashSig.OverPermutation.sequenceFin fun i : Fin n => f i.succ) ⟨i.val - 1, by omega⟩) = f i
    rw [ih]
    split
    · exact congrArg f (Fin.ext (by simp_all))
    · exact congrArg f (Fin.ext (by simp only [Fin.val_succ]; omega))

/-- A digest is the digest of its number. -/
theorem ofNat_toNat_digest (x : Sphincs.Digest) : (BitVec.ofNat 144 x.toNat : Sphincs.Digest) = x :=
  BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt x.isLt)

/-- The leaf `sp_wots` returns at the key's address cells, the arms `a` and the starts. -/
def spOtsLeafV (seed : BitVec 144) (layer tree leaf : ℕ) (a starts : ℕ → ℕ) : ℕ :=
  spLeafV (spSeedLo seed) (spC1 seed layer tree) (spC2 tree 0 leaf 0)
    (spTipsOf (spSeedLo seed) (spC1 seed layer tree) (spC2 tree 0 leaf 0) a starts)

/-- **`sp_wots` checks the statement's one-time leaf**: at the one-time key's address cells and the
encoding hash's window, the leaf it returns (at the window `1 + b` of its side's bit `b`) is the
one `otsLeaf` recovers from the chain starts. -/
theorem otsLeaf_of_ok (seed : BitVec 144) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex)
    (leaf : Sphincs.TreeLeafIndex) (ht : tree.val < 2 ^ 24) (msg : Sphincs.Digest)
    (counter : Sphincs.EncodingCounter) {rd : Reader} {a starts : ℕ → ℕ} {side : E}
    {rets : List E} (hs : ∀ i, starts i < 2 ^ 144)
    (hok : SpWotsOk rd a starts [spSeedLo seed, spC1 seed layer.val tree.val,
      spC2 tree.val 0 leaf.val 0,
      wcell 2 (Sphincs.Verification.tweakableHash (m := Id) keccakF1600 seed
        (.encoding layer tree leaf) (HashSig.littleEndianBytes 18 msg ++
          Sphincs.bigEndianBytes 4 counter)).toNat 0,
      wcell 2 (Sphincs.Verification.tweakableHash (m := Id) keccakF1600 seed
        (.encoding layer tree leaf) (HashSig.littleEndianBytes 18 msg ++
          Sphincs.bigEndianBytes 4 counter)).toNat 1, side] rets) :
    ∃ b < 2, side = ofK (addressOfIndex b) ∧
      rets = [wcell (1 + b) (spOtsLeafV seed layer.val tree.val leaf.val a starts) 0,
        wcell (1 + b) (spOtsLeafV seed layer.val tree.val leaf.val a starts) 1, lit b] ∧
      Sphincs.Verification.otsLeaf (m := Id) keccakF1600 seed layer tree leaf msg counter
          (fun i => BitVec.ofNat 144 (starts i.val)) =
        some (BitVec.ofNat 144 (spOtsLeafV seed layer.val tree.val leaf.val a starts)) := by
  obtain ⟨seedLo, c1, c2, b, hb, hargs, hrets, hg, hsum, -⟩ := hok
  simp only [List.cons.injEq, and_true] at hargs
  obtain ⟨e0, e1, e2, h0, h1, e5⟩ := hargs
  subst e0 e1 e2
  generalize hDdef : (Sphincs.Verification.tweakableHash (m := Id) keccakF1600 seed
    (.encoding layer tree leaf) (HashSig.littleEndianBytes 18 msg ++ Sphincs.bigEndianBytes 4 counter))
    = D at h0 h1
  have ha : ∀ p < 24, a p < 64 := fun p hp => (hg p hp).1
  have hdig := base2bDigits_eq ha h0 h1
  have hval : Sphincs.TargetSum.Valid (Sphincs.TargetSum.base2bDigits D) := by
    show ∑ i, (Sphincs.TargetSum.base2bDigits D i).val = Sphincs.targetSum
    simp only [hdig]
    exact (Fin.sum_univ_eq_sum_range (fun i => spDigitOf a i) 72).trans hsum
  refine ⟨b, hb, e5, ?_, ?_⟩
  · rw [hrets]
    rfl
  · have hdec : Sphincs.TargetSum.decodeDigest D =
        some (Sphincs.TargetSum.base2bDigits D) := by
      unfold Sphincs.TargetSum.decodeDigest
      split
      · rfl
      · exact absurd hval ‹_›
    have henc : Sphincs.Verification.encode (m := Id) keccakF1600 seed layer tree leaf msg counter =
        some (Sphincs.TargetSum.base2bDigits D) := by
      show Sphincs.TargetSum.decodeDigest (Sphincs.Verification.tweakableHash (m := Id) keccakF1600
        seed (.encoding layer tree leaf) (HashSig.littleEndianBytes 18 msg ++
          Sphincs.bigEndianBytes 4 counter)) = _
      rw [hDdef, hdec]
    obtain ⟨w, hw⟩ : ∃ w, w = spTipsOf (spSeedLo seed) (spC1 seed layer.val tree.val)
        (spC2 tree.val 0 leaf.val 0) a starts := ⟨_, rfl⟩
    have hwlt : ∀ i, w i < 2 ^ 144 := fun i => hw ▸ spChainN_lt _ _ _ _ _ _ _ (hs i)
    have htip : ∀ i : Sphincs.ChainIndex,
        Sphincs.Verification.recoverChain (m := Id) keccakF1600 seed layer tree leaf i
          (Sphincs.TargetSum.base2bDigits D i) (BitVec.ofNat 144 (starts i.val)) =
            BitVec.ofNat 144 (w i.val) := by
      intro i
      have hd : spDigitOf a i.val < 4 := Nat.mod_lt _ (by norm_num)
      rw [hw, spTipsOf, spChainN_eq seed layer tree leaf i ht _ _ _ (by omega) (hs _),
        ofNat_toNat_digest, ← hdig i]
      rfl
    have hleaf := spLeafV_eq seed layer tree leaf ht w hwlt
    unfold Sphincs.Verification.otsLeaf
    rw [henc]
    show some (Sphincs.Verification.leafHash (m := Id) keccakF1600 seed layer tree leaf
      (HashSig.OverPermutation.sequenceFin fun i => Sphincs.Verification.recoverChain (m := Id)
        keccakF1600 seed layer tree leaf i
        (Sphincs.TargetSum.base2bDigits D i) (BitVec.ofNat 144 (starts i.val)))) = _
    rw [sequenceFin_id', funext htip, spOtsLeafV, ← hw, hleaf, ofNat_toNat_digest]
    rfl

end
end LeanVM.Guest.B1.Sig
