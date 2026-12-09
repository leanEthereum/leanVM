/-
  LeanVM.Guest.B1.Sig.SpWotsBridge

  `sp_wots`'s chains against the statement's: a step is `F` at the chain's address, a chain walk
  is `chainWalk`.
-/

module

public import LeanVM.Guest.B1.Sig.SpWotsSound
public import LeanVM.Guest.B1.Sig.SpBytes

/-!
# `sp_wots`'s chains, against the statement

With `PK.seed`'s cells `spSeedLo seed`, `spC1 seed layer tree` and the key's cell
`spC2 tree 0 leaf 0` (type `WOTS_HASH`, the key pair `leaf`, chain `0`), as `sp_layer` passes
them:

* `spStep_eq`: chain `i`'s step leaving position `s` is the statement's `F` at
  `.chain layer tree leaf i s` (`tweakableHash`);
* `spChainN_eq`: `n` steps from position `d`, `d + n ≤ 3`, are `chainWalk`'s.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Value

@[expose] public section

theorem lit_eq_eOfNat128 (c : ℕ) : lit c = eOfNat128 c := by
  simp only [lit, word, eOfNat128, K.ofBits_mod]

theorem eOfNat128_mod (n : ℕ) : eOfNat128 (n % 2 ^ 128) = eOfNat128 n := by
  simp only [eOfNat128]
  rw [← K.ofBits_mod (n % 2 ^ 128), ← K.ofBits_mod n, ← K.ofBits_mod (n % 2 ^ 128 / 2 ^ 64),
    ← K.ofBits_mod (n / 2 ^ 64)]
  congr 2
  · rw [Nat.mod_mod_of_dvd _ (by norm_num)]
  · rw [show (2 : ℕ) ^ 128 = 2 ^ 64 * 2 ^ 64 by norm_num, Nat.mod_mul_right_div_self,
      Nat.mod_mod]

/-- The chain cell with chain index `i`: `c2 + const(i SP_WORD2_MUL)`. -/
theorem spC2_chain (tree leaf i : ℕ) :
    spC2 tree 0 leaf 0 + lit (i * spWord2) = spC2 tree 0 leaf i := by
  have hb : ofLE (spAdrsMidBytes tree 0 leaf 0) < 2 ^ 104 := by
    rw [ofLE_spAdrsMidBytes]; omega
  rw [spC2, spC2, lit_eq_eOfNat128, show i * spWord2 = 2 ^ 104 * i by simp [spWord2]; ring,
    eOfNat128_add_shift hb, ofLE_spAdrsMidBytes, ofLE_spAdrsMidBytes]
  ring_nf

/-- **Chain `i`'s step leaving position `s` is `F` at its address.** -/
theorem spStep_eq (seed : BitVec 144) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex)
    (leaf : Sphincs.TreeLeafIndex) (i : Sphincs.ChainIndex) (s : HashSig.ChainStep) {v : ℕ}
    (ht : tree.val < 2 ^ 24) (hv : v < 2 ^ 144) :
    spStep (spSeedLo seed) (spC1 seed layer.val tree.val) (spC2 tree.val 0 leaf.val 0) i.val s.val v =
      (Sphincs.Verification.tweakableHash (m := Id) keccakF1600 seed
        (.chain layer tree leaf i s) (HashSig.littleEndianBytes 18 (BitVec.ofNat 144 v))).toNat := by
  have hl := layer.isLt
  have he : leaf.val < 2 ^ 16 := lt_of_lt_of_le leaf.isLt (by decide)
  have hi := i.isLt
  have hs := s.isLt
  simp only [Sphincs.layerCount, Sphincs.chainCount, HashSig.chainLength, HashSig.winternitzBits]
    at hl hi hs
  have h3 : wcell 1 v 0 + lit (256 * s.val) =
      eOfNat128 (ofLE (spAdrsHiBytes s.val) + 2 ^ 16 * (v % 2 ^ 112)) := by
    have hh : ofLE (spAdrsHiBytes s.val) = 256 * s.val := by
      rw [ofLE_spAdrsHiBytes]; omega
    have e : v * 2 ^ (16 * 1) / 2 ^ (128 * 0) % 2 ^ 128 = 2 ^ 16 * (v % 2 ^ 112) := by
      rw [show 128 * 0 = 0 from rfl, pow_zero, Nat.div_one, show 16 * 1 = 16 from rfl, Nat.mul_comm,
        show (2 : ℕ) ^ 128 = 2 ^ 16 * 2 ^ 112 by norm_num, Nat.mul_mod_mul_left]
    rw [wcell, lit_eq_eOfNat128, hh, ← eOfNat128_mod (v * 2 ^ (16 * 1) / 2 ^ (128 * 0)), e,
      add_comm, eOfNat128_add_shift (by omega)]
  have h4 : wcell 1 v 1 = eOfNat128 (v / 2 ^ 112) := by
    rw [wcell, show (2 : ℕ) ^ (128 * 1) = 2 ^ 16 * 2 ^ 112 by norm_num, ← Nat.div_div_eq_div_mul,
      show (2 : ℕ) ^ (16 * 1) = 2 ^ 16 by norm_num, Nat.mul_div_cancel _ (by positivity)]
  rw [spStep, spStepCells, spC2_chain, h3, h4]
  exact hashV_f seed .wotsHash (by omega) ht (by omega) (by omega) (by omega) hv

theorem spChainWalk_succ (seed : BitVec 144) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex)
    (leaf : Sphincs.TreeLeafIndex) (i : Sphincs.ChainIndex) (d n : ℕ) (v : HashSig.Digest) :
    Sphincs.Verification.chainWalk (m := Id) keccakF1600 seed layer tree leaf i d (n + 1) v =
      if h : d + n < 3 then Sphincs.Verification.tweakableHash (m := Id) keccakF1600 seed
          (.chain layer tree leaf i ⟨d + n, h⟩) (HashSig.littleEndianBytes 18
            (Sphincs.Verification.chainWalk (m := Id) keccakF1600 seed layer tree leaf i d n v))
      else 0 := by
  rfl

/-- **`n` steps of chain `i` from position `d` are the statement's chain walk.** -/
theorem spChainN_eq (seed : BitVec 144) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex)
    (leaf : Sphincs.TreeLeafIndex) (i : Sphincs.ChainIndex) (ht : tree.val < 2 ^ 24) (d : ℕ) :
    ∀ (n v : ℕ), d + n ≤ 3 → v < 2 ^ 144 →
      spChainN (spSeedLo seed) (spC1 seed layer.val tree.val) (spC2 tree.val 0 leaf.val 0) i.val n d v =
        (Sphincs.Verification.chainWalk (m := Id) keccakF1600 seed layer tree leaf i d n
          (BitVec.ofNat 144 v)).toNat
  | 0, v, _, hv => by
    show v = (BitVec.ofNat 144 v).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  | n + 1, v, hn, hv => by
    have hw := spChainWalk_succ seed layer tree leaf i d n (BitVec.ofNat 144 v)
    rw [dite_eq_left (by omega)] at hw
    rw [spChainN_succ, show Sphincs.Verification.chainWalk (m := Id) keccakF1600 seed layer tree leaf i d
      (n + 1) (BitVec.ofNat 144 v) = _ from hw, spChainN_eq seed layer tree leaf i ht d n v
      (by omega) hv]
    have hlt := (Sphincs.Verification.chainWalk (m := Id) keccakF1600 seed layer tree leaf i d n
      (BitVec.ofNat 144 v)).isLt
    have hdn : d + n < HashSig.chainLength - 1 := by
      simp only [HashSig.chainLength, HashSig.winternitzBits]; omega
    have e := spStep_eq seed layer tree leaf i ⟨d + n, hdn⟩ ht hlt
    rw [BitVec.ofNat_toNat] at e
    exact e.trans (congrArg BitVec.toNat (congrArg (Sphincs.Verification.tweakableHash (m := Id)
      keccakF1600 seed _) (congrArg _ (BitVec.setWidth_eq _))))

end
end LeanVM.Guest.B1.Sig
