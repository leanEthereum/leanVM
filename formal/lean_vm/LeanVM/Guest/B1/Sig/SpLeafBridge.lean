/-
  LeanVM.Guest.B1.Sig.SpLeafBridge

  A hash of a payload of 18-byte values (`T_v`, `T_k`) as the guest's cells hold it, against the
  statement's: the one-time key's leaf of `sp_wots` is `leafHash`.
-/

module

public import LeanVM.Guest.B1.Sig.SpPayload
import LeanVM.Guest.B1.Sig.SpWotsBridge

/-!
# Payload hashes, against the statement

* `hashV_payload`: the truncated hash of `PK.seed`'s first cell, `spC1`, `spC2`, then the payload of
  `n` values laid from byte `2` (`valueCellE`), its first `50 + 18 n` bytes, is the statement's
  addressed hash of their `digestsPayload` at the address whose hash address or tree index is `0`;
* `spLeafV_eq`: `sp_wots`'s leaf is the statement's `leafHash` of the tips.
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Value

@[expose] public section

/-- **A hash of a payload of `n` values**, the cells' first `50 + 18 n` bytes being
`PK.seed ‖ ADRS ‖ v_0 ‖ … ‖ v_(n-1)`, is the statement's addressed hash of the values. -/
theorem hashV_payload (seed : BitVec 144) {layer tree keyPair chainOrHeight : ℕ}
    (addressType : Sphincs.AddressType) (hl : layer < 256) (ht : tree < 2 ^ 24)
    (hk : keyPair < 2 ^ 16) (hc : chainOrHeight < 256) {n m : ℕ} (hn : 0 < n) (w : ℕ → ℕ)
    (hw : ∀ i, w i < 2 ^ 144) (hm : 2 + 18 * n ≤ 16 * m) (hm' : 16 * m < 2 + 18 * n + 16) :
    hashV (spSeedLo seed :: spC1 seed layer tree :: spC2 tree addressType.word keyPair chainOrHeight ::
        (List.range m).map (valueCellE (fun i j => wcell ((1 + i) % 8) (w i) j) n)) (50 + 18 * n) =
      (Sphincs.Verification.addressedHash (m := Id) keccakF1600 seed
        (Sphincs.makeAddress layer tree addressType keyPair chainOrHeight 0)
        (Sphincs.digestsPayload fun i : Fin n => (BitVec.ofNat 144 (w i) : Sphincs.Digest))).toNat := by
  have hty : addressType.word < 256 := by cases addressType <;> decide
  set S := ∑ i ∈ Finset.range n, spPart w i
  have hS : S = 2 ^ 16 * ∑ i ∈ Finset.range n, w i * 2 ^ (144 * i) := by
    simp only [S, spPart, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [pow_add]; ring
  have hSlt : S < 2 ^ (128 * m) := by
    have := (sum_spPart_xor w hw n).1
    exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hpay : cellsNat ((List.range m).map (valueCellE (fun i j => wcell ((1 + i) % 8) (w i) j) n)) =
      S := by
    rw [List.map_congr_left fun r hr => valueCellE_eq w hw hn (by
      have := List.mem_range.mp hr; omega)]
    exact cellsNat_shifts S m hSlt
  refine hashV_eq_addressedHash ?_
  rw [addressedPrefix_bytes seed addressType hl ht hk hc (by norm_num),
    take_cellsBytes _ (by simp; omega), digestsPayload_eq w hw]
  have h1 := spC1_lt seed layer tree hl
  have h2 := spC2_lt tree _ keyPair _ hty hc
  simp only [cellsNat, spSeedLo, spC1, spC2, cellNat_eOfNat128 (Nat.mod_lt _ (show 2 ^ 128 > 0 by positivity)),
    cellNat_eOfNat128 h1, cellNat_eOfNat128 h2, hpay]
  have hhi : ofLE (spAdrsHiBytes 0) = 0 := by simp [spAdrsHiBytes, ofLE]
  have last : leBytes (2 ^ 16 * ∑ i ∈ Finset.range n, w i * 2 ^ (144 * i)) (2 + 18 * n) =
      leBytes 0 2 ++ leBytes (∑ i ∈ Finset.range n, w i * 2 ^ (144 * i)) (18 * n) := by
    rw [show (2 : ℕ) ^ 16 * ∑ i ∈ Finset.range n, w i * 2 ^ (144 * i) =
      0 + 256 ^ 2 * ∑ i ∈ Finset.range n, w i * 2 ^ (144 * i) by ring]
    exact leBytes_add_mul _ _ _ _ (by norm_num)
  rw [hhi, hS, show 50 + 18 * n = 16 + (16 + (16 + (2 + 18 * n))) by ring,
    show (2 : ℕ) ^ 128 = 256 ^ 16 by norm_num,
    leBytes_add_mul _ _ _ _ (by norm_num; omega), leBytes_add_mul _ _ _ _ (by norm_num at h1 ⊢; omega),
    leBytes_add_mul _ _ _ _ (by norm_num at h2 ⊢; omega), last]
  simp only [List.append_assoc]

/-- The leaf's cell `2`: `c2 + SP_WOTS_PK`, the type `WOTS_PK`. -/
theorem spC2_pk (tree leaf : ℕ) : spC2 tree 0 leaf 0 + lit spWotsPk = spC2 tree 1 leaf 0 := by
  have hA : tree / 256 % 256 + tree % 256 * 2 ^ 8 < 2 ^ 40 := by omega
  have e0 : ofLE (spAdrsMidBytes tree 0 leaf 0) =
      2 ^ 64 * (leaf / 256 % 256 + leaf % 256 * 2 ^ 8) + (tree / 256 % 256 + tree % 256 * 2 ^ 8) := by
    rw [ofLE_spAdrsMidBytes]; ring
  have e1 : ofLE (spAdrsMidBytes tree 1 leaf 0) =
      2 ^ 64 * (leaf / 256 % 256 + leaf % 256 * 2 ^ 8) +
        (2 ^ 40 * 1 + (tree / 256 % 256 + tree % 256 * 2 ^ 8)) := by
    rw [ofLE_spAdrsMidBytes]; ring
  rw [spC2, spC2, lit_eq_eOfNat128, spWotsPk, ← eOfNat128_xor, e0, e1,
    ← two_pow_mul_xor (show tree / 256 % 256 + tree % 256 * 2 ^ 8 < 2 ^ 64 by omega), Nat.xor_assoc,
    Nat.xor_comm _ (2 ^ 40), show (2 : ℕ) ^ 40 = 2 ^ 40 * 1 by ring, two_pow_mul_xor hA,
    two_pow_mul_xor (by omega)]
  simp only [mul_one]

/-- **`sp_wots`'s leaf is the statement's `leafHash` of the tips**, at the key's cells. -/
theorem spLeafV_eq (seed : BitVec 144) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex)
    (leaf : Sphincs.TreeLeafIndex) (ht : tree.val < 2 ^ 24) (w : ℕ → ℕ) (hw : ∀ i, w i < 2 ^ 144) :
    spLeafV (spSeedLo seed) (spC1 seed layer.val tree.val) (spC2 tree.val 0 leaf.val 0) w =
      (Sphincs.Verification.leafHash (m := Id) keccakF1600 seed layer tree leaf
        fun i => (BitVec.ofNat 144 (w i) : Sphincs.Digest)).toNat := by
  have hl := layer.isLt
  have he : leaf.val < 2 ^ 16 := lt_of_lt_of_le leaf.isLt (by decide)
  simp only [Sphincs.layerCount] at hl
  rw [spLeafV, spLeafCells, spC2_pk, spLeafLen, show 1346 = 50 + 18 * 72 by norm_num]
  exact hashV_payload seed .wotsPublicKey (by omega) ht he (by norm_num) (by norm_num) w hw
    (by norm_num) (by norm_num)

end
end LeanVM.Guest.B1.Sig
