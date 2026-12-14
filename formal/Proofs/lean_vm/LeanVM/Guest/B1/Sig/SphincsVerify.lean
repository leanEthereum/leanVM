/-
  LeanVM.Guest.B1.Sig.SphincsVerify

  leanSPHINCS verification (`Sphincs.OverPermutation.verifyBytes`) of the signature the check reads, as conditions
  on its parts: the digest, the FORS key, each layer's key and path, the top root.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsSig
import Mathlib.Tactic.Ring
import LeanVM.Protocol.KeccakHash

/-!
# leanSPHINCS verification, by parts

Over a permutation `π` in `Id`, `verifyBytes` of a key, a message and a signature `R ‖ FORS ‖ L₀ ‖
L₁ ‖ L₂` of the right lengths is `true` when the digest gives the index and the FORS leaves, the
FORS signature reaches a FORS key `M₀`, layer `l` reaches `M_{l+1}` from `M_l` (`verifyLayer`), and
`M₃` is the key's root (`verifyBytes_of`). A layer reaches its root when its WOTS+C signature, a
4-byte counter and its chains, reaches a leaf and its path climbs from that leaf to the root
(`verifyLayer_of`).

The signature the check reads (`spSigBytes`) is such a concatenation (`spSigBytes_eq`) of
18-byte values cut back by `chunks` (`chunks_flatMap`), and `spSigOf` keeps its bytes
(`spSigOf_bytes`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics Sphincs Sphincs.OverPermutation
open HashSig (HashInput valueBytes)
open LeanVM.Guest.Value.Keccak (cellBytes)

@[expose] public section

variable (π : KeccakState → KeccakState)

/-- **A layer reaches its root**: its WOTS+C signature, the counter and the chains, reaches the leaf
`pk`, and the path climbs from it to `root`. -/
theorem verifyLayer_of {P : HashInput} {index l : Nat} {M ctr chains path pk root : HashInput}
    (hctr : ctr.length = 4) (hch : chains.length = chainCount * valueBytes)
    (hw : Id.run (wotsPublicKeyFromSignature (m := Id) π P l (position index l).1 (position index l).2 M
      (ctr ++ chains)) = some pk)
    (hc : Id.run (climb (m := Id) (treeNode (m := Id) π P l (position index l).1) pk (position index l).2
      (chunks path valueBytes)) = root) :
    Id.run (verifyLayer (m := Id) π P index l M (ctr ++ chains ++ path)) = some root := by
  have hlen : (ctr ++ chains).length = 4 + chainCount * valueBytes := by simp [hctr, hch]
  simp only [verifyLayer, List.take_left' hlen, List.drop_left' hlen]
  simp only [Id.run_bind, hw]
  exact congrArg some hc

/-- **Verification by parts**: the digest, the FORS key, the three layers, the top root. -/
theorem verifyBytes_of {pk msg R fors L0 L1 L2 : HashInput} (hpk : pk.length = 36) (hm : msg.length = 36)
    (hR : R.length = valueBytes) (hf : fors.length = forsTreeCount * (forsTreeHeight + 1) * valueBytes)
    (h0 : L0.length = 4 + chainCount * valueBytes + 5 * valueBytes)
    (h1 : L1.length = 4 + chainCount * valueBytes + 5 * valueBytes)
    (h2 : L2.length = 4 + chainCount * valueBytes + 18 * valueBytes)
    {index : Nat} {indices : List Nat} {M0 M1 M2 : HashInput}
    (hd : Id.run (messageDigest (m := Id) π R (pk.take valueBytes) (pk.drop valueBytes) msg) =
      (index, indices))
    (hF : Id.run (forsPublicKeyFromSignature (m := Id) π (pk.take valueBytes) (position index 0).1
      (position index 0).2 indices fors) = M0)
    (hl0 : Id.run (verifyLayer (m := Id) π (pk.take valueBytes) index 0 M0 L0) = some M1)
    (hl1 : Id.run (verifyLayer (m := Id) π (pk.take valueBytes) index 1 M1 L1) = some M2)
    (hl2 : Id.run (verifyLayer (m := Id) π (pk.take valueBytes) index 2 M2 L2) =
      some (pk.drop valueBytes)) :
    Id.run (verifyBytes (m := Id) π pk msg (R ++ fors ++ L0 ++ L1 ++ L2)) = true := by
  have hs : (R ++ fors ++ L0 ++ L1 ++ L2).length = signatureByteCount := by
    rw [show signatureByteCount = 5646 from rfl]
    simp [hR, hf, h0, h1, h2, valueBytes, forsTreeCount, forsTreeHeight, chainCount]
  simp only [List.append_assoc] at hs ⊢
  have t0 : (R ++ (fors ++ (L0 ++ (L1 ++ L2)))).take valueBytes = R := List.take_left' hR
  have d0 : (R ++ (fors ++ (L0 ++ (L1 ++ L2)))).drop valueBytes = fors ++ (L0 ++ (L1 ++ L2)) :=
    List.drop_left' hR
  have d1 : (R ++ (fors ++ (L0 ++ (L1 ++ L2)))).drop
      (valueBytes + forsTreeCount * (forsTreeHeight + 1) * valueBytes) = L0 ++ (L1 ++ L2) := by
    rw [← List.drop_drop, d0, List.drop_left' hf]
  unfold verifyBytes
  rw [ite_eq_right (by rw [hpk, hm, hs]; decide)]
  simp only [d1, List.drop_left' h0, List.take_left' h0, List.drop_left' h1, List.take_left' h1, t0, d0,
    List.take_left' hf, Id.run_bind, hd, hF, hl0, hl1, hl2]
  simp

/-! ## The signature the check reads -/

/-- `n` pieces of `k` bytes each have `n k` bytes. -/
theorem length_flatMap_range {f : ℕ → HashInput} {k : ℕ} (hf : ∀ i, (f i).length = k) :
    ∀ n, ((List.range n).flatMap f).length = n * k
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, List.length_append, length_flatMap_range hf n]
    simp [hf, Nat.succ_mul]

/-- Piece `i` of `n` pieces of `k` bytes. -/
theorem drop_take_flatMap {f : ℕ → HashInput} {k : ℕ} (hf : ∀ i, (f i).length = k) : ∀ n i, i < n →
    (((List.range n).flatMap f).drop (k * i)).take k = f i
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    have hA := length_flatMap_range hf n
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases hi : i < n
    · have hki : k * i + k ≤ n * k := by
        have h := Nat.mul_le_mul_left k hi
        rw [Nat.mul_succ, Nat.mul_comm k n] at h
        exact h
      rw [List.drop_append_of_le_length (by rw [hA]; omega), List.take_append_of_le_length
        (by simp [hA]; omega), drop_take_flatMap hf n i hi]
    · have e : i = n := by omega
      subst e
      rw [List.drop_left' (by rw [hA, Nat.mul_comm]), List.take_of_length_le (by simp [hf])]

/-- **`n` pieces of `k > 0` bytes cut in chunks of `k`** are the pieces. -/
theorem chunks_flatMap {f : ℕ → HashInput} {k : ℕ} (hk : 0 < k) (hf : ∀ i, (f i).length = k) (n : ℕ) :
    chunks ((List.range n).flatMap f) k = (List.range n).map f := by
  unfold chunks
  rw [length_flatMap_range hf, show (n * k + k - 1) / k = n by
    rw [show n * k + k - 1 = (k - 1) + k * n by rw [Nat.mul_comm]; omega, Nat.add_mul_div_left _ _ hk,
      Nat.div_eq_of_lt (by omega), Nat.zero_add]]
  exact List.map_congr_left fun i hi => drop_take_flatMap hf n i (List.mem_range.mp hi)

/-- The FORS signature: per tree its secret and its path. -/
noncomputable def spForsBytes (ρ : SphName → E) : HashInput :=
  (List.range forsTreeCount).flatMap fun ch => slotValue (ρ (.fsec ch 0)) (ρ (.fsec ch 1)) ++
    (List.range forsTreeHeight).flatMap fun z => slotValue (ρ (.fsib ch (2 * z))) (ρ (.fsib ch (2 * z + 1)))

/-- Layer `l`'s chains' values. -/
noncomputable def spChainBytes (ρl : LName → E) : HashInput :=
  (List.range chainCount).flatMap fun i => spChainValue ρl i

/-- Layer `l`'s path. -/
noncomputable def spPathBytes (ρ : SphName → E) (l : ℕ) : HashInput :=
  (List.range (layerHeights.getD l 0)).flatMap fun z => slotValue (ρ (.sib l (2 * z))) (ρ (.sib l (2 * z + 1)))

/-- Layer `l`'s signature: its counter, its chains, its path. -/
noncomputable def spLayerBytes (ρ : SphName → E) (ρl : ℕ → LName → E) (l : ℕ) : HashInput :=
  spCounterBytes (ρl l) ++ spChainBytes (ρl l) ++ spPathBytes ρ l

theorem spSigBytes_eq (ρ : SphName → E) (ρl : ℕ → LName → E) :
    spSigBytes ρ ρl = spRandBytes ρ ++ spForsBytes ρ ++ spLayerBytes ρ ρl 0 ++
      spLayerBytes ρ ρl 1 ++ spLayerBytes ρ ρl 2 := by
  unfold spSigBytes
  rw [show List.range 3 = [0, 1, 2] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, spForsBytes,
    spLayerBytes, spChainBytes, spPathBytes, Sphincs.forsTreeCount, Sphincs.forsTreeHeight,
    Sphincs.chainCount]

theorem length_spRandBytes (ρ : SphName → E) : (spRandBytes ρ).length = valueBytes := by
  simp [spRandBytes, cellBytes, K.toBytes, valueBytes]

theorem length_spChainValue (ρl : LName → E) (i : ℕ) : (spChainValue ρl i).length = 18 := by
  unfold spChainValue
  split
  · exact length_gridValue _ _
  · exact length_slotValue _ _

theorem length_spForsBytes (ρ : SphName → E) :
    (spForsBytes ρ).length = forsTreeCount * (forsTreeHeight + 1) * valueBytes := by
  rw [spForsBytes, length_flatMap_range (k := (forsTreeHeight + 1) * 18) fun ch => by
    rw [List.length_append, length_slotValue, length_flatMap_range (fun _ => length_slotValue _ _)]; ring]
  simp [valueBytes, Nat.mul_assoc]

theorem length_spLayerBytes (ρ : SphName → E) (ρl : ℕ → LName → E) (l : ℕ) :
    (spLayerBytes ρ ρl l).length = 4 + chainCount * valueBytes + layerHeights.getD l 0 * valueBytes := by
  simp only [spLayerBytes, spChainBytes, spPathBytes, spCounterBytes, List.length_append, List.length_map,
    List.length_range, length_flatMap_range (length_spChainValue (ρl l)),
    length_flatMap_range (fun _ => length_slotValue _ _), valueBytes]

/-- **`spSigOf` keeps its bytes**: `spSigBytes` has `signatureByteCount` of them. -/
theorem spSigOf_bytes (ρ : SphName → E) (ρl : ℕ → LName → E) :
    (spSigOf ρ ρl).bytes.toList = spSigBytes ρ ρl := by
  have hl : (spSigBytes ρ ρl).length = signatureByteCount := by
    rw [spSigBytes_eq]
    simp only [List.length_append, length_spRandBytes, length_spForsBytes, length_spLayerBytes]
    rfl
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp [spSigOf, Signature.ofBytes, List.getD_eq_getElem?_getD, h2]

end
end LeanVM.Guest.B1.Sig
