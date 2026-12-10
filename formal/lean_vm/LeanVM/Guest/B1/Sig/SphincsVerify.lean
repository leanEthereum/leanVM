/-
  LeanVM.Guest.B1.Sig.SphincsVerify

  leanSPHINCS verification (`Sphincs.verifyBytes`) of the signature the check reads, as conditions
  on its parts: the digest, the FORS key, each layer's key and path, the top root.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsSig
import Mathlib.Tactic.Ring

/-!
# leanSPHINCS verification, by parts

Over a permutation `π` in `Id`, `verifyBytes` of a key, a message and a signature `R ‖ FORS ‖ L₀ ‖
L₁ ‖ L₂` of the right lengths is `true` when the digest gives the index and the FORS leaves, the
FORS signature reaches a FORS key `M₀`, layer `l` reaches `M_{l+1}` from `M_l` (`verifyLayer`), and
`M₃` is the key's root (`verifyBytes_of`). A layer reaches its root when its WOTS+C signature, a
4-byte counter and its chains, reaches a leaf and its path climbs from that leaf to the root
(`verifyLayer_of`).

The signature the check reads (`spSigBytes`) is such a concatenation (`spSigBytes_eq`), and
`spSigOf` keeps its bytes (`spSigOf_bytes`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Semantics Sphincs

@[expose] public section

variable (π : KeccakState → KeccakState)

/-- **A layer reaches its root**: its WOTS+C signature, the counter and the chains, reaches the leaf
`pk`, and the path climbs from it to `root`. -/
theorem verifyLayer_of {P : Bytes} {index l : Nat} {M ctr chains path pk root : Bytes}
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
theorem verifyBytes_of {pk msg R fors L0 L1 L2 : Bytes} (hpk : pk.length = 36) (hm : msg.length = 36)
    (hR : R.length = valueBytes) (hf : fors.length = forsTreeCount * (forsTreeHeight + 1) * valueBytes)
    (h0 : L0.length = 4 + chainCount * valueBytes + 5 * valueBytes)
    (h1 : L1.length = 4 + chainCount * valueBytes + 5 * valueBytes)
    (h2 : L2.length = 4 + chainCount * valueBytes + 18 * valueBytes)
    {index : Nat} {indices : List Nat} {M0 M1 M2 : Bytes}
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
    simp [hR, hf, h0, h1, h2, signatureByteCount, layerHeights, valueBytes, forsTreeCount,
      forsTreeHeight, chainCount]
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

/-- The bytes of `n` values, in order. -/
def valsBytes (n : Nat) (f : Nat → Vector UInt8 18) : Bytes := (List.range n).flatMap fun i => (f i).toList

theorem length_valsBytes (n : Nat) (f : Nat → Vector UInt8 18) : (valsBytes n f).length = 18 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [valsBytes, List.range_succ, List.flatMap_append, List.length_append, ← valsBytes, ih]
    simp [Nat.mul_succ]


/-- Value `i`'s bytes in `n` values' bytes. -/
theorem drop_take_valsBytes (f : Nat → Vector UInt8 18) : ∀ n i, i < n →
    ((valsBytes n f).drop (18 * i)).take 18 = (f i).toList
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    have hA := length_valsBytes n f
    rw [valsBytes, List.range_succ, List.flatMap_append, ← valsBytes]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases hi : i < n
    · rw [List.drop_append_of_le_length (by rw [hA]; omega), List.take_append_of_le_length
        (by simp [hA]; omega), drop_take_valsBytes f n i hi]
    · have e : i = n := by omega
      subst e
      rw [List.drop_left' (by rw [hA]), List.take_of_length_le (by simp)]

/-- **`n` values' bytes cut in chunks of 18** are the values. -/
theorem chunks_valsBytes (n : Nat) (f : Nat → Vector UInt8 18) :
    chunks (valsBytes n f) valueBytes = (List.range n).map fun i => (f i).toList := by
  unfold chunks
  rw [length_valsBytes, show (18 * n + valueBytes - 1) / valueBytes = n by simp [valueBytes]; omega]
  exact List.map_congr_left fun i hi => drop_take_valsBytes f n i (List.mem_range.mp hi)

/-- The FORS signature: per tree its secret and its path. -/
def spForsBytes (vals : SpSlot → Vector UInt8 18) : Bytes :=
  (List.range spTrees).flatMap fun ch =>
    (vals (.forsSecret ch)).toList ++ valsBytes spHeight fun z => vals (.forsSib ch z)

/-- Layer `l`'s WOTS+C chains. -/
def spChainBytes (vals : SpSlot → Vector UInt8 18) (l : Nat) : Bytes :=
  valsBytes chainCount fun i => vals (.chain l i)

/-- Layer `l`'s path. -/
def spPathBytes (vals : SpSlot → Vector UInt8 18) (l : Nat) : Bytes :=
  valsBytes (layerHeights.getD l 0) fun z => vals (.sib l z)

/-- Layer `l`'s signature: its counter, its chains, its path. -/
def spLayerBytes (vals : SpSlot → Vector UInt8 18) (l : Nat) : Bytes :=
  (vals (.ctr l)).toList.take 4 ++ spChainBytes vals l ++ spPathBytes vals l

theorem spSigBytes_eq (vals : SpSlot → Vector UInt8 18) :
    spSigBytes vals = (vals .rand).toList ++ spForsBytes vals ++ spLayerBytes vals 0 ++
      spLayerBytes vals 1 ++ spLayerBytes vals 2 := by
  unfold spSigBytes
  rw [show List.range 3 = [0, 1, 2] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, spForsBytes,
    spLayerBytes, spChainBytes, spPathBytes, valsBytes]

theorem length_spForsBytes (vals : SpSlot → Vector UInt8 18) :
    (spForsBytes vals).length = forsTreeCount * (forsTreeHeight + 1) * valueBytes := by
  have : ∀ n, ((List.range n).flatMap fun ch =>
      (vals (.forsSecret ch)).toList ++ valsBytes spHeight fun z => vals (.forsSib ch z)).length =
      n * (spHeight + 1) * 18 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append, ih]
      simp [length_valsBytes]
      ring
  rw [spForsBytes, this]
  rfl

theorem length_spLayerBytes (vals : SpSlot → Vector UInt8 18) (l : Nat) :
    (spLayerBytes vals l).length = 4 + chainCount * valueBytes + layerHeights.getD l 0 * valueBytes := by
  simp only [spLayerBytes, spChainBytes, spPathBytes, List.length_append, length_valsBytes,
    List.length_take, Vector.length_toList]
  simp [chainCount, valueBytes, Nat.mul_comm]

/-- **`spSigOf` keeps its bytes**: `spSigBytes` has `signatureByteCount` of them. -/
theorem spSigOf_bytes (vals : SpSlot → Vector UInt8 18) : (spSigOf vals).bytes.toList = spSigBytes vals := by
  have hl : (spSigBytes vals).length = signatureByteCount := by
    rw [spSigBytes_eq]
    simp only [List.length_append, Vector.length_toList, length_spForsBytes, length_spLayerBytes]
    rfl
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp [spSigOf, Signature.ofBytes, List.getD_eq_getElem?_getD, h2]

end
end LeanVM.Guest.B1.Sig
