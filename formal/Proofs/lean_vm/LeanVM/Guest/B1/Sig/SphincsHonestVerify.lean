/-
  LeanVM.Guest.B1.Sig.SphincsHonestVerify

  A verifying leanSPHINCS signature, by parts: what its layers sign and reach.
-/

module

public import LeanVM.Guest.B1.Sig.SphincsHonestWords
import LeanVM.Guest.B1.Sig.SpLayerMeaning
import LeanVM.Guest.B1.Sig.SpRows
import LeanVM.Guest.B1.Sig.SphincsFors
import LeanVM.Guest.B1.Sig.SphincsVerify
import Mathlib.Tactic.IntervalCases

/-!
# A verifying signature, by parts

The converse of `verifyBytes_of`, at the honest words of `SphincsHonestWords`:

* a layer's WOTS+C signature reaches the key `SlData.key` exactly when its digits sum to the target
  (`wots_eq`), and a layer reaches the top of its path from it (`verifyLayer_eq`);
* the digest gives `shIndex` and `shIndices`, the FORS signature the FORS key `shForsKey`
  (`sph_forsKey`);
* so a verifying signature's layers each sign with digits summing to the target and the top
  layer's path reaches the key's root (`sph_verify_parts`).
-/

namespace LeanVM.Guest.B1.Sig

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open LeanVM.Protocol.Verifier LeanVM.Guest.Value.Keccak LeanVM.Protocol.KeccakHash

@[expose] public section

/-- A list of `n` entries is its entries. -/
theorem eq_range_getD {α : Type} {L : List (List α)} {n : ℕ} (hn : L.length = n) :
    L = (List.range n).map fun z => L.getD z [] := by
  subst hn
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    Option.getD_some]

theorem drop_add_eq {α : Type} (l : List α) (a b : ℕ) : l.drop (a + b) = (l.drop a).drop b := by
  rw [List.drop_drop]

theorem length_chunks (x : List UInt8) (k : ℕ) : (Sphincs.OverPermutation.chunks x k).length = (x.length + k - 1) / k := by
  simp [Sphincs.OverPermutation.chunks]

/-! ## A layer -/

/-- **A layer's WOTS+C signature reaches its key** exactly when its digits sum to the target. -/
theorem wots_eq (D : SlData) :
    Id.run (Sphincs.OverPermutation.wotsPublicKeyFromSignature (m := Id) keccakF1600 D.P D.layer D.tree D.leaf D.signed
      (D.sig.take (4 + Sphincs.chainCount * Sphincs.OverPermutation.valueBytes))) =
      if D.digits.sum = Sphincs.targetSum then some D.key else none := by
  unfold Sphincs.OverPermutation.wotsPublicKeyFromSignature
  by_cases h : D.digits.sum = Sphincs.targetSum
  · rw [ite_eq_left h]
    simp only [Id.run_bind]
    split
    · next hne => exact absurd h hne
    · simp only [Id.run_map, Id.run_bind, mapM_id]
      rfl
  · rw [ite_eq_right h]
    simp only [Id.run_bind]
    split
    · rfl
    · next hne => exact absurd (not_not.mp hne) h

/-- **A layer reaches the top of its path** from its key when its digits sum to the target, over
the `n` siblings its signature's path carries. -/
theorem verifyLayer_eq (D : SlData) {n : ℕ} {sib : ℕ → List UInt8}
    (hsib : Sphincs.OverPermutation.chunks (D.sig.drop (4 + Sphincs.chainCount * Sphincs.OverPermutation.valueBytes)) Sphincs.OverPermutation.valueBytes =
      (List.range n).map sib) :
    Id.run (Sphincs.OverPermutation.verifyLayer (m := Id) keccakF1600 D.P D.index D.layer D.signed D.sig) =
      if D.digits.sum = Sphincs.targetSum then some (pathAt D.P D.layer D.tree D.leaf D.key sib n) else none := by
  have hp : Sphincs.position D.index D.layer = (D.tree, D.leaf) := rfl
  unfold Sphincs.OverPermutation.verifyLayer
  rw [hp]
  simp only [Id.run_bind]
  rw [wots_eq D, hsib]
  by_cases h : D.digits.sum = Sphincs.targetSum
  · simp only [ite_eq_left h, Id.run_map]
    exact congrArg some (climb_climbAt _ _ _ _ n)
  · simp only [ite_eq_right h]
    rfl

/-! ## The signature's parts -/

section Parts

variable {pk : Sphincs.PublicKey} {m : HashSig.Message} {σ : Sphincs.Signature}

theorem length_shSig : (shSig σ).length = 5646 := by
  simp only [shSig, Vector.length_toList]
  decide

theorem length_shPart {l : ℕ} (hl : l < 3) : (shPart σ l).length = if l = 2 then 976 else 742 := by
  have h := length_shSig (σ := σ)
  interval_cases l
  · show (((shSig σ).drop 3186).take 742).length = 742
    simp only [List.length_take, List.length_drop, h]
    decide
  · show ((((shSig σ).drop 3186).drop 742).take 742).length = 742
    simp only [List.length_take, List.length_drop, h]
    decide
  · show (((shSig σ).drop 3186).drop 1484).length = 976
    simp only [List.length_drop, h]

/-- Layer `l`'s path is its siblings. -/
theorem shPath_chunks {l : ℕ} (hl : l < 3) :
    Sphincs.OverPermutation.chunks ((shPart σ l).drop (4 + Sphincs.chainCount * Sphincs.OverPermutation.valueBytes)) Sphincs.OverPermutation.valueBytes =
      (List.range (shHeight l)).map (shPathSib σ l) := by
  refine eq_range_getD ?_
  rw [length_chunks, List.length_drop, length_shPart hl]
  simp only [shHeight, Sphincs.OverPermutation.valueBytes, Sphincs.chainCount]
  split_ifs <;> rfl

/-- **Layer `l` reaches the slot above it** from the slot it signs when its digits sum to the
target. -/
theorem sph_verifyLayer {l : ℕ} (hl : l < 3) :
    Id.run (Sphincs.OverPermutation.verifyLayer (m := Id) keccakF1600 (shP pk) (shIndex pk m σ) l (shSigned pk m σ l) (shPart σ l)) =
      if (shD pk m σ l).digits.sum = Sphincs.targetSum then some (shSigned pk m σ (l + 1)) else none :=
  verifyLayer_eq (shD pk m σ l) (shPath_chunks hl)

/-- Chunk `i` of `x` is whole when `x` holds it. -/
theorem length_chunks_getD {x : List UInt8} {k i : ℕ} (hi : i < (x.length + k - 1) / k) (hk : k * i + k ≤ x.length) :
    ((Sphincs.OverPermutation.chunks x k).getD i []).length = k := by
  rw [Sphincs.OverPermutation.chunks, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
  simp only [Option.map_some, Option.getD_some, List.length_take, List.length_drop]
  omega

theorem length_shOpen {ch : ℕ} (hch : ch < 16) : (shOpen σ ch).length = 198 := by
  have h := length_shSig (σ := σ)
  have hk : (Sphincs.forsTreeHeight + 1) * Sphincs.OverPermutation.valueBytes = 198 := rfl
  have hX : (((shSig σ).drop Sphincs.OverPermutation.valueBytes).take
      (Sphincs.forsTreeCount * ((Sphincs.forsTreeHeight + 1) * Sphincs.OverPermutation.valueBytes))).length = 3168 := by
    simp only [List.length_take, List.length_drop, h]; decide
  unfold shOpen
  apply length_chunks_getD <;> rw [hX, hk] <;> omega

/-- FORS tree `ch`'s opening's siblings. -/
theorem shOpen_chunks {ch : ℕ} (hch : ch < 16) :
    Sphincs.OverPermutation.chunks ((shOpen σ ch).drop Sphincs.OverPermutation.valueBytes) Sphincs.OverPermutation.valueBytes =
      (List.range 10).map (shFsib σ ch) := by
  refine eq_range_getD ?_
  rw [length_chunks, List.length_drop, length_shOpen hch]
  decide

/-- The FORS signature's openings. -/
theorem shFors_chunks :
    Sphincs.OverPermutation.chunks ((shSig σ).drop Sphincs.OverPermutation.valueBytes |>.take
        (Sphincs.forsTreeCount * ((Sphincs.forsTreeHeight + 1) * Sphincs.OverPermutation.valueBytes)))
      ((Sphincs.forsTreeHeight + 1) * Sphincs.OverPermutation.valueBytes) = (List.range 16).map (shOpen σ) := by
  have h := length_shSig (σ := σ)
  refine eq_range_getD ?_
  rw [length_chunks, List.length_take, List.length_drop, h]
  decide

theorem shIndices_eq : shIndices pk m σ = (List.range 16).map (shS pk m σ) := by
  refine List.ext_getElem (by simp [shIndices, spMdOf, Sphincs.forsTreeCount]) fun i h1 h2 => ?_
  simp only [List.getElem_map, List.getElem_range, shS, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1,
    Option.getD_some]

/-- **The FORS signature reaches the FORS key.** -/
theorem sph_forsKey :
    Id.run (Sphincs.OverPermutation.forsPublicKeyFromSignature (m := Id) keccakF1600 (shP pk) (shTree pk m σ) (shLeaf pk m σ)
      (shIndices pk m σ) ((shSig σ).drop Sphincs.OverPermutation.valueBytes |>.take
        (Sphincs.forsTreeCount * ((Sphincs.forsTreeHeight + 1) * Sphincs.OverPermutation.valueBytes)))) = shForsKey pk m σ := by
  have hroots : Id.run (((shIndices pk m σ).zip (Sphincs.OverPermutation.chunks ((shSig σ).drop Sphincs.OverPermutation.valueBytes |>.take
        (Sphincs.forsTreeCount * ((Sphincs.forsTreeHeight + 1) * Sphincs.OverPermutation.valueBytes)))
      ((Sphincs.forsTreeHeight + 1) * Sphincs.OverPermutation.valueBytes))).zipIdx.mapM fun (x : (ℕ × List UInt8) × ℕ) => do
        let lh ← Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 (shP pk) (shTree pk m σ) (shLeaf pk m σ) x.2 0 x.1.1
          (x.1.2.take Sphincs.OverPermutation.valueBytes)
        Sphincs.OverPermutation.climb (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 (shP pk) (shTree pk m σ) (shLeaf pk m σ) x.2) lh x.1.1
          (Sphincs.OverPermutation.chunks (x.1.2.drop Sphincs.OverPermutation.valueBytes) Sphincs.OverPermutation.valueBytes)) =
      (List.range 16).map fun ch => shFors pk m σ ch 10 := by
    rw [shFors_chunks, shIndices_eq, zip_map_range, zipIdx_map_range, mapM_id, List.map_map]
    refine List.map_congr_left fun ch hc => ?_
    show Id.run (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 (shP pk) (shTree pk m σ) (shLeaf pk m σ) ch 0 (shS pk m σ ch)
      ((shOpen σ ch).take Sphincs.OverPermutation.valueBytes) >>= fun lh =>
        Sphincs.OverPermutation.climb (Sphincs.OverPermutation.forsNode (m := Id) keccakF1600 (shP pk) (shTree pk m σ) (shLeaf pk m σ) ch) lh
          (shS pk m σ ch) (Sphincs.OverPermutation.chunks ((shOpen σ ch).drop Sphincs.OverPermutation.valueBytes) Sphincs.OverPermutation.valueBytes)) = _
    rw [shOpen_chunks (List.mem_range.mp hc), Id.run_bind, climb_climbAt]
    rfl
  unfold Sphincs.OverPermutation.forsPublicKeyFromSignature
  simp only [Id.run_bind] at hroots ⊢
  rw [hroots, ← List.flatMap_def]
  rfl

/-- **A verifying signature, by parts**: each layer's digits sum to the target, and the top layer's
path reaches the key's root. -/
theorem sph_verify_parts (hv : Sphincs.OverPermutation.verifyWithKeccak pk m σ = true) :
    (∀ l < 3, (shD pk m σ l).digits.sum = Sphincs.targetSum) ∧ shSigned pk m σ 3 = shRoot pk := by
  have hd : Id.run (Sphincs.OverPermutation.messageDigest (m := Id) keccakF1600 (σ.bytes.toList.take Sphincs.OverPermutation.valueBytes)
      (pk.bytes.toList.take Sphincs.OverPermutation.valueBytes) (pk.bytes.toList.drop Sphincs.OverPermutation.valueBytes) m.bytes.toList) =
      (shIndex pk m σ, shIndices pk m σ) := rfl
  have hpos : Sphincs.position (shIndex pk m σ) 0 = (shTree pk m σ, shLeaf pk m σ) := rfl
  have hF : Id.run (Sphincs.OverPermutation.forsPublicKeyFromSignature (m := Id) keccakF1600 (pk.bytes.toList.take Sphincs.OverPermutation.valueBytes)
      (shTree pk m σ) (shLeaf pk m σ) (shIndices pk m σ) ((σ.bytes.toList.drop Sphincs.OverPermutation.valueBytes).take
        (Sphincs.forsTreeCount * (Sphincs.forsTreeHeight + 1) * Sphincs.OverPermutation.valueBytes))) = shSigned pk m σ 0 :=
    sph_forsKey
  have h0 : ∀ M, M = shSigned pk m σ 0 → Id.run (Sphincs.OverPermutation.verifyLayer (m := Id) keccakF1600
      (pk.bytes.toList.take Sphincs.OverPermutation.valueBytes) (shIndex pk m σ) 0 M
      ((σ.bytes.toList.drop (Sphincs.OverPermutation.valueBytes + Sphincs.forsTreeCount * (Sphincs.forsTreeHeight + 1) *
        Sphincs.OverPermutation.valueBytes)).take (4 + Sphincs.chainCount * Sphincs.OverPermutation.valueBytes + 5 * Sphincs.OverPermutation.valueBytes))) =
      if (shD pk m σ 0).digits.sum = Sphincs.targetSum then some (shSigned pk m σ 1) else none := by
    rintro M rfl; exact sph_verifyLayer (by decide)
  have hL : ∀ l < 3, ∀ M S, M = shSigned pk m σ l → S = shPart σ l → Id.run (Sphincs.OverPermutation.verifyLayer (m := Id)
      keccakF1600 (pk.bytes.toList.take Sphincs.OverPermutation.valueBytes) (shIndex pk m σ) l M S) =
      if (shD pk m σ l).digits.sum = Sphincs.targetSum then some (shSigned pk m σ (l + 1)) else none := by
    rintro l hl M S rfl rfl
    exact sph_verifyLayer hl
  unfold Sphincs.OverPermutation.verifyWithKeccak Sphincs.OverPermutation.verify Sphincs.OverPermutation.verifyBytes at hv
  rw [ite_eq_right (by simp only [Vector.length_toList]; decide)] at hv
  simp only [Id.run_bind, hd, hpos, hF, h0 _ rfl] at hv
  by_cases c0 : (shD pk m σ 0).digits.sum = Sphincs.targetSum
  swap
  · simp [c0] at hv
  simp only [c0, ↓reduceIte, Id.run_bind] at hv
  split at hv
  · next M1 heq1 =>
    have e1 : (if (shD pk m σ 1).digits.sum = Sphincs.targetSum then some (shSigned pk m σ 2) else none) =
        some M1 := by
      rw [← heq1]
      symm
      refine hL 1 (by decide) _ _ rfl ?_
      rfl
    by_cases c1 : (shD pk m σ 1).digits.sum = Sphincs.targetSum
    swap
    · simp [c1] at e1
    simp only [c1, ↓reduceIte, Option.some.injEq] at e1
    subst e1
    simp only [Id.run_bind] at hv
    split at hv
    · next M2 heq2 =>
      have e2 : (if (shD pk m σ 2).digits.sum = Sphincs.targetSum then some (shSigned pk m σ 3) else none) =
          some M2 := by
        rw [← heq2]
        symm
        refine hL 2 (by decide) _ _ rfl ?_
        rw [← drop_add_eq]
        rfl
      by_cases c2 : (shD pk m σ 2).digits.sum = Sphincs.targetSum
      swap
      · simp [c2] at e2
      simp only [c2, ↓reduceIte, Option.some.injEq] at e2
      subst e2
      refine ⟨fun l hl => ?_, beq_iff_eq.mp hv⟩
      interval_cases l
      · exact c0
      · exact c1
      · exact c2
    · simp at hv
  · simp at hv

end Parts

end
end LeanVM.Guest.B1.Sig
