module

public import LeanVM.Pcs.Sound.Verifier
public import LeanVM.Pcs.Sound.Natural

/-!
# leanPCS's verifier over the calls is the statement's

At SHAKE256-320 and Keccak-256 over the permutation, the verifier with hashes of its own is the
statement's (`verifyWith_eq_withHash`); over the calls answered in the random-permutation model
it is the statement's over the lazily sampled permutation (`pcsV_real`); and the statement's
verifier commutes with the reading of the statement's model in VCVio (`verifierReadsInVcv`).
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Verifier LeanVM.RpmVcv
open OracleComp OracleSpec
open Common (lazyRandomPermutationOracles)

/-- **The statement's verifier is the verifier with SHAKE256-320 and Keccak-256 over the
permutation.** -/
theorem verifyWith_eq_withHash {m : Type → Type} [Monad m] [LawfulMonad m]
    (π : KeccakState → m KeccakState) (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (proof : Proof) :
    verifyWith π shape commitment claim proof =
      verifyWithHash (shake256_320With π) (keccak256With π) π shape commitment claim proof := by
  have hF : verifyFoldsWith π shape commitment claim proof =
      verifyFoldsWithHash (shake256_320With π) (keccak256With π) π shape commitment claim proof := by
    unfold verifyFoldsWith verifyFoldsWithHash
    generalize ladder shape.n shape.logInvRate = L
    rcases L with _ | _ | ⟨first, tail⟩
    · rfl
    · rfl
    · simp only [oodPointWith, oodPointWithHash, claimSeedWith, claimSeedWithHash,
        run_eq π _ _ ([] : List Ev), bind_map_left]
      refine bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun a ↦ ?_
      rcases a with _ | ⟨f, s⟩ <;> rfl
  rw [verifyWith, verifyWithHash, hF]

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (S : Bytes → m Digest320) (Kc : Bytes → m Digest256) (F : KeccakState → m KeccakState)

include hpure hbind

/-- **A monad morphism commutes with the verifier over the hashes and the permutation.** -/
theorem verifyWithHash_natural (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (proof : Proof) :
    φ (verifyWithHash S Kc F shape commitment claim proof) =
      verifyWithHash (fun x ↦ φ (S x)) (fun x ↦ φ (Kc x)) (fun x ↦ φ (F x)) shape commitment
        claim proof := by
  simp only [verifyWithHash, verifyFoldsWithHash, oodPointWithHash, claimSeedWithHash, hbind, hpure]
  split
  · simp only [hbind, hpure, HashSig.OverPermutation.mapM_natural φ hpure hbind,
      runWithHashC_natural φ hpure hbind]
    congr 1
    refine bind_congr fun _ ↦ bind_congr fun _ ↦ bind_congr fun a ↦ ?_
    split <;> exact hpure _
  · simp only [hpure]

/-- **A monad morphism commutes with the statement's verifier**, over `φ ∘ π`. -/
theorem verifyWith_natural (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) :
    φ (verifyWith F shape commitment claim proof) =
      verifyWith (fun x ↦ φ (F x)) shape commitment claim proof := by
  rw [verifyWith_eq_withHash, verifyWith_eq_withHash, verifyWithHash_natural φ hpure hbind]
  congr 1
  · funext x
    exact shake256_320With_natural φ hpure hbind F x
  · funext x
    exact keccak256With_natural φ hpure hbind F x

end Natural

/-- **The statement's verifier over its `π`, read in VCVio, is the verifier over VCVio's.** -/
theorem verifierReadsInVcv : VerifierReadsInVcv := by
  intro shape commitment claim proof
  rw [verifyWith_natural (fun {_} ↦ Rpm.toOracleComp) (fun _ ↦ Rpm.toOracleComp_pure _)
    (fun _ _ ↦ Rpm.toOracleComp_bind _ _)]
  simp only [Rpm.toOracleComp_queryPermutation]

/-- **In the random-permutation model the verifier over the calls is the statement's** over the
lazily sampled permutation. -/
theorem pcsV_real (z : ExtractionInput) :
    simulateQ pcsCallsOverRandomPermutation (pcsV z) =
      simulateQ lazyRandomPermutationOracles
        (verifyWith Common.queryPermutation z.shape z.commitment z.claim z.proof) := by
  have hπ : (fun x ↦ simulateQ lazyRandomPermutationOracles (Common.queryPermutation x)) =
      lazyPermutationForward := by
    funext s
    simp only [Common.queryPermutation, simulateQ_spec_query]
    rfl
  rw [pcsV, verifyWithHash_natural (fun {_} ↦ simulateQ pcsCallsOverRandomPermutation)
      (fun _ ↦ simulateQ_pure _ _) (fun _ _ ↦ simulateQ_bind _ _ _),
    verifyWith_natural (fun {_} ↦ simulateQ lazyRandomPermutationOracles)
      (fun _ ↦ simulateQ_pure _ _) (fun _ _ ↦ simulateQ_bind _ _ _), hπ,
    verifyWith_eq_withHash lazyPermutationForward]
  congr 1
  · funext x
    simp only [callShake, callHash, simulateQ_spec_query, pcsCallsOverRandomPermutation,
      pcsHashWith_shake]
  · funext x
    simp only [callKeccak, callHash, simulateQ_map, simulateQ_spec_query,
      pcsCallsOverRandomPermutation, pcsHashWith_keccak]

end LeanPcs

end
