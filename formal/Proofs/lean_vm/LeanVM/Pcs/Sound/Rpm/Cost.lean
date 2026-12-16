module

public import LeanVM.Pcs.Sound.Rpm.WithHash
public import LeanVM.Pcs.Calls
public import LeanVM.Protocol.Rpm.Cost
import LeanVM.Protocol.KeccakHash

/-!
# The permutation calls of leanPCS's verifier over the two calls

In the random-permutation model a Keccak-256 hash of `m` bytes costs `⌊m / 136⌋ + 1` calls of the
permutation and a direct call one (`LeanVM.RpmVcv.hashBlocks`): the two calls `KeccakCalls` are
oracles of the costs `LeanPcs.Calls.HashCost` asks (`hashCost_keccakCalls`). The verifier over
them (`pcsVerifierWithHash`) makes the `2n` out-of-domain coordinates, each a hash of `47` bytes
(`oodInput_length`), the claim's IV and the seed (`claimSeedWithHash_cost`) and the run of
`verifyWhir` (`LeanPcs.Calls.verifyWhir_run_cost`): at most `LeanPcs.Calls.verifierCalls`, which is
at most `2^14` at every valid shape (`LeanPcs.Calls.calls_le`). So it makes at most
`2^15 - 2^14` permutation calls on every proof, at every shape (`pcsVerifier_calls_le`).
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open OracleComp OracleSpec

/-- **The two calls cost their blocks and one**, as `LeanPcs.Calls` counts. -/
theorem hashCost_keccakCalls : Calls.HashCost hashBlocks callKeccak256 callKeccakF1600 :=
  ⟨fun data ↦ Common.isWeightBound_query hashBlocks (.inl data),
    fun x ↦ Common.isWeightBound_query hashBlocks (.inr x)⟩

/-- An out-of-domain input has `47` bytes. -/
theorem oodInput_length (shape : Shape) (root : Digest256) (index b : Nat) :
    (oodInput shape root index b).length = 47 := by
  simp only [oodInput, List.length_append, List.length_cons, List.length_nil, digestBytes_length]
  decide +kernel

/-- The out-of-domain points cost one call for each of their `2n` coordinates. -/
theorem oodPointsWithHash_cost (shape : Shape) (root : Digest256) :
    Common.QueryCostAtMost (oodPointsWithHash callKeccak256 shape root) hashBlocks
      (2 * shape.n) := by
  have hcoord : ∀ index b : Nat, Common.QueryCostAtMost (do
      let digest ← callKeccak256 (oodInput shape root index b)
      pure (elementOfBytes ((digestBytes digest).drop (32 - 24))) :
        OracleComp KeccakCalls E) hashBlocks 1 := fun index b ↦
    Calls.cost_bind (hashCost_keccakCalls.hash _) (fun _ ↦ Calls.cost_pure _ 0)
      (by rw [oodInput_length]; decide)
  unfold oodPointsWithHash
  refine Calls.cost_bind (Calls.mapM_cost _ 1 _ fun b _ ↦ hcoord 0 b) (fun _ ↦ Calls.cost_bind
    (Calls.mapM_cost _ 1 _ fun b _ ↦ hcoord 1 b) (fun _ ↦ Calls.cost_pure _ 0) le_rfl) ?_
  simp only [List.length_range]
  omega

/-- The claim's IV and the seed cost the blocks of the claim's bytes and one call. -/
theorem claimSeedWithHash_cost (shape : Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) :
    Common.QueryCostAtMost (claimSeedWithHash callKeccak256 callKeccakF1600 shape commitment claim)
      hashBlocks (Calls.blocks (106 + 24 * shape.n) + 1) :=
  Calls.cost_bind (by
    have := hashCost_keccakCalls.hash (claimBytes shape commitment claim)
    rwa [Calls.claimBytes_length] at this) (fun _ ↦ hashCost_keccakCalls.perm _) le_rfl

/-- **leanPCS's verifier makes at most `2^15 - 2^14` permutation calls** on every proof, at every
shape. -/
theorem pcsVerifier_calls_le (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) :
    Common.QueryCostAtMost (pcsVerifierWithHash shape commitment claim proof) hashBlocks
      (2 ^ 15 - 2 ^ 14) := by
  unfold pcsVerifierWithHash verifyWithHash
  rcases hl : ladder shape.n shape.logInvRate with _ | _ | ⟨first, rest⟩
  · exact Calls.cost_pure _ _
  · exact Calls.cost_pure _ _
  · dsimp only
    have hv : shape.Valid := by
      by_contra hv
      simp [ladder, hv] at hl
    have hcalls := (Calls.calls_le hv hl).2.2
    have hfits := Calls.fits hv hl
    refine Calls.cost_bind (oodPointsWithHash_cost shape commitment.root) (fun _ ↦
      Calls.cost_bind (claimSeedWithHash_cost shape commitment claim) (fun _ ↦
        Calls.cost_bind (Calls.verifyWhir_run_cost hashCost_keccakCalls hv hl _ _ ?_)
          (fun r ↦ ?_) (Nat.add_zero _).le) le_rfl) ?_
    · intro r hr
      obtain rfl := List.mem_singleton.1 hr
      exact ⟨Calls.le_maxLogDomain List.mem_cons_self, le_rfl, hfits.first⟩
    · split <;> exact Calls.cost_pure _ _
    · simp only [Calls.verifierCalls] at hcalls
      omega

end LeanPcs

end
