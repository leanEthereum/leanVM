module

public import LeanVM.Pcs.Sound.Seedings
public import LeanVM.Protocol.Compile.Rom.Eager
import VCVio.EvalDist.Monad.Basic

/-!
# The random-oracle engine's bound for leanPCS

`prEvent_engine_le`: at a rate exponent, for an adversary of at most `QA` queries to the two
random oracles that outputs an opening, the verifier accepts while the final log fails
(`Fail pcsRefs`) or is not good for the opening (`GoodLog`) with probability at most
`(QA + 2^14) · pcsTau + N (N + 1) / 2^255`, `N = QA + 2^14`.

It follows from the same bound with Keccak-256 programmed on the 47-byte inputs, the
out-of-domain inputs, by any table `O` (`prEvent_engineProg_le`), for an adversary that outputs a
statement and a proof (`PcsStatement`): the event does not read `O`, so the bound at every `O` is
the bound in the lazy experiment (`prEvent_logExperiment_le_of_forall_ofLength`).

`prEvent_engineProg_le` is the random-oracle engine's theorem (`romSound_logGen`,
`LeanVM.Protocol.Compile.Rom.SoundG`) at the seedings `pcsSeeds` (`Pcs/Sound/Seedings.lean`), whose
failure term is `failBound_pcsRefs`, the doom certificate of the ghost program (`pcsCert`,
`Pcs/Sound/Cert.lean`) and the event `Fail pcsRefs ℓ ∨ ¬ GoodLog z ℓ`.
-/

set_option warningAsError false -- TODO(WP-S, WP-A): remove with `prEvent_engineProg_le`'s `sorry`

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom LeanVM.Protocol.Rom

/-- **The opening a statement and a proof make** at a rate exponent, with no commit transcript:
what the verifier and `GoodLog` read of an `ExtractionInput`. -/
def PcsStatement.input (logInvRate : ℕ) (z : PcsStatement × Proof) : ExtractionInput :=
  ⟨⟨z.1.n, logInvRate⟩, z.1.commitment, [], z.1.claim, z.2⟩

/-- The statement and the proof of an opening. -/
def ExtractionInput.statement (a : ExtractionInput) : PcsStatement × Proof :=
  (⟨a.shape.n, a.commitment, a.claim⟩, a.proof)

/-- **The engine's bound for leanPCS, Keccak-256 programmed on the out-of-domain inputs.** At a
rate exponent and for every table `O` of answers at the 47-byte inputs, an adversary of at most
`QA` queries that outputs a statement and a proof makes the verifier accept while the final log
fails or is not good for the opening with probability at most
`(QA + 2^14) · pcsTau + N (N + 1) / 2^255`, `N = QA + 2^14`. -/
theorem prEvent_engineProg_le (logInvRate : ℕ) (O : Bytes → Digest256)
    (A : OracleComp KeccakCalls (PcsStatement × Proof)) (QA : ℕ) (hA : IsTotalQueryBound A QA) :
    Pr{let z ← logExperimentProg (ofLength 47) O A fun z ↦
          pcsV (PcsStatement.input logInvRate z)}[
        z.1.2 = true ∧
          (Fail pcsRefs z.2 ∨ ¬ GoodLog (PcsStatement.input logInvRate z.1.1) z.2)] ≤
      ((QA + verifierCallBound : ℕ) : ℝ≥0∞) * pcsTau +
        (((QA + verifierCallBound) * (QA + verifierCallBound + 1) : ℕ) : ℝ≥0∞) / 2 ^ 255 := by
  /- TODO(WP-S, WP-A): `romSound_logGen` at
  * the program of every `n`: a read of `n`, then `pcsProgramI ⟨n, logInvRate⟩`, its certificate
    glued from `pcsCert` (`.fail`'s at a shape without levels), `εmax = pcsTau`
    (`pcsCert_bound_min`);
  * `σ := pcsSeeds logInvRate root`, `root x [W₀]` the read of `n` then `rootHistory` of `W₀`, the
    claim, the commitment's values and the two points read off `O` (`oodPointsWithHash` at
    `fun y ↦ pure (O y)`); `failBound σ N` is `failBound_pcsRefs`;
  * the completion `pcsCmp` past the read of `n`;
  * `hacc`: `accepts_of_verifyWithHash` (`Pcs/Sound/VerifierRun.lean`), `pcsSeed_run`, the log's
    points are `O`'s by `ProgLog`, then the ghost's run (WP-S's bridge from `pcsRunWithHash`);
  * `bad z ℓ := Fail pcsRefs ℓ ∨ ¬ GoodLog (z.input logInvRate) ℓ`; `hbad`: the root history is
    doomed (`pcsCert_D_root`), and `StaticG` of the extracted history at the statement is
    `GoodLog`'s `Static` at the log's points (`partialPoint_of_oodPoints`), `wordAt` being the
    extracted word. -/
  sorry

/-- The logged experiment of an adversary whose output is read through `f`. -/
theorem logExperiment_map {α β : Type} (f : α → β) (A : OracleComp KeccakCalls α)
    (V : β → OracleComp KeccakCalls Bool) :
    logExperiment (f <$> A) V =
      (fun z ↦ ((f z.1.1, z.1.2), z.2)) <$> logExperiment A fun a ↦ V (f a) := by
  have e : (f <$> A >>= fun b ↦ (b, ·) <$> V b) =
      (fun r : α × Bool ↦ (f r.1, r.2)) <$> (A >>= fun a ↦ (a, ·) <$> V (f a)) := by
    simp only [bind_map_left, map_bind, Functor.map_map]
  rw [logExperiment, e, simulateQ_map, StateT.run_map]
  rfl

/-- **The engine's bound for leanPCS.** At a rate exponent, for an adversary of at most `QA`
queries to the two random oracles that outputs an opening, the verifier accepts while the final
log fails (`Fail pcsRefs`) or is not good for the opening (`GoodLog`) with probability at most
`(QA + 2^14) · pcsTau + N (N + 1) / 2^255`, `N = QA + 2^14`. -/
theorem prEvent_engine_le (logInvRate : ℕ) (A : OracleComp KeccakCalls ExtractionInput) (QA : ℕ)
    (hA : IsTotalQueryBound A QA) :
    Pr{let z ← logExperiment A fun a ↦ pcsV (a.atRate logInvRate)}[
        z.1.2 = true ∧ (Fail pcsRefs z.2 ∨ ¬ GoodLog (z.1.1.atRate logInvRate) z.2)] ≤
      ((QA + verifierCallBound : ℕ) : ℝ≥0∞) * pcsTau +
        (((QA + verifierCallBound) * (QA + verifierCallBound + 1) : ℕ) : ℝ≥0∞) / 2 ^ 255 := by
  have h := prEvent_logExperiment_le_of_forall_ofLength 47 (ExtractionInput.statement <$> A)
    (fun z ↦ pcsV (PcsStatement.input logInvRate z))
    (fun r ℓ ↦ r.2 = true ∧ (Fail pcsRefs ℓ ∨ ¬ GoodLog (PcsStatement.input logInvRate r.1) ℓ))
    (fun O ↦ prEvent_engineProg_le logInvRate O _ QA ((isTotalQueryBound_map_iff _ _ _).mpr hA))
  rw [logExperiment_map, prEvent_map] at h
  exact h

end LeanPcs

end
