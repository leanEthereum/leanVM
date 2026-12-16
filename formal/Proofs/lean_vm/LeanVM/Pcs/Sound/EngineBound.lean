module

public import LeanVM.Pcs.Sound.AnyShape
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
failure term is `failBound_pcsRefs`, the ghost program of every shape with its certificate, root
histories and completion (`Pcs/Sound/AnyShape.lean`, glued from `pcsCert`, `Pcs/Sound/Cert.lean`)
and the event `Fail pcsRefs ℓ ∨ ¬ GoodLog z ℓ`.
-/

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

/-- A computation of cost at most `Q`, each query costing at least one, makes at most `Q`
queries. -/
theorem isTotalQueryBound_of_cost {ι α : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → ℕ}
    (hw : ∀ t, 1 ≤ w t) {oa : OracleComp spec α} {Q : ℕ} (h : Common.QueryCostAtMost oa w Q) :
    IsTotalQueryBound oa Q := by
  induction oa using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [Common.isWeightBound_query_bind_iff] at h
    have := hw t
    exact isTotalQueryBound_query_bind_iff.mpr
      ⟨by omega, fun u ↦ (ih u (h.2 u)).mono (by omega)⟩

/-- The verifier makes at most `2^14` queries to the two random oracles. -/
theorem pcsV_queries (a : ExtractionInput) : IsTotalQueryBound (pcsV a) verifierCallBound :=
  isTotalQueryBound_of_cost (fun t ↦ by
    rcases t with x | s
    · exact Nat.le_add_left 1 _
    · exact le_rfl) (pcsV_calls a)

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
  have h := romSound_logGen (pcsAnyProgram logInvRate) (pcsAnyCert logInvRate)
    (pcsSeeds logInvRate (pcsAnyRoot logInvRate O)) (pcsAnyCmp logInvRate)
    (pcsAnyCmp_fits logInvRate) (rootOkGen_pcs logInvRate O) (rowsFit_pcsAnyProgram logInvRate)
    pcsTau (pcsAnyCert_bound logInvRate) O A QA hA
    (fun z ↦ pcsV (PcsStatement.input logInvRate z)) verifierCallBound (fun z ↦ pcsV_queries _)
    (fun z ℓ _ hp hv ↦ acceptsGen_pcs logInvRate O hp ((pcsV_look ℓ _).symm.trans hv))
    (fun z ℓ ↦ Fail pcsRefs ℓ ∨ ¬ GoodLog (PcsStatement.input logInvRate z) ℓ)
    (fun z ℓ hf hp hv hb ↦ doomedGen_pcs logInvRate O hp ((pcsV_look ℓ _).symm.trans hv)
      (hb.resolve_left hf))
  rwa [show failBound (pcsSeeds logInvRate (pcsAnyRoot logInvRate O)).toHashRefs _ =
    failBound pcsRefs _ from rfl, failBound_pcsRefs] at h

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
