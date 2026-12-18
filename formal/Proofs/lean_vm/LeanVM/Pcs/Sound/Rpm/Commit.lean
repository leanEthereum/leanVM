module

public import LeanVM.Pcs.RpmCalls
public import LeanVM.Protocol.ExperimentRpm
public import LeanVM.Protocol.ToVCVio.Rom.LoggedOracle

/-!
# The commit log and the experiment split at the commitment

What leanPCS's extractor reads, and the random-oracle experiment its proof runs in:

* `commitQueries`, `commitEvals`: the permutation queries of the statement's commit log
  (`Rpm.Log`), and the hash evaluations they hold (`pcsEvaluations`). An extractor defined through
  them reads VCVio's log through its permutation queries (`commitQueries_transcriptOfVcv`).
* `commitExperiment`: the experiment against the two random oracles of leanPCS's calls over one
  ordered log (`PcsLog`, `Rom.loggedRO`), split at the commitment: the commit phase, then the
  opening phase and the verifier, with the length of the log at the commitment. Read without the
  split it is the logged experiment (`map_commitExperiment`), and the log at the commitment is a
  prefix of the final one (`prefix_of_mem_support_loggedRO`).
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The commit log -/

/-- The permutation queries of the statement's log and their answers, oldest first: its coins
left out. -/
def commitQueries (log : Rpm.Log) : PermutationTranscript :=
  log.filterMap fun
    | ⟨.coin _, _⟩ => none
    | ⟨.permutation (.forward x), y⟩ => some (.forward x, y)
    | ⟨.permutation (.inverse y), x⟩ => some (.inverse y, x)

/-- **The hash evaluations of the statement's commit log**: those its permutation queries hold. -/
def commitEvals (log : Rpm.Log) : List (Bytes × Digest320) := pcsEvaluations (commitQueries log)

/-- **The statement's commit log, read from VCVio's, has VCVio's permutation queries.** -/
theorem commitQueries_transcriptOfVcv (log : Common.OracleQueryLog) :
    commitQueries (transcriptOfVcv log) = permutationQueriesVcv log := by
  induction log with
  | nil => rfl
  | cons e log ih =>
    rcases e with ⟨n | x | y, u⟩ <;>
      simp_all [commitQueries, transcriptOfVcv, permutationQueriesVcv, entryOfVcv, queryOfVcv]

/-! ## The experiment split at the commitment -/

/-- The ordered log of the two random oracles of leanPCS's calls: the fresh queries of the hash
and of the permutation, with their answers. -/
abbrev PcsLog : Type := List (Rom.LogEntry Bytes Digest320 KeccakState KeccakState)

/-- **The logged experiment split at the commitment**: the commit phase `A₁` against the logged
random oracles (`Rom.loggedRO`) from the empty log, then the opening phase `A₂` on its output and
the verifier `V` on the opening, from the log the commit phase left. The outcome is the commit
phase's output, the opening and the verdict, the length of the log at the commitment, and the
final log. -/
noncomputable def commitExperiment {γ α : Type} (A₁ : OracleComp PcsCalls γ)
    (A₂ : γ → OracleComp PcsCalls α) (V : α → OracleComp PcsCalls Bool) :
    ProbComp ((γ × α × Bool) × ℕ × PcsLog) :=
  (simulateQ Rom.loggedRO A₁).run [] >>= fun p ↦
    (fun r : (α × Bool) × PcsLog ↦ ((p.1, r.1.1, r.1.2), p.2.length, r.2)) <$>
      (simulateQ Rom.loggedRO (A₂ p.1 >>= fun a ↦ (a, ·) <$> V a)).run p.2

/-- **Read without the split, it is the logged experiment** of the two phases together. -/
theorem map_commitExperiment {γ α : Type} (A₁ : OracleComp PcsCalls γ)
    (A₂ : γ → OracleComp PcsCalls α) (V : α → OracleComp PcsCalls Bool) :
    (fun z ↦ ((z.1.2.1, z.1.2.2), z.2.2)) <$> commitExperiment A₁ A₂ V =
      Rom.logExperiment (A₁ >>= A₂) V := by
  unfold commitExperiment Rom.logExperiment
  rw [bind_assoc, simulateQ_bind, StateT.run_bind, map_bind]
  refine bind_congr fun p ↦ ?_
  rw [Functor.map_map]
  exact id_map _

/-- **A run of the logged random oracles extends its log.** -/
theorem prefix_of_mem_support_loggedRO {D₁ R₁ D₂ R₂ β : Type} [DecidableEq D₁] [DecidableEq D₂]
    [SampleableType R₁] [SampleableType R₂] (oa : OracleComp (Rom.Spec₂ D₁ R₁ D₂ R₂) β) :
    ∀ (ℓ : List (Rom.LogEntry D₁ R₁ D₂ R₂)) (z : β × List (Rom.LogEntry D₁ R₁ D₂ R₂)),
      z ∈ support ((simulateQ Rom.loggedRO oa).run ℓ) → ℓ <+: z.2 := by
  induction oa using OracleComp.inductionOn with
  | pure x =>
    intro ℓ z hz
    simp only [simulateQ_pure, StateT.run_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    exact List.prefix_refl _
  | query_bind t mx ih =>
    intro ℓ z hz
    rw [simulateQ_query_bind, StateT.run_bind] at hz
    simp only [OracleQuery.input_query, monadLift_self] at hz
    change z ∈ support ((Rom.loggedRO t).run ℓ >>= fun p ↦
      (simulateQ Rom.loggedRO (mx p.1)).run p.2) at hz
    rw [mem_support_bind_iff] at hz
    obtain ⟨p, hp, hz⟩ := hz
    have hp' : ℓ <+: p.2 := by
      rw [Rom.loggedRO_isLazySampler t ℓ] at hp
      beta_reduce at hp
      rcases hl : Rom.logLookup ℓ t with _ | u
      · rw [hl] at hp
        simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hp
        obtain ⟨u, -, rfl⟩ := hp
        rcases t with x | s <;> exact List.prefix_append _ _
      · rw [hl] at hp
        simp only [support_pure, Set.mem_singleton_iff] at hp
        subst hp
        exact List.prefix_refl _
    exact hp'.trans (ih p.1 p.2 z hz)

end LeanPcs

end
