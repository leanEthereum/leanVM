module

public import LeanVM.Pcs.Sound.ExtractStatic
public import LeanVM.Pcs.Sound.OodBind
public import LeanVM.Pcs.Sound.Rpm.Commit

/-!
# leanPCS's extractor

`pcsExtractor`, the straight-line extractor of `LeanPcs.Extraction`
(`Security/LeanPcsSoundness.lean`): the extractor on hash answers (`extractOn`,
`Pcs/Sound/Extractor.lean`) at the word under the root (`wordUnder`), on the hash evaluations of
the commit log (`commitEvals`).

* `pcsExtractor_of_static`: its correctness given the static condition (`extract_of_static`), on a
  commit log whose hash evaluations are the hash answers of the oracles' log at the commitment.
* `commitExperiment_eq`, `prEvent_ood_commitExperiment_le`, `prEvent_rootHit_commitExperiment_le`:
  the experiment split at the commitment (`commitExperiment`) is `commitRun` at the opening phase
  followed by the verifier, and the probabilities of the extractor's events in it
  (`Pcs/Sound/OodBind.lean`), at the deployed list bound.
-/

@[expose] public section

namespace LeanPcs

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Verifier LeanVM.Protocol.Compile LeanVM.Protocol.EndToEnd
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

/-- **leanPCS's extractor**: `extractOn` at the word under the root, on the hash evaluations of
the commit log (`commitEvals`). -/
noncomputable def pcsExtractor : CommitmentExtractor := fun shape commitment log ↦
  extractOn wordUnder shape commitment (RpmVcv.lookupEval (commitEvals log))

/-- **Correctness of leanPCS's extractor given the static condition**: `extract_of_static` on a
commit log whose hash evaluations are the hash answers of the log's first `k` entries. -/
theorem pcsExtractor_of_static {R : Rom.HashRefs kit}
    (hR : ∀ (n : ℕ) (root : Digest320) (b : ℕ),
      13 ∈ R.offsOf (oodInput n root b ++ [keccakTag]))
    {shape : Shape} (hv : shape.Valid) {commitment : Commitment} {claim : PcsClaim shape.n}
    {log : Rpm.Log} {ℓ : PcsLog} {k : ℕ} (hk : k ≤ ℓ.length)
    (hpre : RpmVcv.lookupEval (commitEvals log) = Rom.lookL (ℓ.take k))
    (hfail : ¬ Rom.Fail R ℓ) (hroot : ¬ RootHit commitment.root k ℓ)
    (hcoll : ¬ OodColl wordUnder shape.logInvRate ℓ)
    (hfit : ¬ NonConstFit wordUnder shape commitment k ℓ) {o : List E}
    (hp : pointAt ℓ shape.n commitment.root = o.map some)
    (hst : Static shape
      (Rom.extract (kit.hashAt ℓ) commitment.root (rootHeight shape) (2 ^ laneBits))
      claim.point.toList o claim.value commitment.oodValue) :
    ∃ words, pcsExtractor shape commitment log = some words ∧ claim.Holds words := by
  rw [pcsExtractor, hpre]
  exact extract_of_static hR hv hk hfail hroot hcoll hfit hp hst

/-! ## The events in the experiment split at the commitment -/

/-- **The experiment split at the commitment is `commitRun`** at the opening phase followed by the
verifier. -/
theorem commitExperiment_eq {γ α : Type} (A₁ : OracleComp PcsCalls γ)
    (A₂ : γ → OracleComp PcsCalls α) (V : α → OracleComp PcsCalls Bool) :
    commitExperiment A₁ A₂ V = commitRun A₁ fun c ↦ A₂ c >>= fun a ↦ (a, ·) <$> V a :=
  rfl

/-- **(iv) and (v) in the experiment split at the commitment**: an out-of-domain collision or a
non-constant fit after the commitment has probability at most `2^-160` times the expected number
of out-of-domain entries of the final log (`oodEntries`). -/
theorem prEvent_ood_commitExperiment_le (rd : WordReading) {γ α : Type}
    [MeasurableSpace ((γ × α × Bool) × ℕ × PcsLog)]
    [DiscreteMeasurableSpace ((γ × α × Bool) × ℕ × PcsLog)] (A₁ : OracleComp PcsCalls γ)
    (A₂ : γ → OracleComp PcsCalls α) (V : α → OracleComp PcsCalls Bool) (logInvRate : ℕ)
    (n : γ → ℕ) (commitment : γ → Commitment) :
    Pr{let z ← commitExperiment A₁ A₂ V}[OodColl rd logInvRate z.2.2 ∨
      NonConstFit rd ⟨n z.1.1, logInvRate⟩ (commitment z.1.1) z.2.1 z.2.2] ≤
      pcsEps * ∫⁻ z, (oodEntries z.2.2 : ℝ≥0∞) ∂𝒟[commitExperiment A₁ A₂ V] := by
  rw [commitExperiment_eq]
  exact prEvent_ood_pcsEps_le rd A₁ _ logInvRate n commitment

/-- **(iii) in the experiment split at the commitment**: the root is hit after the commitment with
probability at most `(Q + QV)/2^320`, for an opening phase of at most `Q` queries and a verifier
of at most `QV`. -/
theorem prEvent_rootHit_commitExperiment_le {γ α : Type} (A₁ : OracleComp PcsCalls γ)
    (A₂ : γ → OracleComp PcsCalls α) (V : α → OracleComp PcsCalls Bool) (root : γ → Digest320)
    (Q QV : ℕ) (hA₂ : ∀ c, IsTotalQueryBound (A₂ c) Q) (hV : ∀ a, IsTotalQueryBound (V a) QV) :
    Pr{let z ← commitExperiment A₁ A₂ V}[RootHit (root z.1.1) z.2.1 z.2.2] ≤
      ((Q + QV : ℕ) : ℝ≥0∞) / 2 ^ 320 := by
  rw [commitExperiment_eq]
  exact prEvent_rootHit_le A₁ _ root (Q + QV) fun c ↦
    isTotalQueryBound_bind (hA₂ c) fun a ↦ (isQueryBound_map_iff (V a) _ QV _ _).mpr (hV a)

end LeanPcs

end
