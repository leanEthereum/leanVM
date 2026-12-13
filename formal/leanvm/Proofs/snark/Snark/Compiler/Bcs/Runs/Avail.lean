/-
  Snark.Compiler.Bcs.Runs.Avail

  The seed the straight-line extractor of a cut reads off the adversary's answers, and the state
  the verifier starts from.
-/

module

public import Snark.Compiler.Bcs.Runs.Statements
public import Snark.Rom.Chain

/-!
# The extractor's seed

The extractor of a cut (`cutExtractOn`) reads the seed and replays the cut on the answers of the
adversary's part of the log. Without failure, the seed's hash precedes its permutation
(`Seeding.seed_chain`), and the seed on a log is the seed on every longer log
(`Seeding.seed_run_append`). Whether the cut replays on the adversary's answers is the argument's
availability assumption (`Argument.CutAvailable`).
-/

namespace Snark

open Common.Parameters Common Common.Transcript Iop Snark.Rom
open Common.KeccakHash
open scoped ENNReal

@[expose] public section

/-! ## The seed -/

variable {X : Type} (σ : Seeding X)

theorem Seeding.toSeed_run_option (H : Bytes → Option Digest256) (F : KeccakState → Option KeccakState)
    (x : X) :
    (σ.toSeed x).run H F =
      (H (σ.ivPreimage x)).bind fun d ↦ F (seedInput d (σ.publicDigest x)) := by
  rcases hH : H (σ.ivPreimage x) with _ | d <;>
    simp [Seed.run, Seed.hsRun, Seeding.toSeed, hH, bind, pure]

theorem Seeding.seedOn_eq (H : Bytes → Option Digest256) (F : KeccakState → Option KeccakState)
    (x : X) : σ.seedOn H F x = (σ.toSeed x).run H F := by
  rw [σ.toSeed_run_option]
  rfl

/-- **The seed's chain**: without failure, the seed is the answer of a permutation entry `i₀`,
and a prefix of the log that does not give the seed ends at or before it. -/
theorem Seeding.seed_chain {Y : Type} {σs : Seeds Y} {ℓ : Log} (hf : ¬ Fail σs ℓ) {x : X}
    {seed : KeccakState} (h : (σ.toSeed x).run (lookH ℓ) (lookF ℓ) = some seed) :
    ∃ i₀, OutAt ℓ i₀ seed ∧
      ∀ m, (σ.toSeed x).run (lookH (ℓ.take m)) (lookF (ℓ.take m)) ≠ some seed → m ≤ i₀ := by
  rw [σ.toSeed_run_option] at h
  obtain ⟨d, hd, ht⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨e, he, hee, hen⟩ := (lookH_eq_some_iff ℓ _ d).mp hd
  obtain ⟨i₀, hi₀, hei, hin⟩ := (lookF_eq_some_iff ℓ _ seed).mp ht
  have hlt : e < i₀ := lt_of_laneDigest hf he hi₀ hee hei (laneDigest_seedInput d _)
  refine ⟨i₀, ⟨hi₀, _, hei⟩, fun m hm ↦ ?_⟩
  by_contra hmi
  apply hm
  rw [σ.toSeed_run_option, lookH_take_of_first he hee hen (by omega), Option.bind_some]
  exact (FirstAt.lookF_take ⟨hi₀, seed, hei, hin⟩ (by omega)).trans ht

/-- The seed on a log's answers is the seed on any longer log's. -/
theorem Seeding.seed_run_append {x : X} {ℓ' : Log} {seed : KeccakState}
    (h : (σ.toSeed x).run (lookH ℓ') (lookF ℓ') = some seed) (ℓ'' : Log) :
    (σ.toSeed x).run (lookH (ℓ' ++ ℓ'')) (lookF (ℓ' ++ ℓ'')) = some seed := by
  rw [σ.toSeed_run_option] at h ⊢
  obtain ⟨d, hd, ht⟩ := Option.bind_eq_some_iff.mp h
  rw [lookH_append_of_some hd, Option.bind_some, lookF_append_of_some ht]

/-- The state the verifier starts from on the proof `π`, at the seed. -/
abbrev startState (π : Proof) (seed : KeccakState) : VerifierProgramState :=
  ⟨⟨seed, [], none⟩, π, [], {}⟩

end
end Snark
