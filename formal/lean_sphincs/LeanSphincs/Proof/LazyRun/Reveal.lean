module

public import VCVio.OracleComp.QueryTracking.RandomOracle.EagerTable
public import LeanSphincs.Proof.Generic.Definitions
public import LeanSphincs.Proof.Scheme.Basic

@[expose] public section

/-! Reveal and guess experiments on independently sampled digest coordinates: the exposed
coordinates form a knowledge cache, and `completion` samples the others uniformly. -/

open OracleComp OracleSpec ENNReal
namespace leanSphincs.Security.HiddenReveal

variable [Params]
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 100000
attribute [local instance] Classical.propDecidable

variable {ι : Type} [Fintype ι]
noncomputable local instance : DecidableEq ι := Classical.decEq ι
noncomputable local instance tableSampleable : SampleableType (ι → Digest) := SampleableType.ofFintype _

abbrev Knowledge (ι : Type) := QueryCache (ι →ₒ Digest)

noncomputable def completion (known : Knowledge ι) : ProbComp (ι → Digest) :=
  tableExtending known <$> ($ᵗ (ι → Digest) : ProbComp (ι → Digest))

omit [Fintype ι] in
theorem completion_known (known : Knowledge ι) (coordinate : ι) (value : Digest)
    (hknown : known coordinate = some value) (table : ι → Digest) :
    tableExtending known table coordinate = value := by simp [tableExtending, hknown]

theorem completion_reveal {α : Type} (known : Knowledge ι) (coordinate : ι)
    (next : Digest → (ι → Digest) → ProbComp α) :
    (completion known >>= fun table => next (table coordinate) table) =ᵈ (do
        let (value, known') ← (randomOracle (spec := ι →ₒ Digest) coordinate).run known
        completion known' >>= next value) := by
  cases hc : known coordinate with
  | some value =>
      rw [QueryImpl.withCaching_run_some _ hc, pure_bind]
      simp only [completion, bind_map_left, completion_known known coordinate value hc, EvalDistEq.refl]
  | none =>
      rw [QueryImpl.withCaching_run_none _ hc]
      simp only [completion, bind_map_left]
      let continuation := fun table : ι → Digest =>
        next (tableExtending known table coordinate) (tableExtending known table)
      change ($ᵗ (ι → Digest)) >>= continuation =ᵈ _
      refine (((uniformSample_bind_update_evalDistEq (D := ι) (R := Digest) coordinate).bind_left
        continuation).symm).trans ?_
      simp only [bind_assoc, pure_bind]
      refine EvalDistEq.bind_right _ fun value => EvalDistEq.bind_right _ fun table => ?_
      have heq : tableExtending known (Function.update table coordinate value) =
          tableExtending (known.cacheQuery coordinate value) table := by
        rw [tableExtending_cacheQuery, tableExtending_update_of_none known table hc]
      simp only [continuation, heq, tableExtending, hc, Function.update_self, Option.getD_none,
        EvalDistEq.refl]

/-- A guessed value at an unexposed coordinate is right with probability `2^-digestBits`. -/
theorem completion_guess (known : Knowledge ι) (coordinate : ι) (value : Digest)
    (hunknown : known coordinate = none) :
    Pr{let table ← completion known}[table coordinate = value] = 1 / (2 : ℝ≥0∞) ^ digestBits := by
  rw [completion, prEvent_map]
  change Pr{let table ← ($ᵗ (ι → Digest) : ProbComp (ι → Digest))}[(known coordinate).getD (table coordinate) = value] = _
  simp only [hunknown, Option.getD_none]
  have h := uniformSample_bind_update_evalDistEq (D := ι) (R := Digest) coordinate
  have hmap := EvalDistEq.map h (fun table : ι → Digest => table coordinate)
  simp only [map_bind, map_pure, Function.update_self] at hmap
  have hdist : ((fun table : ι → Digest => table coordinate) <$> ($ᵗ (ι → Digest))) =ᵈ ($ᵗ Digest : ProbComp Digest) := by
    refine hmap.symm.trans ?_
    refine (EvalDistEq.bind_right _ fun u =>
      OracleComp.EvalDistEq.bind_const ($ᵗ (ι → Digest)) (pure u)).trans ?_
    rw [bind_pure]
  have h2 := hdist.prEvent_eq (· = value)
  simp only [prEvent_map] at h2
  rw [h2, SampleableType.prEvent_uniformSample_eq_singleton]
  rw [show Fintype.card Digest = 2 ^ digestBits by simp [digestBits], Nat.cast_pow, Nat.cast_ofNat]
  simp only [one_div]

end leanSphincs.Security.HiddenReveal
