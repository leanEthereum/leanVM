module

public import LeanSphincs.Proof.Scheme.Domains

@[expose] public section

/-! Derivation inputs and the seed they name. An input names at most one seed, so it names a uniform
seed with probability at most `2^-256`. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.SeedGuess

variable [Params]

attribute [local instance] Classical.propDecidable
set_option maxRecDepth 10000

/-- The input is a derivation input naming the seed: `P ‖ ADRS ‖ S`, or the key derivation `T ‖ ADRS ‖ S`. -/
def SeedHit (input : HashInput) (seed : MasterSeed) : Prop :=
  ∃ parameter domain, keygenHashInput parameter domain seed = input

theorem seedHit_unique {input : HashInput} {seed seed' : MasterSeed}
    (h : SeedHit input seed) (h' : SeedHit input seed') : seed = seed' := by
  obtain ⟨parameter, domain, heq⟩ := h
  obtain ⟨parameter', domain', heq'⟩ := h'
  exact (keygenInput_injective (heq.trans heq'.symm)).2.2

/-- The seed that a derivation input names; `none` for any other input. -/
noncomputable def parseSeed (input : HashInput) : Option MasterSeed :=
  if h : ∃ seed, SeedHit input seed then some (Classical.choose h) else none

theorem parseSeed_eq_some_iff (input : HashInput) (seed : MasterSeed) :
    parseSeed input = some seed ↔ SeedHit input seed := by
  classical
  unfold parseSeed
  split
  next h =>
    constructor
    · intro heq
      cases Option.some.inj heq
      exact Classical.choose_spec h
    · intro hseed
      exact congrArg some (seedHit_unique (Classical.choose_spec h) hseed)
  next h =>
    constructor
    · simp
    · intro hseed
      exact False.elim (h ⟨seed, hseed⟩)

/-- A fixed input names a uniform seed with probability at most `2^-256`. -/
theorem seedHit_probability_le (input : HashInput) :
    Pr{let x ← sampleMasterSeed}[(SeedHit input) x] ≤ 1 / (2 : ℝ≥0∞) ^ 256 := by
  classical
  let := SampleableType.ofFintype MasterSeed
  rw [show sampleMasterSeed = ($ᵗ MasterSeed : ProbComp MasterSeed) from rfl,
    SampleableType.prEvent_uniformSample]
  have hcard : (Finset.univ.filter (SeedHit input)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro seed hseed seed' hseed'
    exact seedHit_unique (Finset.mem_filter.mp hseed).2 (Finset.mem_filter.mp hseed').2
  rw [show Fintype.card MasterSeed = 2 ^ 256 by simp, Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.div_le_div_right (by exact_mod_cast hcard) _

end leanSphincs.Security.SeedGuess
