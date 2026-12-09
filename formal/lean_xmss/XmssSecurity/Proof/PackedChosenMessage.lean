module

public import XmssSecurity.Proof.PackedAdaptiveDigest

/-!
# Matching digests for a message chosen after hash queries

A caller runs against the shared random oracle and then chooses a message using its answers.
Summing the signer's matching probability over starting randomizers at that message costs at
most the reserve over the possible messages, plus the fresh matches against the final cache.
-/

public section
namespace XmssSecurity.Bridge.PackedSelection
open LeanXmss (randomizerAttemptLimit)
open OracleSpec OracleComp randomOracle.Partners
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Probability that signing selects an accepted digest with a matching digest at a distinct
input under the same header, starting from the indicated cache. -/
noncomputable def selectedMatchProbability (p root : PublicParameter) (k : LeafIndex)
    (m : Message) (base : Randomness) (c : QueryCache HashSpec) : ℝ≥0∞ :=
  Pr{let z ← (simulateQ randomOracle (packedSelection p root k m base randomizerAttemptLimit 0)).run c}[
        ∃ r digits, z.1 = some (r,digits) ∧ Partner header label z.2 (Concrete.encodingHashInput p root k m r)]

private theorem chosen_le (p root : PublicParameter) (k : LeafIndex) (m : Message)
    (messages : Finset Message) (hm : m ∈ messages) (c : QueryCache HashSpec)
    (finite : (acceptedAddresses (leafHeader p root k) c).Finite) :
    let rate := Pr{let y ← $ᵗ HashOutput}[y ∈ accepted]
    rate * ∑ base, selectedMatchProbability p root k m base c ≤
      rate * matchedWeight p root k (messages ×ˢ Finset.univ) c +
        (Fintype.card Randomness : ℝ≥0∞) * ((1/2^144) * (acceptedAddresses (leafHeader p root k) c).ncard) := by
  classical
  intro rate
  have cover (base : Randomness) b (same : header b = header (Concrete.encodingHashInput p root k m base))
      w (found : c b = some w) d (valid : label w = some d) : b ∈ finite.toFinset :=
    finite.mem_toFinset.mpr ⟨same.trans (header_input ..), w, found, (label_spec valid).1⟩
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum (fun base _ ↦ selected_match_le p root k m base c finite.toFinset (cover base))).trans
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
    ← Set.ncard_eq_toFinset_card _ finite]
  apply add_le_add_left
  apply mul_le_mul_right
  unfold matchedWeight
  rw [Finset.sum_product]
  let f (x : Message) := ∑ b : Randomness,
    partneredMass header label accepted (Concrete.encodingHashInput p root k x) (schedule b randomizerAttemptLimit 0) c
  change f m ≤ ∑ x ∈ messages, f x
  exact Finset.single_le_sum (f := f) (fun _ _ ↦ bot_le) hm

/-- For an adaptive choice of message from a fixed set, this is the sum over all starting
randomizers of the conditional matching probability, weighted by the acceptance rate. -/
theorem adaptive_chosen_match_le {α : Type} (p root : PublicParameter) (k : LeafIndex)
    (messages : Finset Message) (choose : α → Message) (within : ∀ x, choose x ∈ messages)
    (caller : OracleComp Common.SufCma.World α) (c : QueryCache HashSpec)
    (finite : (acceptedAddresses (leafHeader p root k) c).Finite) :
    let run := (simulateQ (unifFwdImpl HashSpec +
      (randomOracle : QueryImpl HashSpec (StateT (QueryCache HashSpec) ProbComp))) caller).run c
    let rate := Pr{let y ← $ᵗ HashOutput}[y ∈ accepted]
    let family := messages ×ˢ (Finset.univ : Finset Randomness)
    let reserve := fun st ↦ (1/2^144 : ℝ≥0∞) *
      ((acceptedAddresses (leafHeader p root k) st).ncard * cachedWeight p root k family st)
    let fresh := fun st ↦ (Fintype.card Randomness : ℝ≥0∞) *
      ((1/2^144) * (acceptedAddresses (leafHeader p root k) st).ncard)
    (∑' z, Pr{let u ← run}[u = z] * (rate * ∑ base, selectedMatchProbability p root k (choose z.1) base z.2)) +
        reserve c ≤
      rate * matchedWeight p root k family c +
        ∑' z, Pr{let u ← run}[u = z] * (reserve z.2 + fresh z.2) := by
  classical
  intro run rate family reserve fresh
  let mass := fun z : α × QueryCache HashSpec ↦ Pr{let u ← run}[u = z]
  let value := fun st ↦ rate * matchedWeight p root k family st
  have bound : ∀ z : α × QueryCache HashSpec,
      mass z * (rate * ∑ base, selectedMatchProbability p root k (choose z.1) base z.2) ≤
        mass z * (value z.2 + fresh z.2) := by
    intro z
    by_cases hz : z ∈ support run
    · exact mul_le_mul_right (chosen_le p root k _ messages (within _) z.2 (finite_after _ _ _ finite z hz)) _
    · have h : mass z = 0 := prEvent_eq_zero_of_not_mem_support run hz
      simp only [h, zero_mul, le_refl]
  have comp := adaptive_match_le p root k family caller c finite
  change (∑' z, mass z * value z.2) + reserve c ≤ value c + ∑' z, mass z * reserve z.2 at comp
  refine (add_le_add_left (tsum_le_tsum bound) _).trans ?_
  change (∑' z, mass z * (value z.2 + fresh z.2)) + reserve c ≤
    value c + ∑' z, mass z * (reserve z.2 + fresh z.2)
  simp only [mul_add, tsum_add]
  calc
    _ = ((∑' z, mass z * value z.2) + reserve c) + ∑' z, mass z * fresh z.2 := by ac_rfl
    _ ≤ _ := by simpa only [add_assoc] using add_le_add_left comp (∑' z, mass z * fresh z.2)

end XmssSecurity.Bridge.PackedSelection
end
