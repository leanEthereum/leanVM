module

public import XmssSecurity.SigningRequests
public import XmssSecurity.Proof.KeygenWork
public import XmssSecurity.Proof.FirstRequestSum
public import XmssSecurity.Proof.TableSelection
public import XmssSecurity.Proof.JointProbeBudget
public import XmssSecurity.Proof.RomWitness
public import XmssSecurity.Proof.CleanReplay
public import XmssSecurity.Proof.UnsignedBound
import all XmssSecurity.SigningRequests

/-!
# leanXMSS security through the independent-table ROM game

The byte-level permutation game has forgery probability at most
`(q+87)/2^143 + q/2^254` under a budget of `q` direct calls to either
direction of the permutation. Signing requests are unrestricted. With a
separate key-generation budget `s`, the bound is `(q+s)/2^143`.

The independent-table hash game charges each direct query at most two digest
units across three events: a concealed predecessor guess, a collision at a
structural address, and a same-leaf match against a signing digest. The
signer's first request at a leaf and later queries use the same cache. The
verifier consumes at most 173 joint units: two for the message digest,
up to 138 for chain steps, one for the leaf and 32 for the Merkle path.
-/

namespace LeanXmss.DerivationTable

/-- Either the sharper linear ROM estimate or this quadratic estimate suffices for the trusted
single-key statement. -/
public theorem endStatement_of_quadratic_rom
    (rom : ∀ q : Nat, q + 52 < 2^142 →
      RomEstimate q (((q : ℝ) + 103)/2^143 + (q : ℝ)^2/2^286)) :
    RandomPermutationModel.LeanXmssStronglyUnforgeable :=
  endStatement_of_shared (stronglyUnforgeable_of_quadratic_rom rom lifetime)

/-- A bound on the three observed witnesses of three units per direct adversary query and
206 fixed units, each of size `2^-144`, suffices for the shared 142-bit statement. -/
public theorem stronglyUnforgeable_of_witness_budget
    (estimate : ∀ q : Nat, q + 52 < 2^142 → ∀ a : HashAdversary,
      (∀ pk, Common.QueryCostAtMost (a pk) Common.SufCma.advHashCalls q) →
      (∀ pk, Common.QueryCostAtMost (a pk) Common.SufCma.requestCalls lifetime) →
      averageWitness a ≤ (3*(q : ℝ) + 206)/2^144) (requests : Nat) :
    Rpm.SufCma.StronglyUnforgeable RandomPermutationModel.sufCmaScheme requests 52 142 := by
  apply stronglyUnforgeable_of_romEstimate
  intro q small a direct signing
  refine (averageRomWin_le_witness a).trans ((estimate q small a direct signing).trans ?_)
  norm_num1
  linarith only [Nat.cast_nonneg (α := ℝ) q]

/-- The numerical premise remaining after paying for all hidden chain contacts.
The remaining budget allows two units per adversary call and one per verifier call. -/
public theorem stronglyUnforgeable_of_masked_budget
    (estimate : ∀ q : Nat, q + 52 < 2^142 → ∀ a : HashAdversary,
      (∀ pk, Common.QueryCostAtMost (a pk) Common.SufCma.advHashCalls q) →
      (∀ pk, Common.QueryCostAtMost (a pk) Common.SufCma.requestCalls lifetime) →
      ProgrammedChains.averageMaskedCleanWin a ≤ (2*(q : ℝ) + 103)/2^144) (requests : Nat) :
    Rpm.SufCma.StronglyUnforgeable RandomPermutationModel.sufCmaScheme requests 52 142 := by
  apply stronglyUnforgeable_of_romEstimate
  intro q small a direct signing
  have chain := ProgrammedChains.averageRomWin_le_masked_clean a q direct
  have rest := estimate q small a direct signing
  refine chain.trans ((add_le_add rest le_rfl).trans ?_)
  norm_num1
  linarith only [Nat.cast_nonneg (α := ℝ) q]

/-- Bounding structural collisions and same-leaf message matches on contact-free
transcripts implies the shared permutation statement for every signing budget. -/
public theorem stronglyUnforgeable_of_clean_witness_budget
    (estimate : ∀ q : Nat, q + 52 < 2^142 → ∀ a : HashAdversary,
      (∀ pk, Common.QueryCostAtMost (a pk) Common.SufCma.advHashCalls q) →
      (∀ pk, Common.QueryCostAtMost (a pk) Common.SufCma.requestCalls lifetime) →
      ProgrammedChains.averageCleanWitness a ≤ (2*(q : ℝ) + 103)/2^144) (requests : Nat) :
    Rpm.SufCma.StronglyUnforgeable RandomPermutationModel.sufCmaScheme requests 52 142 :=
  stronglyUnforgeable_of_masked_budget (fun q small a direct signing ↦
    (ProgrammedChains.averageMaskedCleanWin_le_cleanWitness a).trans (estimate q small a direct signing)) requests

/-- An expected budget for blind probes and the two contact-free witnesses yields
the sharp ROM coefficient. The two costs are measured on the same adversary. -/
public theorem romBound_of_expected_witness_budget (q c : Nat)
    (estimate : ∀ a : HashAdversary,
      (∀ pk, Common.QueryCostAtMost (a pk) Common.SufCma.advHashCalls q) →
      (∀ pk, Common.QueryCostAtMost (a pk) Common.SufCma.requestCalls lifetime) →
      ProgrammedChains.averageCleanWitness a + ProgrammedChains.averageProbeLoss a ≤
        (2 * (q : ℝ) + 2 * c)/2^144) : RomBound q c := by
  intro a hd hr
  refine (ProgrammedChains.averageRomWin_le_masked_expected a).trans ?_
  refine (add_le_add (ProgrammedChains.averageMaskedCleanWin_le_cleanWitness a) le_rfl).trans ?_
  exact (estimate a hd hr).trans_eq (by ring)

/-- Domain-specific budgets expose exactly how much room remains for a signed
partner. One non-message direct budget applies for each adaptive adversary.
A joint estimate in these units implies the sharp permutation bound at every
direct budget, with arbitrary signing requests. -/
public theorem forgery_probability_le_of_partner_budget (q c : Nat)
    (estimate : q < 2^143 → ∀ a : HashAdversary,
      (∀ pk, Common.QueryCostAtMost (a pk) Common.SufCma.advHashCalls q) →
      (∀ pk, Common.QueryCostAtMost (a pk) Common.SufCma.requestCalls lifetime) →
      ∃ n : Nat, (∀ pk, Common.QueryCostAtMost (a pk) (directFee pk.fields.parameter 0 1) n) ∧
        averageSignedPartner a + (n+102 : ℝ)/2^144 + ProgrammedChains.averageProbeLoss a ≤
          (2*(q : ℝ) + 2*c)/2^144)
    (a : MasterSeed.Adversary)
    (direct : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q) :
    Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame RandomPermutationModel.sufCmaScheme a)) (· = true) ≤
      ((q : Rat) + c + 1)/2^143 + q/2^254 := by
  apply forgery_probability_le_unrestricted_of_meanHashWin q c _ a direct
  intro small
  apply romBound_of_expected_witness_budget
  intro b hd hr
  obtain ⟨n,domains,total⟩ := estimate small b hd hr
  exact (add_le_add (averageCleanWitness_le_signed b n domains) le_rfl).trans total

private theorem include_keygen (q setup : Nat)
    (a : MasterSeed.Adversary)
    (bound : q < 2^143 → Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame RandomPermutationModel.sufCmaScheme a))
      (· = true) ≤ ((q : Rat) + 104)/2^143 + q/2^254)
    (setupBound : ∀ sk, (KeyGenerationAndSigning.keygen Rpm.queryPermutation sk).QueryCostAtMost
      Rpm.permutationCallCost setup) :
    Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame RandomPermutationModel.sufCmaScheme a)) (· = true) ≤
      ((q : Rat) + setup)/2^143 := by
  by_cases small : q < 2^143
  · apply (bound small).trans
    let sk : SecretKey := ⟨Vector.replicate 32 0⟩
    have hs := KeyGenerationAndSigning.keygen_permutation_budget_ge sk setup (setupBound sk)
    have lo : (8589934591 : Rat) ≤ setup := by
      exact_mod_cast (show 8589934591 ≤ setup from hs)
    have hi : (q : Rat) ≤ 2^143 := by exact_mod_cast small.le
    norm_num1 at lo hi ⊢
    linarith only [lo, hi]
  · apply (Rpm.PermutationProgramming.prob_le_one _ _).trans
    have hi : (2 : Rat)^143 ≤ q := by exact_mod_cast Nat.le_of_not_gt small
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [hi, Nat.cast_nonneg (α := Rat) setup]

/-- Charging full byte-key generation alongside direct adversary calls absorbs
the seed term and the additive slack of the ROM estimate at constant 103.
The two pathwise budgets bound the key generator and adversary separately. -/
public theorem forgery_probability_le_with_keygen (q setup : Nat)
    (rom : q < 2^143 → RomBound q 103) (a : MasterSeed.Adversary)
    (direct : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q)
    (setupBound : ∀ sk, (KeyGenerationAndSigning.keygen Rpm.queryPermutation sk).QueryCostAtMost
      Rpm.permutationCallCost setup) :
    Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame RandomPermutationModel.sufCmaScheme a)) (· = true) ≤
      ((q : Rat) + setup)/2^143 := by
  refine include_keygen q setup a ?_ setupBound
  intro _
  exact (forgery_probability_le_unrestricted_of_meanHashWin q 103 rom a direct).trans_eq (by push_cast; ring)

/-- With no signing queries, counting full key generation and the adversary’s direct
permutation calls gives one forgery unit of size `2^-143` per budgeted call. -/
public theorem forgery_probability_le_unsigned_with_keygen (q setup : Nat) (a : MasterSeed.Adversary)
    (direct : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.adversaryPermutationCost q)
    (unsigned : ∀ pk, (a pk).QueryCostAtMost Rpm.SufCma.signingRequestCost 0)
    (setupBound : ∀ sk, (KeyGenerationAndSigning.keygen Rpm.queryPermutation sk).QueryCostAtMost
      Rpm.permutationCallCost setup) :
    Rpm.Pr (Rpm.run (Rpm.SufCma.forgeryGame RandomPermutationModel.sufCmaScheme a)) (· = true) ≤
      ((q : Rat) + setup)/2^143 := by
  refine include_keygen q setup a ?_ setupBound
  intro _
  apply (forgery_probability_le_unsigned a q direct unsigned).trans
  norm_num1
  linarith

end LeanXmss.DerivationTable
