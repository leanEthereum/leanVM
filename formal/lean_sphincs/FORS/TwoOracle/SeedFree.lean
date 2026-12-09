module

public import FORS.ScanSigner.Scan

@[expose] public section

/-! **A seed-free reduction.** A probability `p` is reduced to the seed-free game at the count `Q`
when every bound on the seed-free capped win of the internalized memoizing adversaries at `Q`, plus
`2 Q / 2^256` for naming a secret, bounds `p` (`SeedFreeReduction`). The certificate closings take
this in place of a forgery advantage; `forgeAdvantage_le_seedFree` gives it for the one-hash game
(`seedFreeReduction_forgeAdvantage`). -/

open OracleComp OracleSpec ENNReal

namespace FORS.Security.AdvCount

variable [Params]

open Internalize Reduce

/-- `p` is at most every bound on the seed-free capped win at the count `Q` of the internalized
memoizing adversaries, for every table of walk steps, plus `2 Q / 2^256`. -/
def SeedFreeReduction (p : ℝ≥0∞) (Q : ℕ) : Prop :=
  ∀ B : ℝ≥0∞, (∀ (adversary : Adversary) (steps : Message → Randomness),
    Pr{let z ← seedFreeExperiment (internalize (Memo.memoAdv adversary)) Q steps}[Win z] ≤ B) →
    p ≤ B + 2 * ((Q : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 256)

/-- The forgery advantage of an adversary making at most `q` hash calls of its own, against a
verifier making at most `V`, reduces to the seed-free game at `keygenHashCost + q + V`. -/
theorem seedFreeReduction_forgeAdvantage (adversary : Adversary) (q V : ℕ)
    (hq : ∀ pk, (adversary.main pk).IsQueryBoundP AdvHash q)
    (hV : ∀ pk message signature,
      (Concrete.verify pk message signature : OracleComp HashSpec Bool).IsQueryBoundP (fun _ => True) V) :
    SeedFreeReduction (forgeAdvantage adversary) (Prefix.keygenHashCost + q + V) :=
  fun B hB => forgeAdvantage_le_seedFree adversary q V hq hV B (hB adversary)

end FORS.Security.AdvCount
