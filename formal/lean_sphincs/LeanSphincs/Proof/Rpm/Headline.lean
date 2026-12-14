module

public import LeanSphincs.Proof.Rpm.Security

@[expose] public section

/-! The claim in the random-permutation model, for a key `P`: `stronglyUnforgeableRpm_of` gives the form at the
adversary's own count, with bounds on every path (`StronglyUnforgeableOnPaths`), from the random-oracle
theorems (`SecurityBits`). The two profiles' theorems follow from it (`Proof/Rpm/Keys.lean`). -/

namespace leanSphincs

open OracleComp OracleSpec ENNReal leanSphincs.Model leanSphincs.Transfer

/-- `StronglyUnforgeableOnPaths` for the scheme over the permutation: an adversary that makes at most `q`
calls of `π` and `π⁻¹` and `signatureLimit` signing requests forges with probability at most
`(q + slack) · 2^-bits`. -/
def StronglyUnforgeableRpm (P : Params) (slack bits : ℕ) : Prop :=
  letI := P
  StronglyUnforgeableOnPaths Rpm.rpmScheme signatureLimit slack bits

open Rpm.Cost in
/-- `SecurityBits` at 143 bits with the constant `slack` gives `StronglyUnforgeableRpm` with the constant
`slack + 1`, for a key whose honest parties make at most `2^70` permutation calls. -/
theorem stronglyUnforgeableRpm_of (P : Params) {slack : ℕ} (h : SecurityBits P 143 slack)
    (hhonest : letI := P; keygenCost + signatureLimit * signCost + verifierCost ≤ 2 ^ 70) :
    StronglyUnforgeableRpm P (slack + 1) 143 :=
  letI := P
  Rpm.stronglyUnforgeable_of_ownBits h (by norm_num) (by norm_num) hhonest

end leanSphincs
