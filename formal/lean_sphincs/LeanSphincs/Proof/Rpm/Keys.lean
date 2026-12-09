module

public import LeanSphincs.Proof.Rpm.Headline
public import LeanSphincs.Proof.Rom.Security

@[expose] public section

/-! The security of the two keys (`Proof/Scheme/Basic.lean`) over the permutation, in the proofs' form of the
scheme (`Proof/Generic/Definitions.lean`); `Proof/Spec/Main.lean` carries it to `Scheme/Spec.lean`. -/

namespace leanSphincs

open OracleComp OracleSpec ENNReal Model

/-- The proofs' scheme with the standard users' key has 143 bits of security, with the slack 815,
below the 829 permutation calls of a verification. -/
theorem Rpm.standardUsers :
    letI := standardUsersKey
    StronglyUnforgeableOnPaths Rpm.rpmScheme signatureLimit 815 143 :=
  stronglyUnforgeableRpm_of standardUsersKey standardUsers_rom (by decide +kernel)

/-- The proofs' scheme with the automated users' key has 143 bits of security, with the same slack. -/
theorem Rpm.automatedUsers :
    letI := automatedUsersKey
    StronglyUnforgeableOnPaths Rpm.rpmScheme signatureLimit 815 143 :=
  stronglyUnforgeableRpm_of automatedUsersKey automatedUsers_rom (by decide +kernel)

end leanSphincs
