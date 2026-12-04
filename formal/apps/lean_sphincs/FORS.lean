module

public import FORS.Certificates.H26
public import FORS.Certificates.ClosingAdv
public import FORS.Scheme.RandomOracle
public import FORS.Base.Poisson
public import FORS.SmallBudget.Contact.RevealRate
public import FORS.GraphView.Position
public import FORS.GraphView.Cost
public import FORS.ScanSigner.Scan
public import FORS.LazyRun.PreparedEncodings
public import FORS.Reduction.AdvProgBridgeH
public import FORS.LazyRun.HonestRead
public import FORS.LazyRun.ExposedUniform
public import FORS.SmallBudget.Linear.Step
public import FORS.LazyRun.FixedRun
public import FORS.LazyRun.PreparedRun
public import FORS.Classification.SignedReveals
public import FORS.CoverPotential.GenericWitness
public import FORS.SmallBudget.Linear.HonestSignerFrom
public import FORS.CoverBound.HTermOptionJ
public import FORS.SmallBudget.SampleEvents
public import FORS.SmallBudget.Closing
public import FORS.SmallBudget.ClosingH
public import FORS.SmallBudget.BridgeH
public import FORS.SmallBudget.Contact.Signing
public import FORS.SmallBudget.Linear.ForsSteps
public import FORS.LargeBudget.RouteH
public import FORS.LargeBudget.RouteStartH
public import FORS.Certificates.Build
public import FORS.Certificates.VerifyCost

-- FORS/Lifetimes.lean
section

@[expose] public section

/-! **Proof of the proved lifetime**: `ForsPotential.det_bitsF` applied to the configuration's
certificates (`Certificates/H26.lean`). `Main.lean` states it again, independently of this file, and
proves it with the theorem here. Small budgets use the linear potential, the one-coin cover potential
at baseline `ρ / 2^128` and the contact bound A4 of the FORS leaves; large budgets use the one-coin
covers at the survival-weighted baseline. -/

namespace FORS.Lifetimes

open Security ForsPotential ENNReal

/-- The deployed configuration. -/
abbrev h26Params : Params := .layered 26 3 8 24 10 1182000000

section Adversary

attribute [local instance] h26Params

/-- The verifier makes at most 879 hash calls. -/
theorem h26_verifyCalls : Concrete.verifyCalls = 879 := by decide

/-- **127 bits at the adversary's own count**, in the deployed configuration: an adversary making at
most `q` hash calls on every path forges with chance at most `(q + 265072) / 2^127`, where
`265072 = keygenHashCost + verifyCalls = 264193 + 879`. -/
theorem h26_layered_adversary (adversary : Security.Adversary) (q : ℕ)
    (hq : ∀ pk, (adversary.main pk).IsQueryBoundP Security.AdvCount.AdvHash q) :
    Security.forgeAdvantage adversary ≤ ((q : ℝ≥0∞) + ((265072 : ℕ) : ℝ≥0∞)) / ((2 ^ 127 : ℕ) : ℝ≥0∞) :=
  det_bitsF (by decide) 26 26 24 10 264193 1182000000
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 512487451133699472151040029945233408
    H0.rho_h26_b26 H0.tab_h26_b26 H0.small_h26_b26 H0.near_h26_b26 H0.tab_h26_b26_ok H0.rate_h26_b26_ok H0.small_h26_b26_ok
    H0.near_h26_b26_ok H0.check_h26_b26_ok [H0.cover_h26_b26_0] H0.covers_h26_L_ok 879
    (fun pk message signature => h26_verifyCalls ▸ Concrete.verify_calls pk message signature) adversary q hq

end Adversary

end FORS.Lifetimes
end

end

-- FORS/Main.lean
section

@[expose] public section

/-!
# leanSPHINCS: the security theorem

`h26_layered` is the theorem of this library. Its proof lives in `FORS.lean`, from the
certificates of `Certificates/H26.lean`; here it is a single reference, so a statement below that is
not exactly the one proved does not typecheck.

**What is proved.** `Secure127 P slack` (below) for the scheme with parameters `P`: in the SUF-CMA
game (`Statement.lean`), the secret key is a uniform 32-byte `SK.seed`, from which key generation
derives `PK.seed`, `SK.prf` and every secret, and the adversary gets the public key, the hash (a
random oracle) and a signing oracle that it may ask for at most `N` signatures (the signature limit of
`P`); it wins if it outputs a message and a signature that verify, other than a pair the signing
oracle answered. If the adversary itself makes at most `q` hash queries on every path
(`AdvCount.AdvHash`: key generation's, the signer's and the final verification's are not charged), it
wins with probability at most `(q + slack) / 2^127`; for the deployed parameters `slack = 265072`, key
generation's 264193 hash calls and verification's 879.

**The parameters** (`Scheme.lean`): `.layered (h := 26) (d := 3) (ℓ := 8) (k := 24) (a := 10)
(N := 1_182_000_000)`, an index of 26 bits, a hypertree of three layers, the two lower ones of height 8
and the top one of height 10, and FORS of 24 trees of height 10, up to 1,182,000,000 signatures.

**The hash** is not a parameter: the random oracle stands for Keccak-256. Its size and verification
cost are in `FORS/GraphView/Position.lean`.
-/

namespace FORS

open Security ENNReal

/-- **The claim**, for the scheme with parameters `P`: every adversary that itself makes at most `q`
hash queries on every path forges with probability at most `(q + slack) / 2^127`. -/
def Secure127 (P : Params) (slack : ℕ) : Prop :=
  letI := P
  ∀ (adversary : Adversary) (q : ℕ), (∀ pk, (adversary.main pk).IsQueryBoundP AdvCount.AdvHash q) →
    forgeAdvantage adversary ≤ ((q : ℝ≥0∞) + (slack : ℝ≥0∞)) / ((2 ^ 127 : ℕ) : ℝ≥0∞)

/-- Layered key, 10 + 8 + 8: 1,182,000,000 signatures, at the adversary's own count. -/
theorem h26_layered :
    Secure127 (.layered (h := 26) (d := 3) (ℓ := 8) (k := 24) (a := 10) (N := 1_182_000_000)) 265072 :=
  fun adversary q hq => Lifetimes.h26_layered_adversary adversary q hq

end FORS
end

end

-- FORS.lean
section

@[expose] public section
end

end
