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
public import FORS.TwoOracle.SeedFree
public import FORS.TwoOracle.Main

/-!
# FORS

In parts:

* Lifetimes
* leanSPHINCS: the security theorem
-/

/-! ## Lifetimes -/
@[expose] public section

/-! **Proof of the proved lifetime**: `ForsPotential.det_bitsF` applied to the configuration's
certificates (`Certificates/H26.lean`). `Main.lean` states it again, independently of this file, and
proves it with the theorem here. Small budgets use the linear potential, the one-coin cover potential
at baseline `ρ / 2^144` and the contact bound A4 of the FORS leaves; large budgets use the one-coin
covers at the survival-weighted baseline. -/

namespace FORS.Lifetimes

open Security ForsPotential ENNReal

/-- The deployed configuration. -/
abbrev h26Params : Params := .layered 26 3 8 28 10 1182000000

section Adversary

attribute [local instance] h26Params

/-- The verifier makes at most 995 hash calls. -/
theorem h26_verifyCalls : Concrete.verifyCalls = 995 := by decide

/-- **143 bits at the adversary's own count**, in the deployed configuration: an adversary making at
most `q` hash calls on every path forges with chance at most `(q + 297956) / 2^143`, where
`297956 = keygenHashCost + verifyCalls = 296961 + 995`. -/
theorem h26_layered_adversary (adversary : Security.Adversary) (q : ℕ)
    (hq : ∀ pk, (adversary.main pk).IsQueryBoundP Security.AdvCount.AdvHash q) :
    Security.forgeAdvantage adversary ≤ ((q : ℝ≥0∞) + ((297956 : ℕ) : ℝ≥0∞)) / ((2 ^ 143 : ℕ) : ℝ≥0∞) :=
  det_bitsF (by decide) 26 26 28 10 296961 1182000000
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    33586377597498128606890559402490816626688
    H0.rho_h26_L H0.tab_h26_L H0.small_h26_L H0.near_h26_L H0.tab_h26_L_ok H0.rate_h26_L_ok H0.small_h26_L_ok
    H0.near_h26_L_ok H0.check_h26_L_ok [H0.cover_h26_L_0] H0.covers_h26_L_ok 995 _ q (prEvent_le_one _)
    (AdvCount.seedFreeReduction_forgeAdvantage adversary q 995 hq
      (fun pk message signature => h26_verifyCalls ▸ Concrete.verify_calls pk message signature))

/-- **The crate with SHAKE256 secrets, 143 bits at the adversary's own count**, in the deployed
configuration: in the random-oracle model with Keccak-256 and SHAKE256, an adversary making at most
`q` calls of either hash forges `Crate2.scheme` with chance at most `(q + 297956) / 2^143`. -/
theorem _root_.FORS.Crate2.romBoundAdv :
    Common.TwoHash.RomBoundAdv Crate2.xofCut Crate2.scheme 143 297956 signatureLimit :=
  fun q main hq _ => det_bitsF (by decide) 26 26 28 10 296961 1182000000
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    33586377597498128606890559402490816626688
    H0.rho_h26_L H0.tab_h26_L H0.small_h26_L H0.near_h26_L H0.tab_h26_L_ok H0.rate_h26_L_ok H0.small_h26_L_ok
    H0.near_h26_L_ok H0.check_h26_L_ok [H0.cover_h26_L_0] H0.covers_h26_L_ok 995 _ q (prEvent_le_one _)
    (TwoOracle.seedFreeReduction_crate2 main q 995 hq
      (fun pk message signature => h26_verifyCalls ▸ Concrete.verify_calls pk message signature))

end Adversary

end FORS.Lifetimes
end

@[expose] public section

/-!
## leanSPHINCS: the security theorem

`h26_layered` is the theorem of this library. Its proof lives in `FORS.lean`, from the
certificates of `Certificates/H26.lean`; here it is a single reference, so a statement below that is
not exactly the one proved does not typecheck.

**What is proved.** `Secure143 P slack` (below) for the scheme with parameters `P`: in the SUF-CMA
game (`Statement.lean`), the secret key is a uniform 32-byte `SK.seed`, from which key generation
derives `PK.seed`, `SK.prf` and every secret, and the adversary gets the public key, the hash (a
random oracle) and a signing oracle that it may ask for at most `N` signatures (the signature limit of
`P`); it wins if it outputs a message and a signature that verify, other than a pair the signing
oracle answered. If the adversary itself makes at most `q` hash queries on every path
(`AdvCount.AdvHash`: key generation's, the signer's and the final verification's are not charged), it
wins with probability at most `(q + slack) / 2^143`; for the deployed parameters `slack = 297956`, key
generation's 296961 hash calls and verification's 995.

**The parameters** (`Scheme.lean`): `.layered (h := 26) (d := 3) (ℓ := 8) (k := 28) (a := 10)
(N := 1_182_000_000)`, an index of 26 bits, a hypertree of three layers, the two lower ones of height 8
and the top one of height 10, and FORS of 28 trees of height 10, up to 1,182,000,000 signatures; every
hash value has 18 bytes, and WOTS+C has 72 chains of length 4 and target sum 142.

**The hash** is not a parameter: the random oracle stands for Keccak-256. Its size and verification
cost are in `Position.lean`.
-/

namespace FORS

open Security ENNReal

/-- **The claim**, for the scheme with parameters `P`: every adversary that itself makes at most `q`
hash queries on every path forges with probability at most `(q + slack) / 2^143`. -/
def Secure143 (P : Params) (slack : ℕ) : Prop :=
  letI := P
  ∀ (adversary : Adversary) (q : ℕ), (∀ pk, (adversary.main pk).IsQueryBoundP AdvCount.AdvHash q) →
    forgeAdvantage adversary ≤ ((q : ℝ≥0∞) + (slack : ℝ≥0∞)) / ((2 ^ 143 : ℕ) : ℝ≥0∞)

/-- Layered key, 10 + 8 + 8: 1,182,000,000 signatures, at the adversary's own count. -/
theorem h26_layered :
    Secure143 (.layered (h := 26) (d := 3) (ℓ := 8) (k := 28) (a := 10) (N := 1_182_000_000)) 297956 :=
  fun adversary q hq => Lifetimes.h26_layered_adversary adversary q hq

end FORS
end
