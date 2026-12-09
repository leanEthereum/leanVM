module

public import LeanXmss.Scheme
public import VCVio.OracleComp.QueryTracking.WriterCost
public import Statement.LeanXmss
public import Common.WithHash
public import Common.TwoHash.Signature

/-!
# leanXMSS security statement

Strong unforgeability under chosen-message attacks (SUF-CMA) in the classical random-oracle model,
with a 143-bit target, for the scheme with its two hashes (`RandomPermutationModel.schemeWithHash`):
Keccak-256 and SHAKE256 are two independent random oracles (`Common.TwoHash.romExperiment`), a
SHAKE256 call reading a prefix of its input's long answer (`cut`). The adversary picks each request's
leaf index and may not reuse one: the scheme is stateful.
-/

open OracleComp OracleSpec ENNReal

namespace LeanXmss

open HashSig

@[expose] public section

/-- What a SHAKE256 call of a reading keeps of its input's long answer: the bytes it reads. -/
def cut (read : ShakeRead) (output : ShakeOutput) : ShakeOutput :=
  shakeOutputOf read (output.toList.take read.bytes)

namespace Security

/-- The game's oracles: private coins, Keccak-256 and SHAKE256. -/
abbrev OracleWorld2 := Common.TwoHash.World HashOutput ShakeOutput

/-- A probabilistic adaptive adversary with private randomness and access to both hashes and
signing. -/
structure Adversary where
  main : PublicKeyFields → OracleComp (OracleWorld2 + SigningOracleSpecFields) ForgeryFields

/-- The game from an empty cache of both oracles, its success and every hash call of either. -/
noncomputable def experiment (adversary : Adversary) : ProbComp (Bool × Nat) :=
  Common.TwoHash.romExperiment cut RandomPermutationModel.schemeWithHash adversary.main

/-- The probability of a successful forgery. -/
noncomputable def forgeAdvantage (adversary : Adversary) : ℝ≥0∞ :=
  Pr{let result ← experiment adversary}[result.1 = true]

/-- Every execution uses at most `q` hash calls, including key generation, signing and verification. -/
def HasHashQueryBound (adversary : Adversary) (q : Nat) : Prop :=
  ∀ result ∈ support (experiment adversary), result.2 ≤ q

/-- The adversary's own hash calls, of either hash: at most `q` on every path. The signing oracle's
calls, key generation's and the final verification's are not the adversary's. -/
def AdversaryHashQueryBound (adversary : Adversary) (q : Nat) : Prop :=
  ∀ pk, IsQueryBoundP (adversary.main pk) (fun input => input matches .inl (.inr _)) q

/-- At most `s` signing requests on every path. -/
def SigningRequestBound (adversary : Adversary) (s : Nat) : Prop :=
  ∀ pk, IsQueryBoundP (adversary.main pk) (fun input => input matches .inr _) s

end Security

end

end LeanXmss
