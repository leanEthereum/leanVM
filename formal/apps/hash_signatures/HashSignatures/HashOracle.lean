module

public import Common.HashOracle
public import HashSignatures.WithHash

@[expose] public section

/-!
# The SUF-CMA game with a Keccak-256 oracle

The SUF-CMA game of a hash-query scheme (`SufCma.SchemeWithHash`) in the model with a Keccak-256 oracle
(`KSpecH`, `Common.HashOracle`): the hash answered by the oracle (`SufCma.hashKH`), the game and its
experiment (`SufCma.rpmGameH`, `SufCma.rpmExperimentH`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace Common

open Common Common.KeccakHash

namespace SufCma

variable {Seed PK SK Req Resp F : Type}

/-- The hash as the Keccak-256 oracle (`digestBytesEquivBitVec`). -/
def hashKH : QueryImpl SchemeHashSpec (OracleComp KSpecH) :=
  fun m ↦ digestBytesEquivBitVec <$> (liftM (KSpecH.query (.inr (.inl m))) : OracleComp KSpecH
      DigestBytes)

/-- The signing oracle with the hash oracle. -/
def signingOracleKH (S : SchemeWithHash Seed PK SK Req Resp F) (sk : SK) :
    QueryImpl (Req →ₒ Resp) (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecH)) :=
  QueryImpl.withLogging fun r ↦ simulateQ hashKH (S.sign sk r)

/-- The RPM game with the hash oracle: an adversary that also queries Keccak-256. -/
noncomputable def rpmGameH (S : SchemeWithHash Seed PK SK Req Resp F)
    (main : PK → OracleComp (KSpecH + (Req →ₒ Resp)) F) : OracleComp KSpecH Bool := do
  let seed ← liftM S.sample
  let (pk, sk) ← simulateQ hashKH (S.keygen seed)
  let ((forgery, log) : F × QueryLog (Req →ₒ Resp)) ←
    (simulateQ (QueryImpl.ofLift KSpecH (WriterT (QueryLog (Req →ₒ Resp)) (OracleComp KSpecH)) +
      signingOracleKH S sk) (main pk)).run
  let verified ← simulateQ hashKH (S.verify pk forgery)
  return S.win log forgery && verified

/-- The RPM experiment with the hash oracle. -/
noncomputable def rpmExperimentH (S : SchemeWithHash Seed PK SK Req Resp F)
    (main : PK → OracleComp (KSpecH + (Req →ₒ Resp)) F) : ProbComp Bool :=
  runKH (rpmGameH S main)

end SufCma

end Common
