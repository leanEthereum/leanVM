module

public import LeanSphincs.Proof.Scheme.Bytes

@[expose] public section

/-! The one-oracle world of the proofs. The statement has two random oracles, Keccak-256 (`HashSpec`)
and SHAKE256 (`ShakeSpec`). The proofs work with the Keccak-256 oracle alone (`OracleWorld`) and a
fixed table of SHAKE256 answers (`ShakeTable`): a SHAKE256 call is one Keccak-256 query on the same
input, whose answer is not read, then the table's answer cut to the bytes that the call reads. -/

open OracleComp OracleSpec

namespace leanSphincs

variable [Params]

/-- Private uniform sampling and the Keccak-256 oracle. -/
abbrev OracleWorld := unifSpec + HashSpec

/-- A table of SHAKE256 answers. -/
class ShakeTable where
  fn : HashInput → ShakeOutput

/-- A SHAKE256 query in the one-oracle world: a Keccak-256 query on its input, then the table's answer. -/
def tableQuery [ShakeTable] (input : HashInput) : OracleComp HashSpec ShakeOutput := do
  let _ ← (liftM (HashSpec.query input) : OracleComp HashSpec HashOutput)
  pure (ShakeTable.fn input)

instance shakeTableQuery [ShakeTable] : HasQuery ShakeSpec (OracleComp HashSpec) where
  query := tableQuery

/-- A SHAKE256 call of the scheme in the one-oracle world: the prefix that it reads of the answer. -/
abbrev shakeTableCall [ShakeTable] : HasQuery ShakeCallSpec (OracleComp HashSpec) :=
  shakeCallOfOracle

theorem deriveSecrets_table [ShakeTable] (read : ShakeRead) (parameter : PublicParameter)
    (domain : KeygenDomain) (seed : MasterSeed) :
    (deriveSecrets read parameter domain seed : OracleComp HashSpec ShakeOutput) =
      shakePrefix read <$> tableQuery (keygenHashInput parameter domain seed) := rfl

end leanSphincs
