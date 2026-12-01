/-
  Zkvm.EndToEnd.LeanVMSound

  The deployed leanVM verifier: `verifier` with Keccak-256 and Keccak-f[1600].
-/

module

public import Zkvm.FiatShamir.WithHash
public import Zkvm.EndToEnd.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.OracleComp.QueryTracking.QueryBound.Basic

/-!
# The deployed verifier

The verifier is leanVM's (`crates/verifier`), its Fiat-Shamir sponge a duplex sponge over
Keccak-f[1600] and its Merkle hash Keccak-256 (`verify`). That `verifier` is the Rust verifier is
test evidence, not proof. Knowledge soundness and completeness are instances of the generic
Fiat-Shamir theorems (`Zkvm/EndToEnd/Instance.lean`, `Zkvm/Prover/Complete.lean`).
-/

namespace LeanVM

open LeanVM.Semantics LeanVM.Protocol.Compile Iop LeanVM.Protocol.KeccakHash

@[expose] public section

/-- **The deployed verifier**: `verifier` with Keccak-256 and Keccak-f[1600] (moved here from
`Zkvm/Statement/LeanVm.lean`; no end statement names it). -/
def verify (prog : LeanIsaProgram) (input : PublicInput) (proof : Proof) : Bool :=
  Id.run (verifierWithHash (m := Id) keccak256 keccakF1600 prog input proof)

end
end LeanVM
