module

public import Functional.Prover.Prove

/-!
# leanVM: the verifier on a statement

A statement is a program and a public input. The verifier on it (`leanVmVerifier π`) and the honest
prover (`LeanVM.Prover.prove`, `Prover/Prove.lean`) are written over a permutation `π` in any monad:
with Keccak-f[1600] in `Id` they are the deployed ones. Their knowledge soundness and completeness
over a random permutation are `Security/LeanVm.lean`'s.
-/

@[expose] public section

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakHash

/-! ### The verifier on a statement -/

-- The bytecode the verifier reads (`bytecodeWords`) and the public input as it reads it
-- (`publicInputDigest`) are `LeanIsa.lean`'s, where the encoding is.

/-- **The leanVM verifier** over a permutation `π` in any monad `m`, Keccak-256 the sponge over
`π`: does `proof` show that `program` runs on `input`? -/
def leanVmVerifier {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (program : LeanIsaProgram) (input : PublicInput) (proof : Proof) : m Bool :=
  verifyWith π (bytecodeWords program) (publicInputDigest input) proof

abbrev ProgramAndInput : Type := LeanIsaProgram × PublicInput
end LeanVM

end
