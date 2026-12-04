module

public import Zkvm.Statement.Verifier.Lib
public import Zkvm.Statement.Encoding
public import Zkvm.Statement.CostMachine

/-!
# leanVM as a Fiat-Shamir argument

leanVM is a Fiat-Shamir argument (`leanVmArgument`), an instance of the generic one (`Snark.Argument`, `snark/Snark/Statement/Compiler/Snark.lean`): a statement is a program and a public input (`ProgramAndInput`, `CostMachine.lean`), the sponge is seeded from the version tag, the bytecode and the public input (`leanVmSeeding`), and the verifier program is leanVM's (`leanVmVerifierProgram`). The verifier (`leanVmVerifier π`) is the argument's (`Snark.Argument.verifier`), over a permutation `π` in any monad: in the model `π` is `Common.queryPermutation`, and with Keccak-f[1600] in `Id` it is the deployed one. The bytecode the verifier reads (`bytecodeWords`) and the public input as it reads it (`publicInputDigest`) are `Encoding.lean`'s.
-/

@[expose] public section

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol Iop Snark Common
  Common.Parameters
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier Common.KeccakHash

/-- **The seeding of leanVM's sponge**: the IV's preimage is the version tag then the bytecode's
words as bytes, the public digest the public input's. -/
def leanVmSeeding : Seeding ProgramAndInput where
  ivPreimage x := versionTag ++ (bytecodeWords x.1).flatMap K.toBytes
  publicDigest x := publicInputDigest x.2

/-- **leanVM as a Fiat-Shamir argument**: its statements, its seeding, and leanVM's verifier
program of the statement's bytecode and public digest. -/
def leanVmArgument : Argument where
  Statement := ProgramAndInput
  seeding := leanVmSeeding
  program x := leanVmVerifierProgram (bytecodeWords x.1) (publicInputDigest x.2)

/-- **The leanVM verifier** over a permutation `π` in any monad `m`, Keccak-256 the sponge over
`π`: does `proof` show that `program` runs on `input`? The argument's verifier: the sponge seeded
from the statement, then the verifier program run on the proof. -/
def leanVmVerifier {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (program : LeanIsaProgram) (input : PublicInput) (proof : Proof) : m Bool :=
  leanVmArgument.verifier π (program, input) proof

end LeanVM

end
