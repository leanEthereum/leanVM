module

public import Spec.Verifier.Lib

/-!
# leanVM: a statement and its verifier

A statement (a program and a public input), the verifier on it (`leanVmVerifier π`), written over a
permutation `π` in any monad, and the number of cells the honest prover commits to
(`Execution.committedSize`). With Keccak-f[1600] in `Id` the verifier is the deployed one. It
imports the verifier alone, no `Spec/Prover/` module. Its knowledge soundness in the
random-permutation model is `Security/LeanVmSoundness.lean`'s, its completeness for the honest prover
(`LeanVM.Prover.prove`, `Spec/Prover/Prove.lean`) `Security/LeanVmCompleteness.lean`'s.
-/
@[expose] public section

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol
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

/-! ### The committed size -/

/-- **The committed size of an execution**: the number of cells the honest prover commits to, every
committed column at its table's height, the least power of two holding the table's rows (`1` for no
row), and at least `2^9` for the `KECCAK` table (`tableLogFloors`, `Verifier/Layout.lean`). The
memory has four columns of `2^κ` rows (its three limbs and its final counts), and the bytecode's
counts one of `2^logSize` rows (`columnKappas`). Each opcode has a table of one row per instruction
of that opcode the execution executes (`Execution.opcodeCount`), with `15, 15, 8, 15, 14, 33`
committed columns for `XOR`, `MUL_NATIVE`, `SET_CONSTANT`, `DEREF`, `JUMP`, `KECCAK` (of the
`KECCAK` table's `128` columns, the `25` input lanes and `14` more ride `q_keccak`'s slots and the
`35` output words and `21` input words are not committed); and `q_keccak` has `2^6` rows per row
of the `KECCAK` table. -/
noncomputable def Semantics.Execution.committedSize {program : LeanIsaProgram}
    (execution : Execution program) : Nat :=
  let height (op : Opcode) : Nat := 2 ^ log2Ceil (execution.opcodeCount op)
  let keccakHeight : Nat := 2 ^ max (log2Ceil (execution.opcodeCount .keccak)) 9
  4 * 2 ^ execution.logMemorySize + 2 ^ program.logSize +
    15 * height .xor + 15 * height .mulNative + 8 * height .setConstant + 15 * height .deref +
    14 * height .jump + 33 * keccakHeight + 2 ^ 6 * keccakHeight

end LeanVM

end
