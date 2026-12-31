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

/-- **The committed size** of a run of a program of `2^logSize` instructions on a memory of `2^κ`
words that executes `count op` instructions of each opcode `op`: the number of cells the honest
prover commits to, every committed column at its table's height, the least power of two holding the
table's rows (`1` for no row), and at least `2^9` for the `KECCAK` table (`tableLogFloors`,
`Verifier/Layout.lean`). The memory has four columns of `2^κ` rows (its three limbs and its final
counts), and the bytecode's counts one of `2^logSize` rows (`columnKappas`). Each opcode has a table
of one row per instruction of that opcode, with `15, 15, 8, 13, 14, 27` committed columns for `XOR`,
`MUL_NATIVE`, `SET_CONSTANT`, `DEREF`, `JUMP`, `KECCAK` (of the `KECCAK` table's `191` columns, the
`64` output words and `100` input words are not committed: `39` input words, the `25` input lanes and
the `14` head columns, are whole slots of `q_keccak`); and `q_keccak` has `2^6` rows per row of the
`KECCAK` table. -/
def committedSizeOf (logSize κ : Nat) (count : Opcode → Nat) : Nat :=
  let height (op : Opcode) : Nat := 2 ^ log2Ceil (count op)
  let keccakHeight : Nat := 2 ^ max (log2Ceil (count .keccak)) 9
  4 * 2 ^ κ + 2 ^ logSize +
    15 * height .xor + 15 * height .mulNative + 8 * height .setConstant + 13 * height .deref +
    14 * height .jump + 27 * keccakHeight + 2 ^ 6 * keccakHeight

/-- **The committed size of an execution**: `committedSizeOf` at its program's and its memory's
log-sizes and the instructions of each opcode it executes (`Execution.opcodeCount`). -/
noncomputable def Semantics.Execution.committedSize {program : LeanIsaProgram}
    (execution : Execution program) : Nat :=
  committedSizeOf program.logSize execution.logMemorySize execution.opcodeCount

end LeanVM

end
