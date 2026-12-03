module

public import Functional.Prover.Prove

/-!
# leanVM: the verifier on a statement

A statement is a program and a public input. The verifier on it (`leanVmVerifier π`) and the
honest prover (`LeanVM.Prover.prove`, `Prover/Prove.lean`) are written over a permutation `π` in any
monad: with Keccak-f[1600] in `Id` they are the deployed ones. The committed size of an execution
(`Execution.committedSize`) is what the honest prover commits to. Their knowledge soundness and
completeness over a random permutation are `Security/LeanVm.lean`'s.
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

/-! ### The committed size -/

/-- **The committed size of an execution**: the number of cells the honest prover commits to, every
committed column at its table's height, the least power of two holding the table's rows (`1` for no
row), and at least `2^9` for the `KECCAK` table (`tableLogFloors`, `Verifier/Layout.lean`). The
memory has three columns of `2^κ` rows (its two limbs and its final counts), and the bytecode's
counts one of `2^logSize` rows (`columnKappas`). Each opcode has a table of one row per instruction
of that opcode the execution executes (`Execution.opcodeCount`), with `13, 13, 7, 14, 14, 28`
committed columns for `XOR`, `MUL_NATIVE`, `SET_CONSTANT`, `DEREF`, `JUMP`, `KECCAK` (of the
`KECCAK` table's `92` columns, the `25` input lanes and `14` more ride `q_keccak`'s slots and the
`25` output lanes are not committed); and `q_keccak` has `2^6` rows per row of the `KECCAK`
table. -/
noncomputable def Semantics.Execution.committedSize {program : LeanIsaProgram}
    (execution : Execution program) : ℕ :=
  let height (op : Opcode) : ℕ := 2 ^ Nat.clog 2 (execution.opcodeCount op)
  let keccakHeight : ℕ := 2 ^ max (Nat.clog 2 (execution.opcodeCount .keccak)) 9
  3 * 2 ^ execution.logMemorySize + 2 ^ program.logSize +
    13 * height .xor + 13 * height .mulNative + 7 * height .setConstant + 14 * height .deref +
    14 * height .jump + 28 * keccakHeight + 2 ^ 6 * keccakHeight

end LeanVM

end
