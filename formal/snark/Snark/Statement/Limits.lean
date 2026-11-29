module

public import Isa.Statement.LeanIsa

/-!
# The sizes leanVM proves

The ISA runs a program on a memory of any size; the proof system handles between `2^1` and `2^30`
memory words, the sizes the verifier accepts (`buildLayout`, `Snark/Statement/Verifier/Layout.lean`;
`crates/verifier/src/layout.rs`). Knowledge soundness promises an execution within them, and
completeness assumes one (`LeanVm.lean`). The bytecode's cap is the program's own
(`LeanIsaProgram.logSize_le`): the verifier hashes the program before it checks its size.
Completeness also assumes a committed size (`Execution.committedSize`) of at most `2^30` cells, the
most the verifier admits.
-/

@[expose] public section

namespace LeanVM.Parameters

/-- The least memory log-size, `2^1` cells, the public input's two (`MIN_LOG_MEMORY`,
`crates/verifier/src/layout.rs`). -/
def minLogMem : ℕ := 1

/-- The greatest memory log-size, `2^30` cells (`crates/verifier/src/layout.rs`,
`MAX_LOG_MEMORY`). -/
def maxLogMem : ℕ := 30

end LeanVM.Parameters

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics

/-- **An execution within leanVM's limits**: between `2^minLogMem` and `2^maxLogMem` memory
words. -/
def WithinLimits {program : LeanIsaProgram} (execution : Execution program) : Prop :=
  minLogMem ≤ execution.logMemorySize ∧ execution.logMemorySize ≤ maxLogMem

/-- **The committed size of an execution**: the number of cells the honest prover commits to, every
committed column at its table's height, the least power of two holding the table's rows (`1` for no
row), and at least `2^9` for the `KECCAK` table (`TABLE_LOG_FLOORS`,
`crates/verifier/src/layout.rs`). The memory has three columns of `2^κ` rows (its two limbs and
its final counts), and the bytecode's counts one of `2^logSize` rows (`NUM_GLOBAL_COLUMNS`,
`layout.rs`, `kappas`). Each opcode has a table of one row per instruction of
that opcode the execution executes (`Execution.opcodeCount`), with `13, 13, 7, 14, 14, 28`
committed columns for `XOR`, `MUL_NATIVE`, `SET_CONSTANT`, `DEREF`, `JUMP`, `KECCAK`
(`layout.rs`; of the `KECCAK` table's `92` columns, the `25` input lanes and `14` more ride
`q_keccak`'s slots and the `25` output lanes are not committed, `layout.rs`); and
`q_keccak` has `2^6` rows per row of the `KECCAK` table. -/
noncomputable def Semantics.Execution.committedSize {program : LeanIsaProgram}
    (execution : Execution program) : ℕ :=
  let height (op : Opcode) : ℕ := 2 ^ Nat.clog 2 (execution.opcodeCount op)
  let keccakHeight : ℕ := 2 ^ max (Nat.clog 2 (execution.opcodeCount .keccak)) 9
  3 * 2 ^ execution.logMemorySize + 2 ^ program.logSize +
    13 * height .xor + 13 * height .mulNative + 7 * height .setConstant + 14 * height .deref +
    14 * height .jump + 28 * keccakHeight + 2 ^ 6 * keccakHeight

end LeanVM

end
