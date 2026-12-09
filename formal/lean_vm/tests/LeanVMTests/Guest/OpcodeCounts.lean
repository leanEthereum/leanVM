import LeanVM.Cli.Functions
import LeanVMTests.Guest.Manifest
import LeanVMTests.Runs

/-!
# Tests: the guest's instructions of each opcode, run

The instructions of each opcode in the padded bytecode, counted over the function table
(`LeanVM.Cli.guestFunctions`, the statement's blocks in offset form), are the ones the Rust
reports (`Manifest.opcodeCounts`, whose entries past the six opcodes are zero), compiled
(`lake exe test-runs`).
-/

namespace LeanVMTests.Guest.OpcodeCounts

open LeanVM.Guest

/-- The opcode index of an instruction: `XOR`, `MUL`, `SET`, `DEREF`, `JUMP`, `KECCAK`. -/
def opIdx : OffsetInstruction → Nat
  | .xor .. => 0
  | .mul .. => 1
  | .set .. => 2
  | .deref .. => 3
  | .jump .. => 4
  | .keccak .. => 5

/-- The instructions of each opcode in the padded bytecode. -/
def opcodeCounts : List Nat :=
  let code := LeanVM.Cli.guestFunctions.flatMap (·.chunks.flatten)
  let pad := 2 ^ Data.logSize - Data.codeLen
  (List.range 6).map fun i ↦ (code.filter (opIdx · == i)).length + if i == 2 then pad else 0

test_runs runs := [
  ("the instructions of each opcode are the manifest's", fun _ ↦
    opcodeCounts == Manifest.opcodeCounts.take 6 && (Manifest.opcodeCounts.drop 6).all (· == 0))]

end LeanVMTests.Guest.OpcodeCounts
