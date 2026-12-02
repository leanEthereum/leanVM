/-
  LeanVM.Facts.CommittedSize

  The committed size with Mathlib's ceiling logarithm.
-/

module

public import Statement.LeanVm
public import Mathlib.Data.Nat.Log
import Common.Log2Ceil

namespace LeanVM.Semantics

@[expose] public section

/-- **The committed size by `Nat.clog 2`**: `Execution.committedSize` with each table's height in
Mathlib's ceiling logarithm (`log2Ceil_eq_clog`). -/
theorem Execution.committedSize_eq_clog {program : LeanIsaProgram} (e : Execution program) :
    e.committedSize = 3 * 2 ^ e.logMemorySize + 2 ^ program.logSize +
      13 * 2 ^ Nat.clog 2 (e.opcodeCount .xor) + 13 * 2 ^ Nat.clog 2 (e.opcodeCount .mulNative) +
      7 * 2 ^ Nat.clog 2 (e.opcodeCount .setConstant) + 14 * 2 ^ Nat.clog 2 (e.opcodeCount .deref) +
      14 * 2 ^ Nat.clog 2 (e.opcodeCount .jump) + 28 * 2 ^ max (Nat.clog 2 (e.opcodeCount .keccak)) 9 +
      2 ^ 6 * 2 ^ max (Nat.clog 2 (e.opcodeCount .keccak)) 9 := by
  simp only [Execution.committedSize, Protocol.Verifier.log2Ceil_eq_clog]

end

end LeanVM.Semantics
