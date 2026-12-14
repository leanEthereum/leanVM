/-
  LeanVM.Facts.CommittedSize

  The committed size with Mathlib's ceiling logarithm.
-/

module

public import Security.LeanVmSoundness
public import Mathlib.Data.Nat.Log
import Common.Log2Ceil

namespace LeanVM.Semantics

@[expose] public section

/-- `Execution.committedSize` with each table's height by `Nat.clog 2` (`log2Ceil_eq_clog`). -/
theorem Execution.committedSize_eq_clog {program : LeanIsaProgram} (e : Execution program) :
    e.committedSize = 4 * 2 ^ e.logMemorySize + 2 ^ program.logSize +
      15 * 2 ^ Nat.clog 2 (e.opcodeCount .xor) + 15 * 2 ^ Nat.clog 2 (e.opcodeCount .mulNative) +
      8 * 2 ^ Nat.clog 2 (e.opcodeCount .setConstant) +
      15 * 2 ^ Nat.clog 2 (e.opcodeCount .deref) + 14 * 2 ^ Nat.clog 2 (e.opcodeCount .jump) +
      33 * 2 ^ max (Nat.clog 2 (e.opcodeCount .keccak)) 9 +
      2 ^ 6 * 2 ^ max (Nat.clog 2 (e.opcodeCount .keccak)) 9 := by
  simp only [Execution.committedSize, log2Ceil_eq_clog]

end

end LeanVM.Semantics
