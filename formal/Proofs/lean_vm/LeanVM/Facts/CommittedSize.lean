/-
  LeanVM.Facts.CommittedSize

  The committed size with Mathlib's ceiling logarithm.
-/

module

public import Security.LeanVmSoundness
public import Mathlib.Data.Nat.Log
import Common.Log2Ceil

namespace LeanVM

open LeanVM.Parameters

@[expose] public section

/-- `committedSizeOf` with each table's height by `Nat.clog 2` (`log2Ceil_eq_clog`). -/
theorem committedSizeOf_eq_clog (logSize κ : ℕ) (count : Opcode → ℕ) :
    committedSizeOf logSize κ count = 4 * 2 ^ κ + 2 ^ logSize +
      15 * 2 ^ Nat.clog 2 (count .xor) + 15 * 2 ^ Nat.clog 2 (count .mulNative) +
      8 * 2 ^ Nat.clog 2 (count .setConstant) +
      13 * 2 ^ Nat.clog 2 (count .deref) + 14 * 2 ^ Nat.clog 2 (count .jump) +
      25 * 2 ^ max (Nat.clog 2 (count .keccak)) 9 +
      2 ^ 6 * 2 ^ max (Nat.clog 2 (count .keccak)) 9 := by
  simp only [committedSizeOf, log2Ceil_eq_clog]

/-- The committed size grows with the memory's log-size and with each opcode's count. -/
theorem committedSizeOf_mono {logSize κ κ' : ℕ} {count count' : Opcode → ℕ} (hκ : κ ≤ κ')
    (hc : ∀ op, count op ≤ count' op) :
    committedSizeOf logSize κ count ≤ committedSizeOf logSize κ' count' := by
  have hh : ∀ op, 2 ^ Nat.clog 2 (count op) ≤ 2 ^ Nat.clog 2 (count' op) := fun op ↦
    Nat.pow_le_pow_right Nat.zero_lt_two (Nat.clog_mono_right 2 (hc op))
  have hk : 2 ^ max (Nat.clog 2 (count .keccak)) 9 ≤ 2 ^ max (Nat.clog 2 (count' .keccak)) 9 :=
    Nat.pow_le_pow_right Nat.zero_lt_two (by have := Nat.clog_mono_right 2 (hc .keccak); omega)
  have hm : 2 ^ κ ≤ 2 ^ κ' := Nat.pow_le_pow_right Nat.zero_lt_two hκ
  rw [committedSizeOf_eq_clog, committedSizeOf_eq_clog]
  have := hh .xor; have := hh .mulNative; have := hh .setConstant; have := hh .deref
  have := hh .jump
  omega

end

end LeanVM
