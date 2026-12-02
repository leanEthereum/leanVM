module

public import Statement.LeanIsa
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# The statement's ceiling logarithm

`log2Ceil` (`Statement.LeanIsa`) is Mathlib's ceiling logarithm `Nat.clog 2`.
-/

@[expose] public section

namespace LeanVM.Protocol.Verifier

/-- `log2_ceil` is the ceiling logarithm. -/
theorem log2Ceil_eq_clog (t : Nat) : log2Ceil t = Nat.clog 2 t := by
  rcases Nat.lt_or_ge t 2 with ht | ht
  · interval_cases t <;> rfl
  · have hm : t - 1 ≠ 0 := by omega
    have hL : log2Ceil t = Nat.log2 (t - 1) + 1 := by
      simp [log2Ceil, bitLength, hm]
    have hup : t - 1 < 2 ^ (Nat.log2 (t - 1) + 1) := Nat.lt_log2_self
    have hlo : 2 ^ Nat.log2 (t - 1) ≤ t - 1 := Nat.log2_self_le hm
    rw [hL]
    apply le_antisymm
    · by_contra h
      have h' : Nat.clog 2 t ≤ Nat.log2 (t - 1) := by omega
      rw [Nat.clog_le_iff_le_pow (by norm_num)] at h'
      omega
    · rw [Nat.clog_le_iff_le_pow (by norm_num)]
      omega

end LeanVM.Protocol.Verifier
