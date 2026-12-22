module

public import ProverAsm.Bus.X64.Balance.LeafChk

/-!
# `prove_balance`'s part B: the infeasible stops

A leaf at an infeasible stop (`LeafB.noTasks`, `LeafB.panicked`) has contradictory conditions: the tasks' `Vec`
has `24 · max(R, 4)` bytes, `R` at most `isize::MAX / 24`, so not none (`noTasks_false`); and with
`GLOBAL_PANIC_COUNT` `0` (`NoPanic`), the count less its high bit is `0` (`unpanicked_true`).
-/

namespace ProverAsm.Bus.X64.Balance

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

section
variable [Kraken.Labels] {env : Env}

/-- **The tasks' `Vec` has bytes**: `24 · max(R, 4)` is not `0` for `R ≤ isize::MAX / 24`. -/
theorem noTasks_false {R : Sym} (h1 : (tasksFit R).eval env = true) (h2 : (tasksEmpty R).eval env = true) :
    False := by
  simp only [tasksFit, tasksEmpty, tasksSize, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext,
    BitVec.setWidth_eq, Bool.or_eq_true, beq_iff_eq, BitVec.and_self, Width.bits] at h1 h2
  generalize R.eval env = r at h1 h2
  have hK : r.toNat ≤ 384307168202282325 := by
    rcases h1 with h | rfl
    · simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat] at h
      exact Nat.le_of_lt h
    · exact Nat.le_refl _
  split at h2
  · rename_i h5
    simp only [Bool.not_eq_true', BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat] at h5
    have h24 : r * 8#64 + r * 8#64 * 2#64 = r * 24#64 := by
      rw [BitVec.mul_assoc, ← BitVec.mul_add]; rfl
    rw [h24] at h2
    have h3 := congrArg BitVec.toNat h2
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h3
    simp at h3
    omega
  · revert h2; decide

/-- **No panic**: with `GLOBAL_PANIC_COUNT` (region `k`) `0`, `unpanicked k` holds. -/
theorem unpanicked_true {k : Nat} (h0 : env.load k 0 8 = 0) : (unpanicked k).eval env = true := by
  simp only [unpanicked, SBool.eval, Sym.eval, CmpOp.apply, BinOp.apply, low, ext, h0]
  simp [Width.bits, shiftCount]

/-- **A leaf at the tasks' empty `Vec`** does not happen. -/
theorem leaf_noTasks {A : Cut2} {lf : Leaf} (h : leafOk A .noTasks lf = true) (hc : CondsOk env lf.conds) :
    False := by
  simp only [leafOk, Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · simp only [Bool.and_eq_true, List.contains_iff_mem] at h
    exact noTasks_false (mem_of_allOf hc h.2) (mem_of_allOf hc h.1)
  · cases h

/-- **A leaf at a panicking mutex guard** does not happen while `GLOBAL_PANIC_COUNT` (region `k`) is `0`. -/
theorem leaf_panicked {A : Cut2} {lf : Leaf} {k : Nat} (h0 : env.load k 0 8 = 0)
    (h : leafOk A (.panicked k) lf = true) (hc : CondsOk env lf.conds) : False := by
  simp only [leafOk, Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem] at h
  have hu := unpanicked_true (env := env) h0
  rcases h.2 with h | h
  · have := mem_of_allOf hc h
    rw [hu] at this
    cases this
  · have := mem_of_allOf hc h
    simp only [SBool.eval, hu] at this
    cases this

end

end

end ProverAsm.Bus.X64.Balance
