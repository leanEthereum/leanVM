module

public import Spec.Zkvm.Limits
public import Security.Snark
public import Isa.Semantics.Lemmas
import Mathlib.Tactic.NormNum

/-!
# Executions within leanVM's limits

A memory holding the public input has at least two words, the input's word `1` among them; a
valid execution of committed size at most `2^30` is within leanVM's limits (`WithinLimits`), its
three memory columns fitting in the cap.
-/

@[expose] public section

namespace LeanVM

open LeanVM.Parameters LeanVM.Semantics

/-- A memory holding the public input has at least `2^1` words. -/
theorem HoldsPublicInput.one_le_logMemorySize {prog : LeanIsaProgram} {input : PublicInput}
    {t : Execution prog} (h : HoldsPublicInput input t) : 1 ≤ t.logMemorySize := by
  by_contra h0
  have h1 := h.2
  rw [MemoryImage.read, gLog?_gpow_eq_none (κ := t.logMemorySize) (j := 1)
    (by rw [show t.logMemorySize = 0 by omega]; norm_num) (by norm_num), Option.map_none] at h1
  cases h1

/-- **An execution holding the public input, of committed size at most `2^30`, is within
leanVM's limits.** -/
theorem withinLimits_of_committedSize {prog : LeanIsaProgram} {input : PublicInput}
    {t : Execution prog} (h : HoldsPublicInput input t) (hs : t.committedSize ≤ 2 ^ 30) :
    WithinLimits t := by
  refine ⟨HoldsPublicInput.one_le_logMemorySize h, ?_⟩
  have h3 : 3 * 2 ^ t.logMemorySize ≤ t.committedSize := by
    -- `omega` takes `2 ^ x` for an atom without its sign: the bound it needs, stated.
    have : 0 < 2 ^ prog.logSize := Nat.two_pow_pos _
    simp only [Execution.committedSize]
    omega
  by_contra hκ
  have : 2 ^ 31 ≤ 2 ^ t.logMemorySize :=
    Nat.pow_le_pow_right (by norm_num) (by unfold maxLogMem at hκ; omega)
  omega

end LeanVM

end
