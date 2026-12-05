/-
  LeanVM.Guest.CoreMode.NzrNil

  The residual divisors' check of a function that has none, without a pass over its code.
-/

module

public import LeanVM.Guest.CoreMode.CoreFacts
public import LeanVM.Guest.CoreMode.FaRetK

/-!
# No residual divisors, no pass

`nzrOk` reads the frame walk's residual divisors (`FFun.nzr`) at every offset of the code, which the kernel goes
through even when there are none, as for every function on the core route but a few. `nzrOk_of_or` checks their
absence first (`trieNil`), the pass only when there are some, one walk of the code (`nzrOk_of_orK`).
-/

namespace LeanVM.Guest.CoreMode

public section

/-- **`nzrOk`, its residual divisors' absence first.** -/
theorem nzrOk_of_or {Cf : CFun} {res : Exec.Trie (List Mode.Res)} {code : List OffsetInstruction}
    (h : (trieNil Cf.frame.nzr || nzrOk Cf res code) = true) : nzrOk Cf res code = true := by
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · unfold nzrOk
    exact List.all_eq_true.mpr fun i _ ↦ by rw [Check.getF_eq, trieNil_get h]
  · exact h

/-- **`nzrOk`, its residual divisors' absence first, else their one walk** (`nzrOk_of_K`). -/
theorem nzrOk_of_orK {Cf : CFun} {res : Exec.Trie (List Mode.Res)} {C : List (List OffsetInstruction)}
    (h : (trieNil Cf.frame.nzr || nzrOkK Cf res C) = true) : nzrOk Cf res C.flatten = true := by
  rw [Bool.or_eq_true] at h
  rcases h with h | h
  · unfold nzrOk
    exact List.all_eq_true.mpr fun i _ ↦ by rw [Check.getF_eq, trieNil_get h]
  · exact nzrOk_of_K h

end

end LeanVM.Guest.CoreMode
