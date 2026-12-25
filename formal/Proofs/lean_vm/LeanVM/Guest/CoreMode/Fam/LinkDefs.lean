/-
  LeanVM.Guest.CoreMode.Fam.LinkDefs

  The check that a listed callee is called by its callers alone, and a whole-program check from its ranges.
-/

module

public import LeanVM.Guest.CoreMode.Fam.Down
public import LeanVM.Guest.B1.Digest.Chain
public import LeanVM.Guest.Memory.Family
public import LeanVM.Guest.Memory.StaticRun
public import LeanVM.Core.Memory.SizeTotal

/-!
# A callee's callers

`callersG`, `callersM`: a function calling a listed callee is one of its callers, `(callee, caller)` and
`(callee, callers)` pairs, or the callee itself, a loop. `rangeOk_all`: a check of every function, by ranges.
-/

namespace LeanVM.Guest.Res

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Guest LeanVM.Core.Memory LeanVM.Guest.Memory

@[expose] public section

/-- **The callers' check of one function** against `(callee, caller)` pairs: a call of a listed
callee is its caller's, or its own, a loop. -/
noncomputable def callersG (R : List (FnId × FnId)) (fn : Fn) : Bool :=
  sitesB (fun f _ _ => R.all fun p => p.1 != f || fn.id == p.2 || (fn.id == f && fn.loop)) fn.body

/-- **The callers' check of one function** against `(callee, callers)` pairs: a call of a listed
callee is one of its callers', or its own, a loop. -/
noncomputable def callersM (R : List (FnId × List FnId)) (fn : Fn) : Bool :=
  sitesB (fun f _ _ => R.all fun p =>
      p.1 != f || p.2.contains fn.id || (fn.id == f && fn.loop)) fn.body

theorem walkOk_const {α : Type} (c : α → Bool) :
    ∀ (j : ℕ) (l : List α), walkOk (fun _ x => c x) j l = l.all c
  | _, [] => rfl
  | j, x :: xs => by simp only [walkOk, List.all_cons, walkOk_const c (j + 1) xs]

/-- **A check of every function, by ranges.** -/
theorem rangeOk_all {c : Fn → Bool} (h : RangeOk (fun _ fn => c fn) 0 coreProgram.length) :
    ∀ fn ∈ coreProgram, c fn = true := by
  unfold RangeOk at h
  rw [List.drop_zero, List.take_length, walkOk_const] at h
  exact List.all_eq_true.mp h

end

end LeanVM.Guest.Res
