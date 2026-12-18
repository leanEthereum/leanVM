/-
  LeanVM.Guest.Compiled.KSplit

  The whole-function checks of `guest-kernel`'s big entries (`K/H*`, `K/MB*`) by windows of
  top-level statements, each window a declaration of its own.
-/

module

public import LeanVM.Compiler.Kernel.Moded
public import LeanVM.Compiler.LoopCheck
public import LeanVM.Guest.ExecHeapCheckDefs

/-!
# Whole-function checks by windows

A kernel check's caches live until its declaration ends, so a walk of the whole of entry 40
(`__loop2_main`, about 145,000 instructions) in one declaration takes more memory than a module
may. Each check here is cut into windows of top-level statements:

* the hints by position (`sparse_step`, `sparse_part`'s windows chained);
* `lateFreeH` from the hints by position (`lateFreeH_of_sparse`): the reservations are read off them
  (`sitesOfL_eq`), and a function without any needs no shape;
* the shifted pointers (`ptrsB_blockAll`): the atoms walked by the recursor;
* the loop counts (`loopB`, by `loopBOn` over windows: `loopB_step`).
-/

namespace LeanVM.Guest.Compiled.KEval

open LeanVM.Core LeanVM.Compiler LeanVM.Compiler.Complete

@[expose] public section

/-! ## The hints by position -/

/-- `sparse_part` chained: the window `[a, a + m)`, then the statements from `a' = a + m`. -/
theorem sparse_step {b : List PStmt} {a m a' k k' : ℕ} {P R : List (ℕ × List LHint)}
    (h : hintsSparse k (blockHints ((b.drop a).take m)) = P) (hk : k + blockSize ((b.drop a).take m) = k')
    (ha : a + m = a') (hr : hintsSparse k' (blockHints (b.drop a')) = R) :
    hintsSparse k (blockHints (b.drop a)) = P ++ R := by
  rw [sparse_part h hk, ha, hr]

/-! ## Late reservations from the hints by position -/

/-- The reservations of hints by position. -/
def sitesSp (hs : List (ℕ × List LHint)) : List ResSite :=
  hs.flatMap fun (i, l) => l.zipIdx.filterMap fun (h, j) => (reservation h).map fun (ptr, frame) => ⟨i, j, ptr, frame⟩

theorem sitesOfL_from : ∀ (k : ℕ) (hs : List (List LHint)),
    (hs.zipIdx k).flatMap (fun (l, i) =>
      l.zipIdx.filterMap fun (h, j) => (reservation h).map fun (ptr, frame) => (⟨i, j, ptr, frame⟩ : ResSite)) =
      sitesSp (hintsSparse k hs)
  | _, [] => rfl
  | k, [] :: hs => by
    have ih := sitesOfL_from (k + 1) hs
    simp only [List.zipIdx_cons, List.flatMap_cons, hintsSparse, List.isEmpty_nil, ite_true] at ih ⊢
    simpa using ih
  | k, (x :: l) :: hs => by
    have ih := sitesOfL_from (k + 1) hs
    simp only [List.zipIdx_cons, List.flatMap_cons, hintsSparse, List.isEmpty_cons] at ih ⊢
    simp [sitesSp, ih]

/-- **The reservations are those of the hints by position.** -/
theorem sitesOfL_eq (hs : List (List LHint)) : sitesOfL hs = sitesSp (hintsSparse 0 hs) :=
  sitesOfL_from 0 hs

/-- **`lateFreeH` from the hints by position**: no reservation, no shape read. -/
theorem lateFreeH_of_sparse {pf : PFn} {HS : List (ℕ × List LHint)}
    (h : hintsSparse 0 (blockHints pf.body) = HS) :
    lateFreeH pf = (lateSitesK (pathAt (pathsK (shapeOfK pf))) (shapeOfK pf).rets.toList (sitesSp HS)).isEmpty := by
  rw [lateFreeH, sitesOfL_eq, h]

/-! ## The shifted pointers -/

/-- **`ptrsB` by the recursor's walk of the atoms.** -/
theorem ptrsB_blockAll (tf : TracedFn) (pf : Placed) :
    ptrsB tf pf = Bridge.blockAll (LeanVM.Compiler.ptrOk tf pf) tf.core.body := by
  rw [ptrsB_eq, blockAll_atoms]

/-! ## The loop counts -/

theorem callSites_append : ∀ (a b : List PStmt), callSites (a ++ b) = callSites a ++ callSites b
  | [], _ => by simp [callSites]
  | s :: a, b => by
    cases s <;> simp only [List.cons_append, callSites, callSites_append a b, List.append_assoc]

theorem dispatchSites_append : ∀ (a b : List PStmt), dispatchSites (a ++ b) = dispatchSites a ++ dispatchSites b
  | [], _ => by simp [dispatchSites]
  | s :: a, b => by
    cases s <;> simp only [List.cons_append, dispatchSites, dispatchSites_append a b, List.append_assoc]

theorem loopNexts_append : ∀ (a b : List PStmt), loopNexts (a ++ b) = loopNexts a ++ loopNexts b
  | [], _ => by simp [loopNexts]
  | s :: a, b => by
    cases s <;> simp only [List.cons_append, loopNexts, loopNexts_append a b, List.append_assoc]

/-- `loopB`'s checks on the placed statements `b` of `tf`. -/
def loopBOn (lps : Loops) (tf : TracedFn) (b : List PStmt) : Bool :=
  (callSites b).all (fun cs => siteOk lps tf.core.body cs && cs.callee != tf.core.id) &&
    (dispatchSites b).all (fun d => dispatchOk lps d && !d.1.contains tf.core.id) &&
    (loopNexts b).all (fun g => g == tf.core.id && tf.core.loop)

theorem loopB_eq (lps : Loops) (tf : TracedFn) (pf : Placed) : loopB lps tf pf = loopBOn lps tf pf.fn.body :=
  rfl

theorem loopBOn_append (lps : Loops) (tf : TracedFn) (a b : List PStmt) :
    loopBOn lps tf (a ++ b) = (loopBOn lps tf a && loopBOn lps tf b) := by
  simp only [loopBOn, callSites_append, dispatchSites_append, loopNexts_append, List.all_append]
  cases (callSites a).all (fun cs => siteOk lps tf.core.body cs && cs.callee != tf.core.id) <;>
    cases (callSites b).all (fun cs => siteOk lps tf.core.body cs && cs.callee != tf.core.id) <;>
    cases (dispatchSites a).all (fun d => dispatchOk lps d && !d.1.contains tf.core.id) <;>
    cases (dispatchSites b).all (fun d => dispatchOk lps d && !d.1.contains tf.core.id) <;>
    cases (loopNexts a).all (fun g => g == tf.core.id && tf.core.loop) <;>
    cases (loopNexts b).all (fun g => g == tf.core.id && tf.core.loop) <;> rfl

/-- `loopBOn` by the window `[a, a + m)`, then the statements from `a' = a + m`. -/
theorem loopB_step {lps : Loops} {tf : TracedFn} {b : List PStmt} {a m a' : ℕ}
    (h : loopBOn lps tf ((b.drop a).take m) = true) (ha : a + m = a') (hr : loopBOn lps tf (b.drop a') = true) :
    loopBOn lps tf (b.drop a) = true := by
  rw [← List.take_append_drop m (b.drop a), loopBOn_append, h, List.drop_drop, ha, hr]
  rfl

theorem loopB_end {lps : Loops} {tf : TracedFn} {b : List PStmt} {a : ℕ} (h : b.length ≤ a) :
    loopBOn lps tf (b.drop a) = true := by
  rw [List.drop_eq_nil_of_le h]
  simp [loopBOn, callSites, dispatchSites, loopNexts]

end
end LeanVM.Guest.Compiled.KEval
