module

public import ProverX64V3Clmul.Runtime.DispKit.Pub

/-!
# Inline pool dispatches: walks: leaves by a check (x86-64)

A site's walks through the pool's path fork on tests whose outcome the pool's state fixes (the
lock free, no panic, no payload, …). The kit does not fix the order or the number of a walk's
leaves: a walk passes `leavesOk good bad` when each of its leaves is at a cut and either passes
the check `good` or carries a condition of the list `bad`. Under an environment where each
condition of `bad` has the other outcome, every reached leaf passes `good` (`leaf_good`).

The conditions are the ones the three dispatches' code tests, in the walks' regions: the lock's
(`lockBad`: region `1` `POOL`'s `12` bytes, `2` `GLOBAL_PANIC_COUNT`, `3` the `Pool`), the join's
`CLOSED` loop (`closeBad`: region `0` the `Pool`) and the locks' release (`unlockBad`: region `2`
the `Pool`, `3` `GLOBAL_PANIC_COUNT`).

The dispatch's stop calls are on these slow paths, so a site's cuts end its walks there and the
checks refute them: `Result::unwrap_failed` on the dispatch lock poisoned (`cPoison 3 540`, the
lock's walk) and on the panic lock poisoned (`cPoison 2 548`, the release's), `slice_index_fail`
with no worker (`cLen0`, the lock's), `resume_unwind` of a worker's payload (`cNp` false, the
release's, also past the dispatch lock's contended wake `cL2`). For `SET`'s fill these are
directives 503, 534, 511 and 388.
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym

@[expose] public section

/-- The leaf pushes no return address (not a call): at a cut, a jump out, stuck. -/
def stopIsAt : Stop → Bool
  | .call _ _ => false
  | .callAt _ _ => false
  | _ => true

/-- **A walk's leaves, checked**: none a call, and each passing `good` or carrying a condition of
`bad`. -/
def leavesOk (good : Leaf → Bool) (bad : List (SBool × Bool)) (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ stopIsAt lf.stop && (good lf || bad.any fun c ↦ decide (c ∈ lf.conds))

/-- The workers' bytes, `24 T` (`T` the `Pool`'s workers' count at region `3`'s `584`). -/
def wBytes : Sym :=
  .bin .add .W64 (.bin .shl .W64 (.load 3 584 8) (.lit 3))
    (.bin .mul .W64 (.bin .shl .W64 (.load 3 584 8) (.lit 3)) (.lit 2))

/-- `POOL` not initialized (region `1`, its `Once` word at `8`). -/
def cOnce : SBool := (SBool.cmp .eq .W32 (.bin .and .W32 (.load 1 8 4) (.load 1 8 4)) (.lit 0)).not

/-- The dispatch lock's `cmpxchg` succeeded (region `3` the `Pool`). -/
def cLock : SBool := .cmp .eq .W32 (.lit 0) (.load 3 536 4)

/-- No panic in progress (region `r` `GLOBAL_PANIC_COUNT`). -/
def cGpc0 (r : Nat) : SBool :=
  .cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.load r 0 8) (.lit 1))
    (.bin .shl .W64 (.load r 0 8) (.lit 1))) (.lit 0)

/-- A panic in progress (region `r` `GLOBAL_PANIC_COUNT`). -/
def cGpc (r : Nat) : SBool := (cGpc0 r).not

/-- A lock poisoned: the byte at region `r`'s `o`. -/
def cPoison (r o : Nat) : SBool :=
  (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.load r o 1))
    (.un (.zext .W8) .W32 (.load r o 1))) (.lit 0)).not

/-- No worker. -/
def cLen0 : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 3 584 8) (.load 3 584 8)) (.lit 0)

/-- More than one worker. -/
def c24 : SBool := (SBool.cmp .eq .W64 wBytes (.lit 24)).not

/-- The lock's slow paths: `POOL` not initialized, a panic, the lock poisoned, no worker, one
worker, the lock taken. -/
def lockBad : List (SBool × Bool) :=
  [(cOnce, true), (cGpc 2, true), (cPoison 3 540, true), (cLen0, true), (c24, false), (cLock, false)]

/-- `entry`'s `cmpxchg` succeeded: `entry` is still RAX (region `0` the `Pool`). -/
def cCas : SBool := .cmp .eq .W64 (.reg .rax) (.load 0 256 8)

/-- `exited` is the joined count: `entry` without `CLOSED` (the register `cR`). -/
def cExitJ (cR : Reg64) : SBool := .cmp .eq .W64 (.load 0 384 8)
  (.bin .bzhi .W64 (.reg .rax) (.bin .merge .W8 (.bin .or .W64 (.reg .rax) (.reg cR)) (.lit 63)))

/-- `exited` is the joined count, for a join that forms `entry | CLOSED` in another register and
keeps `CLOSED` in `cR`, whose low byte it then sets to `63` (`bzhi` reads only the index's low
byte, so this is `cExitJ`'s test). -/
def cExitR (cR : Reg64) : SBool := .cmp .eq .W64 (.load 0 384 8)
  (.bin .bzhi .W64 (.reg .rax) (.bin .merge .W8 (.reg cR) (.lit 63)))

/-- The `CLOSED` loop's other ways: a failed `cmpxchg`, `exited` short of the joined count
(`CLOSED` in `cR`, either form). -/
def closeBad (cR : Reg64) : List (SBool × Bool) :=
  [(cCas, false), (cExitJ cR, false), (cExitR cR, false)]

/-- The panic lock taken (region `2` the `Pool`). -/
def cPl : SBool := .cmp .eq .W32 (.lit 0) (.load 2 544 4)

/-- The dispatch lock contended. -/
def cL2 : SBool := .cmp .eq .W32 (.load 2 536 4) (.lit 2)

/-- No payload. -/
def cNp : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 2 552 8) (.load 2 552 8)) (.lit 0)

/-- The locks' release's slow paths (region `2` the `Pool`, `3` `GLOBAL_PANIC_COUNT`): a panic, the
panic lock poisoned or taken, the dispatch lock contended, a payload (the panic's and the payload's
tests either way round). -/
def unlockBad : List (SBool × Bool) :=
  [(cGpc 3, true), (cPoison 2 548, true), (cPl, false), (cL2, true), (cNp, false), (cNp.not, true),
    (cGpc0 3, false)]

end

public section

variable [Host] {env : Env} {k : Nat}

theorem retOk_of_stopIsAt {s : Stop} (h : stopIsAt s = true) : s.RetOk env k := by
  match s, h with
  | .at _, _ => trivial
  | .jmpAt _, _ => trivial
  | .ret _, _ => trivial
  | .out _, _ => trivial
  | .stuck _, _ => trivial

/-- Every leaf of a checked walk is at a cut. -/
theorem leavesOk_retOk {good : Leaf → Bool} {bad : List (SBool × Bool)} {lv : List Leaf}
    (h : leavesOk good bad lv = true) : ∀ lf ∈ lv, lf.stop.RetOk env k := fun lf hlf ↦ by
  have := List.all_eq_true.mp h lf hlf
  simp only [Bool.and_eq_true] at this
  exact retOk_of_stopIsAt this.1

omit [Host] in
/-- **A reached leaf passes `good`** when no condition of `bad` holds. -/
theorem leaf_good [Kraken.Labels] {good : Leaf → Bool} {bad : List (SBool × Bool)} {lv : List Leaf}
    (h : leavesOk good bad lv = true) (hbad : ∀ c ∈ bad, c.1.eval env = !c.2) {lf : Leaf}
    (hlf : lf ∈ lv) (hc : CondsOk env lf.conds) : good lf = true := by
  have := List.all_eq_true.mp h lf hlf
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq] at this
  rcases this.2 with hg | ⟨c, hc', hin⟩
  · exact hg
  · have h1 := mem_of_allOf hc hin
    rw [hbad c hc'] at h1
    cases hb : c.2 <;> rw [hb] at h1 <;> cases h1

end

end ProverX64V3Clmul.DispKit
