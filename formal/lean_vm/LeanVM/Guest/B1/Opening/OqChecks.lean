/-
  LeanVM.Guest.B1.Opening.OqChecks

  `opening_queries`' loop helpers' and `opening_first`'s templates: their `KECCAK`s are leaf blocks and walk steps.
-/

module

public import LeanVM.Guest.B1.Opening.WalkKeccak
public import LeanVM.Guest.B1.Opening.QueriesFns
import Mathlib.Tactic.IntervalCases

/-!
# The queries' hashes

A loop helper of `opening_queries` (`oqLoop0T` deeper: a row's leaf hash and one walk; `oqLoop1T` at
level 0: two walks over the leaf digests `level0_rows` returns) and `opening_first` (`oqFirstT`: one
walk) pass `oqBodyOk` with their walks and leaf hashes (`oq_checks`, one kernel evaluation over
`openingQueriesLoops`'s templates): every `KECCAK` is a leaf block or a walk's pair hash, and the
padding runs and leaf hashes lie on the bodies' spines.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.Value
open LeanVM.Guest.Value.Keccak LeanVM.Guest.EndExec
open LeanVM.Protocol LeanVM.Protocol.KeccakHash

@[expose] public section

/-- A deeper iteration's walk: its run's address, its leaf digest, its padding run. -/
def oq0Walk (s : Oq) : ℕ × ℕ × ℕ := (oqA0 s, oqDig s oqB0, oqBd s (oqA0 s) + 4)

/-- A deeper iteration's leaf hash. -/
def oq0Leaf (s : Oq) : List Stmt := oqLeafT s (oqB0 + ·) (oqK1 s oqB0)

/-- A level-0 iteration's two walks, sharing the first's padding run. -/
def oq1Walks (s : Oq) : List (ℕ × ℕ × ℕ) := [(oqAa, 26, oqBd s oqAa + 4), (oqAb s, 28, oqBd s oqAa + 4)]

/-- `opening_first`'s walk. -/
def oqFWalk (s : Oq) : ℕ × ℕ × ℕ := (oqAf, 15, oqBd s oqAf + 4)

/-- A body with walks `W` and leaf hashes `L`: `oqP` of every atom, the padding runs and leaf hashes on
its spine. -/
noncomputable def oqBodyOk (s : Oq) (W : List (ℕ × ℕ × ℕ)) (L : List Stmt) (body : List Stmt) : Bool :=
  ctxBlock (oqP s W L) [] body &&
    (W.all fun w ↦ (oqPadAtoms w.2.2).all fun a ↦ (Bridge.spine body).any (atomEqb · a)) &&
    (stmtAtoms L).all fun a ↦ (Bridge.spine body).any (atomEqb · a)

/-- The checks of entry `p`'s loop helper and, at level 0, `opening_first`. -/
noncomputable def oqEntryOk (p : FnId × FnId × FnId × OqShape) : Bool :=
  if p.2.2.2.base = 1 then
    oqBodyOk p.2.2.2.oq (oq1Walks p.2.2.2.oq) [] (oqLoop1T p.2.2.2.oq level0RowsFns p.2.1) &&
      oqBodyOk p.2.2.2.oq [oqFWalk p.2.2.2.oq] [] (oqFirstT p.2.2.2.oq level0RowFns)
  else oqBodyOk p.2.2.2.oq [oq0Walk p.2.2.2.oq] (oq0Leaf p.2.2.2.oq) (oqLoop0T p.2.2.2.oq p.2.1)

theorem oq_check_0 : oqEntryOk (openingQueriesLoops.getD 0 oqNone) = true := by decide +kernel
theorem oq_check_1 : oqEntryOk (openingQueriesLoops.getD 1 oqNone) = true := by decide +kernel
theorem oq_check_2 : oqEntryOk (openingQueriesLoops.getD 2 oqNone) = true := by decide +kernel
theorem oq_check_3 : oqEntryOk (openingQueriesLoops.getD 3 oqNone) = true := by decide +kernel
theorem oq_check_4 : oqEntryOk (openingQueriesLoops.getD 4 oqNone) = true := by decide +kernel
theorem oq_check_5 : oqEntryOk (openingQueriesLoops.getD 5 oqNone) = true := by decide +kernel
theorem oq_check_6 : oqEntryOk (openingQueriesLoops.getD 6 oqNone) = true := by decide +kernel

/-- **Every entry's templates pass their checks**, one kernel evaluation each. -/
theorem oq_checks : ∀ p ∈ openingQueriesLoops, oqEntryOk p = true := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
  have e : openingQueriesLoops[i] = openingQueriesLoops.getD i oqNone := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have hl : openingQueriesLoops.length = 7 := rfl
  rw [e]
  have hi' : i < 7 := hl ▸ hi
  interval_cases i
  exacts [oq_check_0, oq_check_1, oq_check_2, oq_check_3, oq_check_4, oq_check_5, oq_check_6]

end
end LeanVM.Guest.B1
