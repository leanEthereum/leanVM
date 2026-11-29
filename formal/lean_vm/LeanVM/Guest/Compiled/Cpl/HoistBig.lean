/-
  LeanVM.Guest.Compiled.Cpl.HoistBig

  The per-entry test of the guest's pipeline (`entryOk`) on what the checks share of a large
  entry's hoisted code, its hints by position, and the constant parameters of the guest's input.
-/

module

public import LeanVM.Guest.Compiled.Cpl.HoistAt
public import LeanVM.Compiler.Kernel.Moded

/-!
# The test of a large entry from its hoisted hints

For an entry over `GuestKernelM.bigMin` instructions the generated module `K/H{j}` writes out its
placement and the hints of its hoisted code by position (`hoistedHints`, `hintsSparse`), which the
kernel checks once. `entryOkS j hs` is `entryOk`'s test on those hints: the streams' names and the
advice read the hints only, an instruction without hints adding nothing (`streams_sparse`,
`fnHints_sparse`). `entryOk_of_sparse` gives `entryOk`.

`constsAll p`: every function's constant parameters are those `constTable p` gives, so
`withConstTable p = p` (`withConstTable_of`).
-/

namespace LeanVM.Guest.Compiled.Cpl

open LeanVM.Compiler LeanVM.Core GuestPiece

@[expose] public section

theorem fnHints_sparse (l : Layout) (S pc : ℕ) : ∀ (is : List LInstr) (k : ℕ),
    fnHints l (pc + k) S is =
      (hintsSparse k (is.map (·.hints))).map fun q => (pc + q.1, q.2.map (resolveHint l S))
  | [], _ => rfl
  | i :: is, k => by
      rw [fnHints, List.map_cons, hintsSparse, show pc + k + 1 = pc + (k + 1) by omega,
        fnHints_sparse l S pc is (k + 1)]
      by_cases h : i.hints.isEmpty <;> simp [h]

theorem streams_sparse (p : String → Bool) : ∀ (hs : List (List LHint)) (k : ℕ),
    (hs.flatMap fun h => h.flatMap streamsOf).all p =
      (hintsSparse k hs).all fun q => (q.2.flatMap streamsOf).all p
  | [], _ => rfl
  | h :: hs, k => by
      rw [List.flatMap_cons, List.all_append, hintsSparse, streams_sparse p hs (k + 1)]
      by_cases he : h.isEmpty
      · rw [List.isEmpty_iff.mp he]
        simp
      · simp [he]

/-- **The test of entry `j` on the hints `hs` of its hoisted code by position.** -/
noncomputable def entryOkS (j : ℕ) (hs : List (ℕ × List LHint)) : Bool :=
  (hs.all fun q => (q.2.flatMap streamsOf).all streamNameOkK) &&
    hintsEqB (advOf (hs.map fun q => (pcOf j + q.1, q.2.map (resolveHint layG (frameOf j)))))
      (Data.adviceFns.getD (j + 1) default).2.2

/-- **`entryOk` from the hoisted code's hints by position.** -/
theorem entryOk_of_sparse {j N S : ℕ} {pf : PFn} {hs : List (ℕ × List LHint)} (hn : hoistArg pf = N)
    (hh : (hoistFnK N pf).map hoistedHints = .ok (S, hs)) (hc : entryOkS j hs = true) :
    entryOk j pf = true := by
  unfold entryOk
  rw [hn]
  cases hk : hoistFnK N pf with
  | error e => rw [hk] at hh; cases hh
  | ok l =>
    rw [hk] at hh
    simp only [Except.map, hoistedHints, Except.ok.injEq, Prod.mk.injEq] at hh
    unfold entryOkS at hc
    simp only [Bool.and_eq_true] at hc ⊢
    refine ⟨?_, ?_⟩
    · unfold streamsOkL
      have hm : (l.code.toList.flatMap fun ins => ins.hints.flatMap streamsOf) =
          ((l.code.toList.map (·.hints)).flatMap fun h : List LHint => h.flatMap streamsOf) := by
        rw [List.flatMap_map]
      rw [hm, streams_sparse _ _ 0, hh.2]
      exact hc.1
    · unfold adviceOk
      rw [← Nat.add_zero (pcOf j), fnHints_sparse, hh.2]
      exact hc.2

/-! ## The constant parameters -/

/-- Every function's constant parameters are those `constTable p` gives. -/
def constsAll (p : List TracedFn) : Bool :=
  p.all fun tf => decide ((constTable p).at tf.core.name = tf.consts)

theorem withConstTable_of {p : List TracedFn} (h : constsAll p = true) : withConstTable p = p := by
  unfold withConstTable
  conv => rhs; rw [← List.map_id p]
  apply List.map_congr_left
  intro tf htf
  have := List.all_eq_true.mp h tf htf
  simp only [decide_eq_true_eq] at this
  rw [this]
  rfl

/-! ## Runs of entries -/

theorem hoistAll_of (h : (List.range' 0 guestTraced.length).all hoistOkAt = true) : HoistAll := by
  intro i hi
  exact List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩)

end
end LeanVM.Guest.Compiled.Cpl
