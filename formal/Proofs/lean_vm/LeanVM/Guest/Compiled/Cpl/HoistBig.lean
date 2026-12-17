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
`withConstTable p = p` (`withConstTable_of`). `constTable_of` gives `constTable p` from its passes,
each a fold over the functions the kernel decides in runs (`foldIn`, `foldIn_glue`, `foldIn_all`):
the calls outside each function (`outsideF`), then four refinements (`seenF`, `keepF`,
`refineConsts_of`) and the check; `constsAll_of` reads `constsAll` from the table.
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

/-- A fold of `F` over functions `a` to `b - 1` of `ps` from `acc`: `constTable`'s passes in runs the
kernel decides apart (`foldIn_glue`, `foldIn_all`). -/
def foldIn (F : Consts → Fn → Consts) (ps : Program) (a b : ℕ) (acc : Consts) : Consts :=
  ((ps.drop a).take (b - a)).foldl F acc

theorem foldIn_glue {F : Consts → Fn → Consts} {ps : Program} {a b c : ℕ} {acc acc' acc'' : Consts}
    (h₁ : foldIn F ps a b acc = acc') (h₂ : foldIn F ps b c acc' = acc'') (hab : a ≤ b) (hbc : b ≤ c) :
    foldIn F ps a c acc = acc'' := by
  unfold foldIn at *
  have e : c - a = (b - a) + (c - b) := by omega
  have hd : (ps.drop a).drop (b - a) = ps.drop b := by
    rw [List.drop_drop]; congr 1; omega
  rw [e, List.take_add, List.foldl_append, h₁, hd, h₂]

theorem foldIn_all {F : Consts → Fn → Consts} {ps : Program} {n : ℕ} {acc acc' : Consts}
    (hn : ps.length = n) (h : foldIn F ps 0 n acc = acc') : ps.foldl F acc = acc' := by
  unfold foldIn at h
  rw [List.drop_zero, Nat.sub_zero, ← hn, List.take_of_length_le le_rfl] at h
  exact h

/-- `constTable`'s first pass: the calls outside each function. -/
def outsideF (L : Loops) (acc : Consts) (f : Fn) : Consts :=
  collectBlock L (some f.name) [] acc f.body

/-- `refineConsts`'s pass over the calls, each function's entries in `T` known at its entry. -/
def seenF (L : Loops) (T acc : Consts) (f : Fn) : Consts :=
  collectBlock L none (entryKnown T.at f) acc f.body

/-- `refineConsts`'s restriction of `T` to what the calls `seen` met agree on. -/
def keepF (T seen acc : Consts) (f : Fn) : Consts :=
  match T[f.name]? with
  | none => acc
  | some xs => acc.insert f.name (xs.filter (seen.at f.name).contains)

theorem refineConsts_of {L : Loops} {ps : Program} {T S T' : Consts} (hs : ps.foldl (seenF L T) {} = S)
    (hk : ps.foldl (keepF T S) {} = T') : refineConsts L ps T = T' := by
  subst hs hk
  rfl

/-- **`constTable` from its passes**: the calls outside each function, four refinements, the check. -/
theorem constTable_of {p : List TracedFn} {L : Loops} {O T₁ T₂ T₃ T₄ : Consts}
    (hL : loopTable p = L) (hO : (p.map (·.core)).foldl (outsideF L) {} = O)
    (h₁ : refineConsts L (p.map (·.core)) O = T₁) (h₂ : refineConsts L (p.map (·.core)) T₁ = T₂)
    (h₃ : refineConsts L (p.map (·.core)) T₂ = T₃) (h₄ : refineConsts L (p.map (·.core)) T₃ = T₄)
    (hok : ConstsOk T₄.at (p.map (·.core)) = true) : constTable p = T₄ := by
  subst hL hO h₁ h₂ h₃ h₄
  exact ite_eq_left hok

theorem constsAll_of {p : List TracedFn} {T : Consts} (hT : constTable p = T)
    (h : p.all (fun tf => decide (T.at tf.core.name = tf.consts)) = true) : constsAll p = true := by
  unfold constsAll
  rw [hT]
  exact h

/-! ## Runs of entries -/

theorem hoistAll_of (h : (List.range' 0 guestTraced.length).all hoistOkAt = true) : HoistAll := by
  intro i hi
  exact List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩)

end
end LeanVM.Guest.Compiled.Cpl
