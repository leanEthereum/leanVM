/-
  LeanVM.Guest.Compiled.Cpl.Fields

  What is checked of one placed function of the guest, field by field, and the checks it follows from.
-/

module

public import LeanVM.Compiler.Check.Sound.PiecesSound
public import LeanVM.Compiler.Check.Complete.Pieces
public import LeanVM.Compiler.Check.Moded.Hints
public import LeanVM.Compiler.Complete.OfCheck
public import LeanVM.Guest.Compiled.Cpl.ApartOk
public import LeanVM.Guest.Compiled.Cpl.EntryTable
public import LeanVM.Guest.Compiled.Cpl.ModedSites
public import LeanVM.Guest.Compiled.Cpl.ValsWalk

/-!
# The checks of one placed function

An `Entry` is a function of the guest with its placed function, both named. Each field of `GuestChecks` is a predicate
of an entry (`SoundE`, `CompleteE`, `LayoutE`, `ModedE`): the generated modules prove it entry by entry, from any
check that implies it, and `Entry.at` gives it by index once the entries are the program's.
-/

namespace LeanVM.Guest.Compiled.Cpl

open LeanVM.Compiler LeanVM.Core GuestPiece

@[expose] public section

/-- Entry `j` of the guest, the function `tf` placed as `pf`. -/
structure Entry where
  j : ℕ
  tf : TracedFn
  pf : Placed

def SoundE (x : Entry) : Prop := ∃ shared, (∀ p ∈ shared, p ∈ (tablesEnd outsG).shared ∧
    slotsG.seesTable x.tf.core.id p = true) ∧
  CheckT.SoundFn loopsG sigsG shared x.pf.locs x.tf.core x.tf.rets x.pf.fn.body

def CompleteE (x : Entry) : Prop := Complete.CplChecked loopsG slotsG.vals (tablesEnd outsG) x.tf x.pf

def LayoutE (x : Entry) : Prop := guestTraced.getD x.j default = x.tf → LayoutFacts x.j x.pf

def ModedE (x : Entry) : Prop := guestTraced.getD x.j default = x.tf → ModedFacts x.j x.pf

/-- **A predicate of the entries holds by index**, the entries being the program's. -/
theorem Entry.at {P : Entry → Prop} {xs : List Entry} {p : List TracedFn} {placed : List Placed} {n : ℕ}
    (hok : ∀ x ∈ xs, P x) (hj : xs.map (·.j) = List.range n) (hp : xs.map (·.tf) = p) (hpf : xs.map (·.pf) = placed)
    (d : Placed) (i : ℕ) (hi : i < n) : P ⟨i, p.getD i default, placed.getD i d⟩ := by
  subst hp hpf
  have hl : i < xs.length := by
    have := congrArg List.length hj
    simp only [List.length_map, List.length_range] at this
    omega
  have hi' : xs[i].j = i := by
    have := congrArg (·[i]?) hj
    simpa [List.getElem?_eq_getElem hl, List.getElem?_range hi] using this
  have h := hok _ (List.getElem_mem hl)
  have e : (⟨i, (xs.map (·.tf)).getD i default, (xs.map (·.pf)).getD i d⟩ : Entry) = xs[i] := by
    rw [List.getD_eq_getElem _ _ (by simpa using hl), List.getD_eq_getElem _ _ (by simpa using hl), List.getElem_map,
      List.getElem_map]
    have he : xs[i] = ⟨xs[i].j, xs[i].tf, xs[i].pf⟩ := rfl
    rw [hi'] at he
    exact he.symm
  rw [e]
  exact h

/-! ## From the checks -/

/-- The placed function's fields are the module's literals. -/
theorem SoundE.of {j : ℕ} {tf : TracedFn} {pf : Placed} {shared : List (List FnId × Nat)} {G : VMap Loc}
    {body : List PStmt} {rets : Nat} (hs : ∀ p ∈ shared, p ∈ (tablesEnd outsG).shared)
    (hsee : shared.all (slotsG.seesTable tf.core.id) = true) (hl : pf.locs = G)
    (hr : tf.rets = rets) (hb : pf.fn.body = body) (h : CheckT.SoundFn loopsG sigsG shared G tf.core rets body) :
    SoundE ⟨j, tf, pf⟩ := by
  subst hl hr hb
  exact ⟨shared, fun p hp => ⟨hs p hp, List.all_eq_true.mp hsee p hp⟩, h⟩

theorem LayoutE.of {j : ℕ} {tf : TracedFn} {fn : PFn} {t : PlaceTable} (hs : ConventionCells tf ⟨fn, t.locs⟩)
    (hal : Complete.alL fn.body tf.core.body = true)
    (hpm : Complete.ofCnt (Complete.pmaxP (keyedOf j) ⟨fn, t.locs⟩) = Deployed.Data.pmax.getD (j + 1) [])
    (har : Complete.armsP (keyedOf j) tf ⟨fn, t.locs⟩ = armsOf j) (hrow : t.IsRow (rowOf j))
    {n : ℕ} (hn : PlaceTable.lenR (rowOf j) = n) (hv : valsBelow tf.core n = true) : LayoutE ⟨j, tf, ⟨fn, t.locs⟩⟩ := by
  intro h
  change guestTraced.getD j default = tf at h
  subst h
  exact ⟨hs, hal, hpm, har, ⟨t, rfl, hrow⟩, by rw [← PlaceTable.lenR_eq, hn]; exact hv⟩

theorem ModedE.of {j : ℕ} {tf : TracedFn} {pf : Placed} {hs : List (ℕ × List LHint)}
    (hh : SparseOk j pf.fn hs) (hm : modedB tf pf (hintsOf (hintsTrieS hs)) = true)
    (hf : Complete.loopFnB loopsG tf = true)
    (hs : ModedWalk.sitesOk loopsG tf.core.id tf.core.loop tf.core.body slotsG slotsG.vals.toList
      Deployed.Data.jtSlots pf.fn.body = true) : ModedE ⟨j, tf, pf⟩ := by
  intro h
  change guestTraced.getD j default = tf at h
  subst h
  obtain ⟨H, hH, rfl⟩ := hh
  rw [hintsOf_sparse] at hm
  obtain ⟨h3, h4, h5⟩ := ModedWalk.facts_of_sites hs
  exact ⟨⟨H, hH, hm⟩, hf, h3, h4, h5⟩

/-- A table's entry, read in the row of 32 that holds it. -/
theorem getElem?_of_row {T R : List ℕ} {a j v : ℕ} (h : (T.drop a).take 32 = R) (ha : a ≤ j)
    (hv : R[j - a]? = some v) : T[j]? = some v := by
  subst h
  rw [List.getElem?_take] at hv
  split at hv
  · rw [List.getElem?_drop, Nat.add_sub_cancel' ha] at hv
    exact hv
  · exact absurd hv (by simp)

end
end LeanVM.Guest.Compiled.Cpl
