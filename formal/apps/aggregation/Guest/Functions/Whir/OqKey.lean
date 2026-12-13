/-
  Guest.Functions.Whir.OqKey

  `opening_queries`' specializations looked up by their numbers.
-/

module

public import Guest.Functions.Common.Spec
public import Guest.Functions.Whir.Calls

/-!
# `opening_queries`' entries by numbers

A specialization's index is its shape's four numbers' in `openingQueriesS` (`oqName_eq`), and
so is every entry's of `openingQueriesLoops` (`oq_names`, by the kernel, once). So the entry of
an index (`oqEntry`) is the entry of its numbers (`oqEntry_oqName`, by `find_name_key`).
-/

namespace LeanVM.Guest.Functions.Whir

open LeanVM.Guest.Functions

@[expose] public section

/-- A shape's numbers, as its stable name writes them. -/
def _root_.LeanVM.Guest.Functions.OqShape.key (s : OqShape) : List ℕ :=
  [s.base, s.folds, s.leafCells, s.pd]

/-- The numbers `oqName` looks up. -/
def oqKey (base folds leaf pd : ℕ) : List ℕ := [base, folds, leaf, pd]

theorem oqName_eq (base folds leaf pd : ℕ) :
    oqName base folds leaf pd = specId openingQueriesS (oqKey base folds leaf pd) := rfl

/-- Every entry's index is its shape's numbers'. -/
theorem oq_names : ∀ e ∈ openingQueriesLoops, e.2.2.2.key ∈ openingQueriesS.map (·.1) ∧
    e.1 = specId openingQueriesS e.2.2.2.key := by
  decide +kernel

/-- The entry of the numbers `k`. -/
def oqEntryK (k : List ℕ) : Option (FnId × FnId × FnId × OqShape) :=
  openingQueriesLoops.find? fun e => e.2.2.2.key == k

theorem oqEntry_oqName (base folds leaf pd : ℕ) :
    oqEntry (oqName base folds leaf pd) = oqEntryK (oqKey base folds leaf pd) := by
  rw [oqName_eq]
  exact find_name_key openingQueriesS_ok openingQueriesLoops (fun x => x.2.2.key) oq_names _

/-- The numbers of level `lvl`'s `opening_queries` specialization (`osOqName`). -/
def osOqKey (lvl : ℕ) (lv : OsLv) : List ℕ :=
  oqKey (lvBase lvl) lv.folds lv.leafCells (lv.depth - lv.capDepth)

theorem oqEntry_osOqName (lvl : ℕ) (lv : OsLv) :
    oqEntry (osOqName lvl lv) = oqEntryK (osOqKey lvl lv) :=
  oqEntry_oqName ..

/-- The shape of the numbers `k`. -/
def oqShapeK (k : List ℕ) : OqShape := ((oqEntryK k).map (·.2.2.2)).getD oqShapeZero

theorem oqShapeOf_osOqName (lvl : ℕ) (lv : OsLv) :
    oqShapeOf (osOqName lvl lv) = oqShapeK (osOqKey lvl lv) := by
  unfold oqShapeOf oqShapeK
  rw [oqEntry_osOqName]

theorem oqShapeOf_oqName (base folds leaf pd : ℕ) :
    oqShapeOf (oqName base folds leaf pd) = oqShapeK (oqKey base folds leaf pd) := by
  unfold oqShapeOf oqShapeK
  rw [oqEntry_oqName]

/-- The entry of an index's numbers, when there is one, is the entry of the index. -/
theorem oqEntry_name_iff' (base folds leaf pd : ℕ) :
    (oqEntry (oqName base folds leaf pd)).map (·.1) = some (oqName base folds leaf pd) ↔
      (oqEntryK (oqKey base folds leaf pd)).isSome := by
  rw [oqEntry_oqName]
  constructor
  · intro h
    cases he : oqEntryK (oqKey base folds leaf pd) <;> simp_all
  · intro h
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h
    rw [he, Option.map_some]
    have he' : openingQueriesLoops.find?
        (fun e => e.2.2.2.key == oqKey base folds leaf pd) = some e := he
    have hk := List.find?_some he'
    have hm := List.mem_of_find?_eq_some he'
    simp only [beq_iff_eq] at hk
    rw [(oq_names e hm).2, hk]
    rfl

theorem oqEntry_name_iff (lvl : ℕ) (lv : OsLv) :
    (oqEntry (osOqName lvl lv)).map (·.1) = some (osOqName lvl lv) ↔
      (oqEntryK (osOqKey lvl lv)).isSome :=
  oqEntry_name_iff' ..

end
end LeanVM.Guest.Functions.Whir
