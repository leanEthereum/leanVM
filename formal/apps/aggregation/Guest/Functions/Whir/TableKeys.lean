/-
  Guest.Functions.Whir.TableKeys

  The helpers' tables' indices are their entries' numbers': membership decided by numbers.
-/

module

public import Guest.Functions.Whir.TableKeysLp
import Guest.Functions.Whir.TableKeysLq
public import Guest.Functions.Whir.TableKeysLr

/-!
# The helpers' tables by numbers

Every entry of `lpTable`, `lqTable` and `lrTable` is the specialization of its numbers
(`lp_names`, `lq_names`, `lr_names`, by the kernel, once, a module each), as the template picks
the specialization a level calls (`osPositionsName_eq`, ...). So an entry of a level's index is in a
table exactly when its numbers are (`mem_name_key`).
-/

namespace LeanVM.Guest.Functions.Whir

@[expose] public section

theorem osPositionsName_eq (lv : OsLv) :
    osPositionsName lv = specId levelPositionsS [lv.depth, lv.capDepth] := rfl

theorem osResidualName_eq (lv : OsLv) :
    osResidualName lv = specId levelResidualS [lv.logCols, lv.folds, lv.highBits] := rfl

theorem osQueriesName_eq (c : OsCfg) (lvl : ℕ) (lv : OsLv) :
    osQueriesName c lvl lv = specId levelQueriesS
      [lv.queries, if lvl = 0 then 1 else 0, lv.folds, lv.leafCells, lv.depth, lv.capDepth,
        if lvl = c.yrLevel then lv.logCols else 0, if lvl = c.yrLevel then c.yrLen + lv.folds else 0,
        if lvl = c.yrLevel then c.yrLog + 1 else 0, if lvl = c.yrLevel then 1 else 0] := rfl

theorem lp_mem (lv : OsLv) (loop : FnId) :
    (osPositionsName lv, loop, lv.depth, lv.capDepth) ∈ lpTable ↔
      (loop, lv.depth, lv.capDepth) ∈ lpTable.map (·.2) := by
  rw [osPositionsName_eq]
  exact mem_name_key lpTable (specId levelPositionsS) lpKey (fun e he ↦ (lp_names e he).2)
    (loop, lv.depth, lv.capDepth)

theorem lr_mem (lv : OsLv) (l1 l2 : FnId) :
    (osResidualName lv, lv.logCols, lv.folds, lv.highBits, l1, l2) ∈ lrTable ↔
      (lv.logCols, lv.folds, lv.highBits, l1, l2) ∈ lrTable.map (·.2) := by
  rw [osResidualName_eq]
  exact mem_name_key lrTable (specId levelResidualS) lrKey (fun e he ↦ (lr_names e he).2)
    (lv.logCols, lv.folds, lv.highBits, l1, l2)

theorem lq_mem (c : OsCfg) (lvl : ℕ) (lv : OsLv) :
    (osQueriesName c lvl lv, lv.queries, (if lvl = 0 then 1 else 0), lv.folds, lv.leafCells, lv.depth,
      lv.capDepth, (if lvl = c.yrLevel then lv.logCols else 0),
      (if lvl = c.yrLevel then c.yrLen + lv.folds else 0), (if lvl = c.yrLevel then c.yrLog + 1 else 0),
      (if lvl = c.yrLevel then 1 else 0)) ∈ lqTable ↔
    (lv.queries, (if lvl = 0 then 1 else 0), lv.folds, lv.leafCells, lv.depth, lv.capDepth,
      (if lvl = c.yrLevel then lv.logCols else 0), (if lvl = c.yrLevel then c.yrLen + lv.folds else 0),
      (if lvl = c.yrLevel then c.yrLog + 1 else 0), (if lvl = c.yrLevel then 1 else 0)) ∈
      lqTable.map (·.2) := by
  rw [osQueriesName_eq]
  exact mem_name_key lqTable (specId levelQueriesS) lqKey (fun e he ↦ (lq_names e he).2)
    (lv.queries, (if lvl = 0 then 1 else 0), lv.folds, lv.leafCells, lv.depth, lv.capDepth,
      (if lvl = c.yrLevel then lv.logCols else 0), (if lvl = c.yrLevel then c.yrLen + lv.folds else 0),
      (if lvl = c.yrLevel then c.yrLog + 1 else 0), (if lvl = c.yrLevel then 1 else 0))

/-- An `ffTable` entry's numbers. -/
def ffKey (x : ℕ × ℕ × ℕ × FnId) : List ℕ := [x.1, x.2.1, x.2.2.1]

/-- Every entry of `ffTable` is the specialization of its numbers. -/
theorem ff_names : ∀ e ∈ ffTable, ffKey e.2 ∈ finalFoldsS.map (·.1) ∧
    e.1 = specId finalFoldsS (ffKey e.2) := by
  decide +kernel

theorem ff_mem (mu nhs hbits : ℕ) (loop : FnId) :
    (finalFoldsName mu nhs hbits, mu, nhs, hbits, loop) ∈ ffTable ↔
      (mu, nhs, hbits, loop) ∈ ffTable.map (·.2) :=
  mem_name_key ffTable (specId finalFoldsS) ffKey (fun e he ↦ (ff_names e he).2)
    (mu, nhs, hbits, loop)

/-- A final level's `final_folds` loop, by its numbers. -/
def ffLoopK (mu nhs hbits : ℕ) : FnId :=
  ((ffTable.find? fun e => ffKey e.2 == [mu, nhs, hbits]).map (·.2.2.2.2)).getD 0

/-- A level's `level_positions` loop, by its numbers. -/
def lpLoopK (lv : OsLv) : FnId :=
  ((lpTable.find? fun e => lpKey e.2 == [lv.depth, lv.capDepth]).map (·.2.1)).getD 0

/-- A level's `level_residual` loops, by its numbers. -/
def lrLoopsK (lv : OsLv) : FnId × FnId :=
  ((lrTable.find? fun e => lrKey e.2 == [lv.logCols, lv.folds, lv.highBits]).map
    (·.2.2.2.2)).getD (0, 0)

theorem lpLoopOf_eq (lv : OsLv) : lpLoopOf (osPositionsName lv) = lpLoopK lv := by
  unfold lpLoopOf lpLoopK
  rw [osPositionsName_eq, find_name_key_dec levelPositionsS_ok lpTable lpKey lp_names]

theorem lrLoopsOf_eq (lv : OsLv) : lrLoopsOf (osResidualName lv) = lrLoopsK lv := by
  unfold lrLoopsOf lrLoopsK
  rw [osResidualName_eq, find_name_key_dec levelResidualS_ok lrTable lrKey lr_names]

end
end LeanVM.Guest.Functions.Whir
