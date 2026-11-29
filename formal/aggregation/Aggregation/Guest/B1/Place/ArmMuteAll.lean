/-
  Aggregation.Guest.B1.Place.ArmMuteAll

  Every arm of `open_stacked` is mute but for its `level_queries` calls, and its other callees are not `level_queries`.
-/

module

public import Aggregation.Guest.B1.Place.ArmOkA
public import Aggregation.Guest.B1.Place.ArmOkB
public import Aggregation.Guest.B1.Place.ArmFree0
public import Aggregation.Guest.B1.Place.ArmFree1
public import Aggregation.Guest.B1.Place.ArmFree2
public import Aggregation.Guest.B1.Place.ArmFree3
public import Aggregation.Guest.B1.Place.ArmFree4
public import Aggregation.Guest.B1.Place.ArmFree5
public import Aggregation.Guest.B1.Place.OsMean

/-!
# The arms' callees

* `armMute_all`: the arm `m`'s body is mute in `armS` (`ArmOkA`, `ArmOkB`; the roots by `nwRootsOk`, `ArmFree0` to
  `ArmFree5`);
* `lqNameB_of_kind`, `lqNameB_of_lp`, `lqNameB_of_lr`: a named callee's, a `level_positions`' and a `level_residual`'s ids are not `level_queries`' (`notLq_tables`, by the kernel).
-/

namespace LeanVM.Guest.B1.Arm

open LeanVM.Guest.Core LeanVM.Guest.Memory LeanVM.Guest.B1 LeanVM.Guest.B1.Whir

@[expose] public section

/-- **Every root names an entry of `lqTable` or has no witness hint in its subtree.** -/
theorem nwRootsOk : NwRootsOk := nwRootsOk_of armFreeM0 armFreeM1 armFreeM2 armFreeM3 armFreeM4 armFreeM5

/-- **The arm `m`'s body is mute in `armS`.** -/
theorem armMute_all {m : ℕ} (hm : m < 11) :
    ∃ fn, coreProgram.find? (openStackedName m) = some fn ∧ Stmt.muteList armS fn.body = true := by
  interval_cases m
  · exact armMute_find nwRootsOk armOk0.2
  · exact armMute_find nwRootsOk armOk1.2
  · exact armMute_find nwRootsOk armOk2.2
  · exact armMute_find nwRootsOk armOk3.2
  · exact armMute_find nwRootsOk armOk4.2
  · exact armMute_find nwRootsOk armOk5.2
  · exact armMute_find nwRootsOk armOk6.2
  · exact armMute_find nwRootsOk armOk7.2
  · exact armMute_find nwRootsOk armOk8.2
  · exact armMute_find nwRootsOk armOk9.2
  · exact armMute_find nwRootsOk armOk10.2

/-- **No named callee, `level_positions` or `level_residual` is a `level_queries` specialization**, by the kernel
over the tables' ids. -/
theorem notLq_tables : (∀ e ∈ osKindTable, lqNameB e.1 = false) ∧ (∀ e ∈ lpTable, lqNameB e.1 = false) ∧
    ∀ e ∈ lrTable, lqNameB e.1 = false := by decide +kernel

/-- **A named callee is not `level_queries`.** -/
theorem lqNameB_of_kind {g : FnId} {K : OsKind} (h : osKindOf g = some K) : lqNameB g = false :=
  notLq_tables.1 (g, K) (os_mem_of_lookup osKindTable h)

/-- **`level_positions` is not `level_queries`.** -/
theorem lqNameB_of_lp {g : FnId} {x : FnId × ℕ × ℕ} (he : (g, x) ∈ lpTable) : lqNameB g = false :=
  notLq_tables.2.1 (g, x) he

/-- **`level_residual` is not `level_queries`.** -/
theorem lqNameB_of_lr {g : FnId} {x : ℕ × ℕ × ℕ × FnId × FnId} (he : (g, x) ∈ lrTable) :
    lqNameB g = false :=
  notLq_tables.2.2 (g, x) he

end
end LeanVM.Guest.B1.Arm
