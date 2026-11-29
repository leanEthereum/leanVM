/-
  Aggregation.Guest.B1.Place.ArmData

  The decided facts of `open_stacked`'s placed lift at every arm and rate.
-/

module

public import Aggregation.Guest.B1.Place.ArmDataBody0
public import Aggregation.Guest.B1.Place.ArmDataBody1
public import Aggregation.Guest.B1.Place.ArmDataBody2
public import Aggregation.Guest.B1.Place.ArmDataBody3
public import Aggregation.Guest.B1.Place.ArmDataLv0
public import Aggregation.Guest.B1.Place.ArmDataLv1

/-!
# The arms' decided facts

`armBody_ok`, `armLv_ok`: `BodyOk` and `LvFacts` (`ArmDataDefs`) at every arm `m < 11` and rate
`ri < 4`, from the kernel's checks, one per arm, in modules of their own (`ArmDataBody{k}`,
`ArmDataLv{k}`): one check of all the arms at once holds too much memory, and in one module they
run one after another.
-/

namespace LeanVM.Guest.B1.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.B1.Whir

@[expose] public section

/-- **Every arm's body has its decided facts at every rate** (a kernel check per arm: all at once
hold too much memory). -/
theorem armBody_ok {m : ℕ} (ri : ℕ) (hm : m < 11) : BodyOk (osCfgR m ri) := by
  rw [bodyOk_rate]
  interval_cases m
  exacts [armBody_0, armBody_1, armBody_2, armBody_3, armBody_4, armBody_5, armBody_6, armBody_7,
    armBody_8, armBody_9, armBody_10]

theorem armLv_all : ∀ m < 11, ∀ ri < 4, ∀ l < (osCfgR m ri).levels.length, LvFacts (osCfgR m ri) l := by
  intro m hm
  interval_cases m
  exacts [armLv_0, armLv_1, armLv_2, armLv_3, armLv_4, armLv_5, armLv_6, armLv_7, armLv_8, armLv_9,
    armLv_10]

/-- **Every arm's levels have their decided facts at every rate.** -/
theorem armLv_ok {m ri : ℕ} (hm : m < 11) (hri : ri < 4) :
    ∀ l < (osCfgR m ri).levels.length, LvFacts (osCfgR m ri) l :=
  armLv_all m hm ri hri

end
end LeanVM.Guest.B1.Arm
