/-
  Rv64mcFaithful.ProofF.Walk.P3Model

  **The Model's facts parts P3 and P4 read** (labels 215 to 431): step 1's result from the run equalities of `RunA`,
  the constraints' count and the grind's bits of a layout `build_layout` made (`2` and `0`), the `some` posts'
  `¬ Fail`, and for each `Err` exit of P3 the Model's `none` without a `walkFail` disjunct (`ErrFin`'s Model half).

  ## Main results

  * `RunA.ann_eq`, `nConstraints_built`, `bitsOf_built`
  * `readOodFail_none`, `not_readOodFail_of_some`, `not_nextScalarsFail_of_some`
  * `errFin_built`, `errFin_stack`, `errFin_commit`, `errFin_ood`, `errFin_vbb`
  * `not_vbbFail_of_some`, `none_of_ann`
-/

import Rv64mcFaithful.ProofF.Walk.Cut
import Rv64mcFaithful.ProofF.Shared.Lemmas.TranscriptFail
import Rv64mcFaithful.ProofF.Bus.Obligations.Defs
import Rv64mcFaithful.ProofF.Walk.Obligations.CutStages

namespace Rv64mc.ProofF.Walk.Cut

open LeanVM.Parameters LeanVM.Protocol.Compile Rv64mc.ProofF.Shared Rv64mc.ProofF.Walk
open Rv64mc.ProofF.Bus.VerifyBusBalance (VerifyBusBalanceFail Then)
open Rv64mc.ProofF.Shared.Contracts (powersP buildLayoutP extendP)

variable {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {v : V}

/-! ## Step 1 -/

/-- **Step 1's run** from `RunA`'s equalities. -/
theorem RunA.ann_eq (h : RunA bc pi pf v) :
    (Model.announcedRust bc).run (walkT0 bc pi pf) = some ((v.l, rowsOf v.ann, rateOf v.ann), v.t1) := by
  obtain ⟨hns, ⟨-, hall, hr1, hr4⟩, hb, ⟨hs1, hs2⟩, -⟩ := h
  simp only [rateOf, rowsOf, lmOf] at hr1 hr4 hb ⊢
  simp only [Model.announcedRust, StateT.run_bind, hns]
  simp only [StateT.run, Model.TM.require, bind, Option.bind, hall, Nat.reduceAdd, hr1, hr4, and_self, ite_true,
    hb, Model.TM.ofOption, pure, StateT.pure, hs1, hs2]

/-- **A layout `build_layout` made has two constraints** (`JUMP`'s). -/
theorem nConstraints_built {n : Nat} {lm : BitVec 64} {rows : List (BitVec 64)} {l : Model.LayoutRust}
    (h : Model.buildLayoutRust n lm rows = some l) : nConstraintsOf l = 2 := by
  rw [nConstraintsOf, Bus.Obligations.buildLayoutRust_tables h]; rfl

/-- **The grind's bits of a layout `build_layout` made are `0`.** -/
theorem bitsOf_built {n : Nat} {lm : BitVec 64} {rows : List (BitVec 64)} {l : Model.LayoutRust}
    (h : Model.buildLayoutRust n lm rows = some l) : bitsOf l = 0 := by
  rw [bitsOf, nConstraints_built h]; decide

/-! ## The `some` posts exclude the panics -/

theorem not_nextScalarsFail_of_some {n : Nat} {t t' : Model.TState} {vs : List E}
    (h : (Model.TM.nextScalars n).run t = some (vs, t')) : ¬ nextScalarsFail n t := fun hf => by
  rw [nextScalarsFail_none n t hf] at h; cases h

/-- **`read_ood`'s panic is a failure of the Model.** -/
theorem readOodFail_none {vars : Nat} {t : Model.TState} (h : readOodFail vars t) :
    (Model.readOodRust vars 15).run t = none := by
  rcases h with h | ⟨t1, h1, z, t2, h2, h3⟩
  · exact bind_none (grindFail_none h)
  · unfold Model.readOodRust
    exact bind_some h1 (bind_some h2 (bind_none (nextScalarFail_none h3)))

theorem not_readOodFail_of_some {vars : Nat} {t t' : Model.TState} {r : List E × E}
    (h : (Model.readOodRust vars 15).run t = some (r, t')) : ¬ readOodFail vars t := fun hf => by
  rw [readOodFail_none hf] at h; cases h

theorem not_vbbFail_of_some {l : Model.LayoutRust} {t t' : Model.TState} {r : Model.BusResultRust}
    (hf : ¬ VerifyBusBalanceFail l bc t) (_h : (Model.verifyBusBalanceRust l bc).run t = some (r, t')) :
    ¬ VerifyBusBalanceFail l bc t := hf

/-! ## The `Err` exits of P3 -/

/-- `verify_execution`'s `none` from step 1's. -/
theorem none_of_ann (h : (Model.announcedRust bc).run (walkT0 bc pi pf) = none) :
    Model.verifyExecutionRust bc pi pf = none := by
  rw [verifyExecutionRust_eq]
  simp only [Model.walkRust, Model.walkBodyRust, StateT.run_bind, h]; rfl

/-- **`build_layout`'s `Err`** (label 323): step 1 fails without a panic. -/
theorem errFin_built {ann : List E} {t1 : Model.TState}
    (hns : (Model.TM.nextScalars 8).run (walkT0 bc pi pf) = some (ann, t1)) (hc : AnnChecks ann)
    (hb : Model.buildLayoutRust bc.len (lmOf ann) (rowsOf ann) = none)
    (hn : ¬ nextScalarsFail 8 (walkT0 bc pi pf)) :
    Model.verifyExecutionRust bc pi pf = none ∧ ¬ walkFail bc pi pf := by
  have ha : (Model.announcedRust bc).run (walkT0 bc pi pf) = none := by
    obtain ⟨-, hall, hr1, hr4⟩ := hc
    simp only [rateOf, rowsOf, lmOf] at hr1 hr4 hb
    simp only [Model.announcedRust, StateT.run_bind, hns]
    simp only [StateT.run, Model.TM.require, bind, Option.bind, hall, Nat.reduceAdd, hr1, hr4, and_self,
      ite_true, hb, Model.TM.ofOption, Model.TM.fail]
  refine ⟨none_of_ann ha, ?_⟩
  rintro (h1 | ⟨_, _, h2, -⟩)
  · exact hn h1
  · rw [ha] at h2; cases h2

/-- **The stack's log out of `16 ..= 30`** (label 327): step 1 fails without a panic. -/
theorem errFin_stack {ann : List E} {t1 : Model.TState} {l : Model.LayoutRust}
    (hns : (Model.TM.nextScalars 8).run (walkT0 bc pi pf) = some (ann, t1)) (hc : AnnChecks ann)
    (hb : Model.buildLayoutRust bc.len (lmOf ann) (rowsOf ann) = some l)
    (hs : ¬ (16 ≤ l.stackLog ∧ l.stackLog ≤ 30))
    (hn : ¬ nextScalarsFail 8 (walkT0 bc pi pf)) :
    Model.verifyExecutionRust bc pi pf = none ∧ ¬ walkFail bc pi pf := by
  have ha : (Model.announcedRust bc).run (walkT0 bc pi pf) = none := by
    obtain ⟨-, hall, hr1, hr4⟩ := hc
    simp only [rateOf, rowsOf, lmOf] at hr1 hr4 hb
    simp only [Model.announcedRust, StateT.run_bind, hns]
    simp only [StateT.run, Model.TM.require, bind, Option.bind, hall, Nat.reduceAdd, hr1, hr4, and_self,
      ite_true, hb, Model.TM.ofOption, pure, StateT.pure, hs, ite_false]
  refine ⟨none_of_ann ha, ?_⟩
  rintro (h1 | ⟨_, _, h2, -⟩)
  · exact hn h1
  · rw [ha] at h2; cases h2

/-- **`next_scalars(2)`'s `Err`** (label 332): the commit fails without a panic. -/
theorem errFin_commit (h : RunA bc pi pf v) (hc : (Model.TM.nextScalars 2).run v.t1 = none)
    (hn : ¬ nextScalarsFail 2 v.t1) :
    Model.verifyExecutionRust bc pi pf = none ∧ ¬ walkFail bc pi pf := by
  have hcm : (Model.TM.commit (Model.stackShape v.l.stackLog v.rate).1
      (Model.stackShape v.l.stackLog v.rate).2).run v.t1 = none := bind_none hc
  refine ⟨by rw [verifyExecutionRust_eq]; simp [Model.walkRust, Model.walkBodyRust, StateT.run_bind, h.ann_eq, hcm], ?_⟩
  rintro (h1 | ⟨a, t1, h2, h3⟩)
  · exact h.ns8F h1
  · rw [h.ann_eq] at h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    rcases h3 with h3 | ⟨_, _, h4, -⟩
    · exact hn h3
    · exact absurd (h4.symm.trans hcm) (by simp)

/-- **`read_ood`'s `Err`** (label 336): the OOD read fails without a panic. -/
theorem errFin_ood (h : RunA bc pi pf v) {root : List (BitVec 8)} {t2 : Model.TState}
    (hcm : (Model.TM.commit (Model.stackShape v.l.stackLog v.rate).1
      (Model.stackShape v.l.stackLog v.rate).2).run v.t1 = some (root, t2))
    (ho : (Model.readOodRust v.l.stackLog 15).run t2 = none) (hn : ¬ readOodFail v.l.stackLog t2)
    (hn2 : ¬ nextScalarsFail 2 v.t1) :
    Model.verifyExecutionRust bc pi pf = none ∧ ¬ walkFail bc pi pf := by
  refine ⟨by rw [verifyExecutionRust_eq]; simp [Model.walkRust, Model.walkBodyRust, StateT.run_bind, h.ann_eq, hcm, ho],
    ?_⟩
  rintro (h1 | ⟨a, t1, h2, h3⟩)
  · exact h.ns8F h1
  · rw [h.ann_eq] at h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    rcases h3 with h3 | ⟨r', t2', h4, h5⟩
    · exact hn2 h3
    · have e := h4.symm.trans hcm
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rcases h5 with h5 | ⟨_, _, h6, -⟩
      · exact hn h5
      · exact absurd (h6.symm.trans ho) (by simp)

/-- **`verify_bus_balance`'s `Err`** (label 340): it fails without a panic. -/
theorem errFin_vbb (h : RunA bc pi pf v) {root : List (BitVec 8)} {t2 t3 : Model.TState} {ood : List E × E}
    (hcm : (Model.TM.commit (Model.stackShape v.l.stackLog v.rate).1
      (Model.stackShape v.l.stackLog v.rate).2).run v.t1 = some (root, t2))
    (ho : (Model.readOodRust v.l.stackLog 15).run t2 = some (ood, t3))
    (hb : (Model.verifyBusBalanceRust v.l bc).run t3 = none) (hn : ¬ VerifyBusBalanceFail v.l bc t3)
    (hn2 : ¬ nextScalarsFail 2 v.t1) :
    Model.verifyExecutionRust bc pi pf = none ∧ ¬ walkFail bc pi pf := by
  refine ⟨by
    rw [verifyExecutionRust_eq]; simp [Model.walkRust, Model.walkBodyRust, StateT.run_bind, h.ann_eq, hcm, ho, hb], ?_⟩
  rintro (h1 | ⟨a, t1, h2, h3⟩)
  · exact h.ns8F h1
  · rw [h.ann_eq] at h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    rcases h3 with h3 | ⟨r', t2', h4, h5⟩
    · exact hn2 h3
    · have e := h4.symm.trans hcm
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rcases h5 with h5 | ⟨o', t3', h6, h7⟩
      · exact not_readOodFail_of_some ho h5
      · have e := h6.symm.trans ho
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        rcases h7 with h7 | ⟨_, _, h8, -⟩
        · exact hn h7
        · exact absurd (h8.symm.trans hb) (by simp)

end Rv64mc.ProofF.Walk.Cut

/-- info: 'Rv64mc.ProofF.Walk.Cut.bitsOf_built' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.bitsOf_built

/-- info: 'Rv64mc.ProofF.Walk.Cut.errFin_vbb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.errFin_vbb

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunA.ann_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.RunA.ann_eq

/-- info: 'Rv64mc.ProofF.Walk.Cut.nConstraints_built' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.nConstraints_built

/-- info: 'Rv64mc.ProofF.Walk.Cut.not_nextScalarsFail_of_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.not_nextScalarsFail_of_some

/-- info: 'Rv64mc.ProofF.Walk.Cut.readOodFail_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.readOodFail_none

/-- info: 'Rv64mc.ProofF.Walk.Cut.not_readOodFail_of_some' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.not_readOodFail_of_some

/-- info: 'Rv64mc.ProofF.Walk.Cut.not_vbbFail_of_some' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.not_vbbFail_of_some

/-- info: 'Rv64mc.ProofF.Walk.Cut.none_of_ann' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.none_of_ann

/-- info: 'Rv64mc.ProofF.Walk.Cut.errFin_built' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.errFin_built

/-- info: 'Rv64mc.ProofF.Walk.Cut.errFin_stack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.errFin_stack

/-- info: 'Rv64mc.ProofF.Walk.Cut.errFin_commit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.errFin_commit

/-- info: 'Rv64mc.ProofF.Walk.Cut.errFin_ood' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.errFin_ood
