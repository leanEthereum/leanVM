/-
  Rv64mcFaithful.ProofF.Walk.Obligations.CutStages

  **Proof-help facts on `walk`'s run records for the walk cuts**: the stages `stA` to `stE` at a run record's
  values, `walkCosts`' entries at the earliest record that pins each, the drifts' step, the OOD point's length and
  the tables' evaluations' count. Neutral: it imports no completeness module (`Rv64mc/Model/Complete`) and no
  `BoolVerdict` obligation module, so the safety, `BoolVerdict` and budget obligations may all import it.

  The definitions it reads: the run records `V`, `RunA` to `RunR` (`Walk/Cut.lean`), the stages, the costs and
  `spentTo` (`Walk/Stages.lean`, `Walk/Cut.lean`).

  ## Main results

  * `RunA.layoutOk`: the layout of a run past step 1 is `LayoutOk`
  * `RunA.evs_length`: `table_sumcheck` on a built layout returns six evaluations
  * `readOod_length`, `readOod_length_lt`, `RunB.ood_length`: `read_ood`'s point has `vars` coordinates
  * `RunA.stA_eq`, `RunB.stB_eq`, `RunC.tablePhase_eq`, `RunC.stC_eq`, `RunK.stD_eq`, `RunR.stE_eq`
  * `walkCosts_length`, `spentTo_succ`, `walkCosts_lt_length`, `walkCosts_getElem` (the form `budget_call` reads)
  * `walkCosts_get0` to `walkCosts_get2`, `RunA.walkCosts_get3` to `RunR.walkCosts_get11`
-/

import Rv64mcFaithful.ProofF.Walk.Cut
import Rv64mcFaithful.ProofF.Walk.Obligations.LayoutColumns

namespace Rv64mc.ProofF.Walk.Cut

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff LeanVM.Parameters LeanVM.Protocol.Compile
  LeanVM.Protocol.Verifier Rv64mc.ProofF.Shared Rv64mc.ProofF.Walk
open Rv64mc.ProofF.Shared.Contracts (powersP buildLayoutP extendP)
open Rv64mc.ProofF.Bus.VerifyBusBalance (vbbP)
open Rv64mc.ProofF.Bus.TableSumcheck (tableSumcheckP)
open Rv64mc.ProofF.Keccak.VerifyKeccak (vkP)
open Rv64mc.ProofF.Whir.StackedOpening (vsoP)

/-! ## Proofs -/

variable {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {v : V}

/-! ## Item 1: the tables' evaluations -/

/-- `table_sumcheck` returns one row per table and height. -/
theorem returns_tableSumcheck_length (tables : List Model.TableRust) (heights : List Nat)
    (forms : List (List Form)) (cp fp ep : List E) (target : E) :
    Model.Returns (Model.tableSumcheckRust tables heights forms cp fp ep target)
      fun evs => evs.length = (tables.zip heights).length := by
  unfold Model.tableSumcheckRust
  refine Model.Returns.bindAll fun _ => ?_
  refine Model.Returns.bind (Layout.returns_mapM_idx _ (fun _ _ => True)
    (fun _ => Model.Returns.true _) _) fun rows hrows => ?_
  exact Model.Returns.bindAll fun _ => Model.Returns.pure hrows.1

/-- **The layout of a run past step 1** is `LayoutOk`: `build_layout` made it from six rows. -/
theorem RunA.layoutOk (h : RunA bc pi pf v) :
    Layout.LayoutOk v.l (Model.columnKappasRust Model.tablesRust v.l.logMemory v.l.logBytecode
      v.l.tableLogHeights) :=
  Layout.layoutOk h.built (by simp [rowsOf, h.checks.1])

/-- **`table_sumcheck` on a layout `build_layout` made returns six evaluations**, one per table. -/
theorem RunA.evs_length (h : RunA bc pi pf v) {forms : List (List Form)} {cp fp ep : List E} {target : E}
    {t t' : Model.TState} {evs : List (List E × List E)}
    (hts : (Model.tableSumcheckRust v.l.tables v.l.tableLogHeights forms cp fp ep target).run t =
      some (evs, t')) :
    evs.length = 6 := by
  have hok := h.layoutOk
  rw [returns_tableSumcheck_length _ _ _ _ _ _ _ t evs t' hts, hok.tables, List.length_zip, hok.heights]
  rfl

/-! ## Item 2: the OOD point -/

/-- **`read_ood`'s point has `vars` coordinates.** -/
theorem readOod_length {n : Nat} {t t' : Model.TState} {ood : List E × E}
    (h : (Model.readOodRust n 15).run t = some (ood, t')) : ood.1.length = n :=
  Layout.returns_readOod n t ood t' h

/-- `read_ood`'s point, at most `30` coordinates, has fewer than `2^32`. -/
theorem readOod_length_lt {n : Nat} {t t' : Model.TState} {ood : List E × E}
    (h : (Model.readOodRust n 15).run t = some (ood, t')) (hn : n ≤ 30) : ood.1.length < 2 ^ 32 := by
  rw [readOod_length h]; omega

/-- **The OOD point of a run past step 3** has `stack_log` coordinates, fewer than `2^32`. -/
theorem RunB.ood_length (h : RunB bc pi pf v) : v.ood.1.length = v.l.stackLog ∧ v.ood.1.length < 2 ^ 32 :=
  ⟨readOod_length h.ood, readOod_length_lt h.ood h.a.stk.2⟩

/-! ## Item 3(a): the stages -/

/-- A `require` whose condition holds passes and keeps the transcript. -/
private theorem run_require_pos {c : Prop} [Decidable c] (hc : c) (t : Model.TState) :
    (Model.TM.require c).run t = some ((), t) := by
  simp [Model.TM.require, StateT.run, hc]

/-- `?` on a `some` passes and keeps the transcript. -/
private theorem run_ofOption_some {α : Type} (a : α) (t : Model.TState) :
    (Model.TM.ofOption (some a)).run t = some (a, t) :=
  rfl

/-- **Through step 1** at a run record's values: the layout, the table rows, the rate, `t1`. -/
theorem RunA.stA_eq (h : RunA bc pi pf v) : stA bc pi pf = some ((v.l, rowsOf v.ann, rateOf v.ann), v.t1) := by
  obtain ⟨hns, ⟨-, hall, hr1, hr4⟩, hb, hstk, -⟩ := h
  unfold stA Model.announcedRust
  simp only [rateOf, lmOf, rowsOf] at hr1 hr4 hb ⊢
  simp only [StateT.run_bind, show (2 + 6 : Nat) = 8 from rfl, show (1 + 6 : Nat) = 7 from rfl, hns,
    Option.bind_eq_bind, Option.bind_some, run_require_pos hall, hb, run_ofOption_some, run_require_pos hstk,
    StateT.run_pure, Option.pure_def]
  rw [run_require_pos (c := 1#64 ≤ (Model.limbs (v.ann.getD (1 + 6) 0)).1 ∧
    (Model.limbs (v.ann.getD (1 + 6) 0)).1 ≤ 4#64) ⟨hr1, hr4⟩]
  rfl

/-- **Through step 3** at a run record's values. -/
theorem RunB.stB_eq (h : RunB bc pi pf v) :
    stB bc pi pf = some ((v.l, rowsOf v.ann, rateOf v.ann), v.root, v.ood, v.bus, v.t4) := by
  unfold stB
  rw [h.a.stA_eq]
  simp only [Option.bind_some]
  rw [show (rateOf v.ann).toNat = v.rate from rfl, h.commit]
  simp only [Option.bind_some]
  rw [h.ood]
  simp only [Option.bind_some]
  rw [h.vbb]
  rfl

/-- **Step 4** (`tablePhaseRust`) is the record's grind, `xi`, target and `table_sumcheck`. -/
theorem RunC.tablePhase_eq (h : RunC bc pi pf v) :
    (Model.tablePhaseRust v.l v.bus).run v.t4 = some (v.evs, v.t5) := by
  obtain ⟨⟨-, hg, hs, hd, -⟩, hts, -, -⟩ := h
  unfold Model.tablePhaseRust
  simp only [bitsOf, xiPowers, nConstraintsOf] at hg hd hts
  simp only [StateT.run_bind, hg, Option.bind_eq_bind, Option.bind_some, hs, hd, run_ofOption_some, hts]

/-- **Through step 4** at a run record's values. -/
theorem RunC.stC_eq (h : RunC bc pi pf v) :
    stC bc pi pf = some ((v.l, rowsOf v.ann, rateOf v.ann), v.root, v.ood, v.bus, v.evs, v.t5) := by
  unfold stC
  rw [h.g.b.stB_eq]
  simp only [Option.bind_some]
  rw [h.tablePhase_eq]
  rfl

/-- **Through step 6** at a run record's values. -/
theorem RunK.stD_eq (h : RunK bc pi pf v) :
    stD bc pi pf = some ((v.l, rowsOf v.ann, rateOf v.ann), v.root, v.ood, v.bus, v.evs, v.pcs, v.ko, v.t7) := by
  unfold stD
  rw [h.p.c.stC_eq]
  simp only [Option.bind_some]
  rw [h.p.pub]
  simp only [Option.bind_some]
  rw [h.keccak]
  rfl

/-- **What `verify_stacked_opening` is called with** at a run record's values. -/
theorem RunR.stE_eq (h : RunR bc pi pf v) : stE bc pi pf = some (v.l, v.rate, v.claims, v.scs) := by
  unfold stE
  rw [h.k.stD_eq]
  simp only [Option.bind_some]
  rw [h.ring]
  simp only [Option.bind_some]
  rw [h.q]
  rfl

/-! ## Item 3(b): the costs -/

/-- `walkCosts` has twelve entries. -/
theorem walkCosts_length : (walkCosts bc pi pf).length = 12 := rfl

/-- **The drifts' step**: passing entry `j` adds its drift. -/
theorem spentTo_succ {j p d : Nat} (h : (walkCosts bc pi pf)[j]? = some (p, d)) :
    spentTo bc pi pf (j + 1) = spentTo bc pi pf j + d := by
  unfold spentTo
  rw [List.take_add_one, h]
  simp

/-- An entry that `walkCosts` has lies within its length. -/
theorem walkCosts_lt_length {j p d : Nat} (h : (walkCosts bc pi pf)[j]? = some (p, d)) :
    j < (walkCosts bc pi pf).length :=
  (List.getElem?_eq_some_iff.mp h).1

/-- **An entry in the form `budget_call` reads**, from its `[j]?` form. -/
theorem walkCosts_getElem {j p d : Nat} (h : (walkCosts bc pi pf)[j]? = some (p, d)) :
    (walkCosts bc pi pf)[j]'(walkCosts_lt_length h) = (p, d) :=
  (List.getElem?_eq_some_iff.mp h).2

/-- Entry 0: `walk`'s own buffers. -/
theorem walkCosts_get0 : (walkCosts bc pi pf)[0]? = some (walkOwnP bc pi pf, walkOwnP bc pi pf) := rfl

/-- Entry 1: `next_scalars(8)`. -/
theorem walkCosts_get1 : (walkCosts bc pi pf)[1]? = some (collectP 8, collectP 8) := rfl

/-- Entry 2: `build_layout`. -/
theorem walkCosts_get2 : (walkCosts bc pi pf)[2]? = some (buildLayoutP, buildLayoutP) := rfl

/-- Entry 3, past step 1: `next_scalars(2)`. -/
theorem RunA.walkCosts_get3 (h : RunA bc pi pf v) : (walkCosts bc pi pf)[3]? = some (collectP 2, collectP 2) := by
  simp [walkCosts, h.stA_eq]

/-- Entry 4, past step 1: `read_ood`. -/
theorem RunA.walkCosts_get4 (h : RunA bc pi pf v) :
    (walkCosts bc pi pf)[4]? = some (readOodP v.l.stackLog, readOodP v.l.stackLog) := by
  simp [walkCosts, h.stA_eq]

/-- Entry 5, past step 1: `verify_bus_balance`. -/
theorem RunA.walkCosts_get5 (h : RunA bc pi pf v) : (walkCosts bc pi pf)[5]? = some (vbbP v.l bc, vbbP v.l bc) := by
  simp [walkCosts, h.stA_eq]

/-- Entry 6, past step 3: `powers`. -/
theorem RunB.walkCosts_get6 (h : RunB bc pi pf v) :
    (walkCosts bc pi pf)[6]? = some (powersP (nConstraintsOf v.l + 3), powersP (nConstraintsOf v.l + 3)) := by
  simp [walkCosts, h.stB_eq]

/-- Entry 7, past step 3: `table_sumcheck`. -/
theorem RunB.walkCosts_get7 (h : RunB bc pi pf v) :
    (walkCosts bc pi pf)[7]? = some (tableSumcheckP v.l.tables v.l.tableLogHeights v.bus.forms,
      tableSumcheckP v.l.tables v.l.tableLogHeights v.bus.forms) := by
  simp [walkCosts, h.stB_eq]

/-- Entry 8, past step 4: `verify_keccak`. -/
theorem RunC.walkCosts_get8 (h : RunC bc pi pf v) :
    (walkCosts bc pi pf)[8]? = some (vkP v.l.keccak.logSteps, vkP v.l.keccak.logSteps) := by
  simp [walkCosts, h.stC_eq]

/-- Entry 9, past step 6: `ring_switch`. -/
theorem RunK.walkCosts_get9 (h : RunK bc pi pf v) :
    (walkCosts bc pi pf)[9]? = some (ringSwitchP v.ko.inputs.2.length, ringSwitchD) := by
  simp [walkCosts, h.stD_eq]

/-- Entry 10, past step 7: `extend_desugared`. -/
theorem RunR.walkCosts_get10 (h : RunR bc pi pf v) :
    (walkCosts bc pi pf)[10]? = some (extendP v.l v.claims 1 1, extendP v.l v.claims 1 1) := by
  simp [walkCosts, h.stE_eq]

/-- Entry 11, past step 7: `verify_stacked_opening`, drift `0`. -/
theorem RunR.walkCosts_get11 (h : RunR bc pi pf v) :
    (walkCosts bc pi pf)[11]? = some (vsoP v.l.stackLog v.rate v.scs, 0) := by
  simp [walkCosts, h.stE_eq]

/-! ## Axioms -/

/--
info: 'Rv64mc.ProofF.Walk.Cut.returns_tableSumcheck_length' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms returns_tableSumcheck_length

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunA.layoutOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RunA.layoutOk

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunA.evs_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RunA.evs_length

/-- info: 'Rv64mc.ProofF.Walk.Cut.readOod_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms readOod_length

/-- info: 'Rv64mc.ProofF.Walk.Cut.readOod_length_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms readOod_length_lt

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunB.ood_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RunB.ood_length

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunA.stA_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RunA.stA_eq

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunB.stB_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RunB.stB_eq

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunC.tablePhase_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RunC.tablePhase_eq

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunC.stC_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RunC.stC_eq

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunK.stD_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RunK.stD_eq

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunR.stE_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RunR.stE_eq

/-- info: 'Rv64mc.ProofF.Walk.Cut.walkCosts_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms walkCosts_length

/-- info: 'Rv64mc.ProofF.Walk.Cut.spentTo_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms spentTo_succ

/-- info: 'Rv64mc.ProofF.Walk.Cut.walkCosts_lt_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms walkCosts_lt_length

/-- info: 'Rv64mc.ProofF.Walk.Cut.walkCosts_getElem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms walkCosts_getElem

/-- info: 'Rv64mc.ProofF.Walk.Cut.walkCosts_get0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms walkCosts_get0

/-- info: 'Rv64mc.ProofF.Walk.Cut.walkCosts_get1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms walkCosts_get1

/-- info: 'Rv64mc.ProofF.Walk.Cut.walkCosts_get2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms walkCosts_get2

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunA.walkCosts_get3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RunA.walkCosts_get3

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunA.walkCosts_get4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RunA.walkCosts_get4

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunA.walkCosts_get5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RunA.walkCosts_get5

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunB.walkCosts_get6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RunB.walkCosts_get6

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunB.walkCosts_get7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RunB.walkCosts_get7

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunC.walkCosts_get8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RunC.walkCosts_get8

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunK.walkCosts_get9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RunK.walkCosts_get9

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunR.walkCosts_get10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RunR.walkCosts_get10

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunR.walkCosts_get11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms RunR.walkCosts_get11

end Rv64mc.ProofF.Walk.Cut
