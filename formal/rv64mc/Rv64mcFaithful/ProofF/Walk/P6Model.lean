/-
  Rv64mcFaithful.ProofF.Walk.P6Model

  **The Model's facts part P6 reads** (labels 586 to 639, 823 to 839): `table_sumcheck`'s `Err` as the Model's
  `none` without a `walkFail` disjunct (`ErrFin`'s Model half, from `RunG` and `TableSumcheckFail`'s exclusion), and
  the six tables of a run past step 1.

  ## Main results

  * `RunG.setTs6`, `RunG.tablePhase_none`, `errFin_ts6`, `RunA.tables_length6`
-/

import Rv64mcFaithful.ProofF.Walk.P3Model

namespace Rv64mc.ProofF.Walk.Cut

open LeanVM.Parameters LeanVM.Protocol.Compile Rv64mc.ProofF.Shared Rv64mc.ProofF.Walk
open Rv64mc.ProofF.Bus.VerifyBusBalance (VerifyBusBalanceFail Then)
open Rv64mc.ProofF.Bus.TableSumcheck (TableSumcheckFail)

variable {bc : Model.BytecodeRust} {pi : List (BitVec 8)} {pf : Proof} {v : V}

/-- A layout `build_layout` made has six tables. -/
theorem RunA.tables_length6 (h : RunA bc pi pf v) : v.l.tables.length = 6 := by
  rw [h.layoutOk.tables]; rfl

/-- **Steps 1 to 4's grind, `xi` and the target** do not read the evaluations or the transcript after them. -/
theorem RunG.setTs6 (h : RunG bc pi pf v) (evs : List (List E × List E)) (t5 : Model.TState) :
    RunG bc pi pf { v with evs := evs, t5 := t5 } :=
  ⟨⟨⟨h.b.a.ns, h.b.a.checks, h.b.a.built, h.b.a.stk, h.b.a.ns8F⟩, h.b.commit, h.b.ood, h.b.vbb, h.b.ns2F, h.b.oodF,
    h.b.vbbF⟩, h.grind, h.sample, h.dot, h.grindF⟩

/-- **Step 4 fails** where `table_sumcheck` does, past the grind, `xi` and the target. -/
theorem RunG.tablePhase_none (h : RunG bc pi pf v)
    (hts : (Model.tableSumcheckRust v.l.tables v.l.tableLogHeights v.bus.forms
      ((xiPowers v.l v.xi).take (nConstraintsOf v.l)) ((xiPowers v.l v.xi).drop (nConstraintsOf v.l)) v.bus.point
      v.target).run v.tx = none) :
    (Model.tablePhaseRust v.l v.bus).run v.t4 = none := by
  obtain ⟨-, hg, hs, hd, -⟩ := h
  unfold Model.tablePhaseRust
  simp only [bitsOf, xiPowers, nConstraintsOf] at hg hd hts
  simp only [StateT.run_bind, hg, Option.bind_eq_bind, Option.bind_some, hs, hd]
  exact hts

/-- **`table_sumcheck`'s `Err`** (label 590): step 4 fails without a panic. -/
theorem errFin_ts6 (h : RunG bc pi pf v)
    (hts : (Model.tableSumcheckRust v.l.tables v.l.tableLogHeights v.bus.forms
      ((xiPowers v.l v.xi).take (nConstraintsOf v.l)) ((xiPowers v.l v.xi).drop (nConstraintsOf v.l)) v.bus.point
      v.target).run v.tx = none)
    (hn : ¬ TableSumcheckFail v.l.tables v.l.tableLogHeights v.bus.forms
      ((xiPowers v.l v.xi).drop (nConstraintsOf v.l)) v.target v.tx) :
    Model.verifyExecutionRust bc pi pf = none ∧ ¬ walkFail bc pi pf := by
  have hb := h.b
  have htp := h.tablePhase_none hts
  refine ⟨by
    rw [verifyExecutionRust_eq]
    simp [Model.walkRust, Model.walkBodyRust, StateT.run_bind, hb.a.ann_eq, hb.commit, hb.ood, hb.vbb, htp], ?_⟩
  rintro (h1 | ⟨a, t1, h2, h3⟩)
  · exact hb.a.ns8F h1
  · rw [hb.a.ann_eq] at h2
    simp only [Option.some.injEq, Prod.mk.injEq] at h2
    obtain ⟨rfl, rfl⟩ := h2
    rcases h3 with h3 | ⟨r', t2', h4, h5⟩
    · exact hb.ns2F h3
    · have e := h4.symm.trans hb.commit
      simp only [Option.some.injEq, Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      rcases h5 with h5 | ⟨o', t3', h6, h7⟩
      · exact hb.oodF h5
      · have e := h6.symm.trans hb.ood
        simp only [Option.some.injEq, Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        rcases h7 with h7 | ⟨b', t4', h8, h9⟩
        · exact hb.vbbF h7
        · have e := h8.symm.trans hb.vbb
          simp only [Option.some.injEq, Prod.mk.injEq] at e
          obtain ⟨rfl, rfl⟩ := e
          rcases h9 with h9 | ⟨_, _, h10, -⟩
          · rcases h9 with h9 | ⟨u, tg', hg', xi', tx', hs', h11⟩
            · exact h.grindF h9
            · have e := hg'.symm.trans h.grind
              simp only [Option.some.injEq, Prod.mk.injEq] at e
              obtain ⟨-, rfl⟩ := e
              have e := hs'.symm.trans h.sample
              simp only [Option.some.injEq, Prod.mk.injEq] at e
              obtain ⟨rfl, rfl⟩ := e
              have hd := h.dot
              simp only [xiPowers, nConstraintsOf] at hd hn
              dsimp only at h11
              simp only [nConstraintsOf] at h11
              rcases h11 with h11 | ⟨tgt, h12, h13⟩
              · rw [hd] at h11; cases h11
              · rw [hd, Option.some.injEq] at h12
                subst h12
                exact hn h13
          · exact absurd (h10.symm.trans htp) (by simp)

end Rv64mc.ProofF.Walk.Cut

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunA.tables_length6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.RunA.tables_length6

/-- info: 'Rv64mc.ProofF.Walk.Cut.RunG.setTs6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.RunG.setTs6

/--
info: 'Rv64mc.ProofF.Walk.Cut.RunG.tablePhase_none' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.RunG.tablePhase_none

/-- info: 'Rv64mc.ProofF.Walk.Cut.errFin_ts6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.Cut.errFin_ts6
