/-
  Rv64mcFaithful.ProofF.Walk.P6Run

  **P6's `Ok` run** (labels 586 to 638): from `C5` at `table_sumcheck`'s `Ok`, the stores of labels 591 to 630
  symbolically executed and read back, to `C6` at table `0` (`c6_of`). The run calls nothing: it has no stop site.

  ## Main results

  * `gcb_eq6`, `seg6K`
-/

import Rv64mcFaithful.ProofF.Walk.P6Ok

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters
open Rv64mc.GenF.Verifier.Walk (Link tmpl)

variable {V : Ent} {L : Link} {need : Nat}

/-- `GLOBAL_COLUMN_BASES`, the immediates of labels 615 to 625. -/
theorem gcb_eq6 : Model.globalColumnBasesRust = [5, 18, 31, 38, 52, 66] := by decide +kernel

-- The symbolic run of labels 586 to 638 and the read-backs of its stores through the chain of 24 slot stores.
set_option maxHeartbeats 215000 in
set_option rv_sym.heap true in
/-- **Labels 586 to 638**: from `C5` at `table_sumcheck`'s `Ok`, to `C6` at table `0`; the `Err` branch (label 590)
is refuted by the six tables' count in the slot. -/
theorem seg6K (hO : Ok V L need) (hK : ∀ v, K6 V v 0) {v : Cut.V} {k : Cut.Bk} {lv : List Hole}
    {r : Reg → Word} {M : MachineState} (hC : V.on Cut.C5 lv r M v k) {evs : List (List E × List E)}
    {t5 : Model.TState}
    (hts : (Model.tableSumcheckRust v.l.tables v.l.tableLogHeights v.bus.forms
      ((Cut.xiPowers v.l v.xi).take (nConstraintsOf v.l)) ((Cut.xiPowers v.l v.xi).drop
        (nConstraintsOf v.l)) v.bus.point v.target).run v.tx = some (evs, t5)) :
    At V 1172 r M := by
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have h2 : r .x2 = V.sp := hC.hd.fr.sp.trans hO.sp_eq
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hC.hd.fr.code
  have hfrn := hO.frn
  have h418 : M.getMem (V.sp + 1048#64) = 6#64 := by
    have h := hC.result
    rw [hts] at h
    rw [← hO.sl_eq, h.2.1, hC.model.b.a.tables_length6]
  unfold At Layout.Frame.At
  rv_introT h2
  rv_symTH hp stop [1278, 1646] with [hL]
  · exact absurd (h418.symm.trans hc) (by decide)
  have hsp : V.sp.toNat + 0x620 ≤ 2 ^ 64 := by omega
  refine c6_of hO hK hC hts ?_ (by simp only [MachineState.code_setMem]) rfl rfl
    (by rw [hO.sl_eq]; rfl) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?sB ?_ ?_
  case sB =>
    intro j hj
    rw [gcb_eq6]
    interval_cases j <;> simp (disch := decide) only [hO.sl_eq, gm_sl6 hsp, ↓reduceIte, Nat.reduceEqDiff,
      Nat.reduceMul, Nat.reduceAdd, List.getD_cons_zero, List.getD_cons_succ]
  · iterate 24 refine Rv64mc.FrameW.setMem ?_ (by unfold W6; exact ⟨_, by simp [S6], rfl⟩)
    exact Rv64mc.FrameW.refl _ _
  all_goals simp (disch := decide) only [hO.sl_eq, gm_sl6 hsp, ↓reduceIte, Nat.reduceEqDiff]

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.gcb_eq6' depends on axioms: [propext] -/
#guard_msgs in #print axioms gcb_eq6

/-- info: 'Rv64mc.ProofF.Walk.seg6K' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms seg6K

end Rv64mc.ProofF.Walk
