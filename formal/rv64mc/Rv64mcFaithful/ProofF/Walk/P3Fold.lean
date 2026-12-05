/-
  Rv64mcFaithful.ProofF.Walk.P3Fold

  **P3's end** (labels 285 to 300): from `S285`, the `BusResult` moved from the slot to `sp + 0x280` (`memcpy` 289 of
  its last 96 bytes, the stores 295 to 297 of its first three words), then the tables' fold (300), its count in `a0`,
  to `C3`.

  ## Main results

  * `segFold`
-/

import Rv64mcFaithful.ProofF.Walk.P3FoldL

namespace Rv64mc.ProofF.Walk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap
open Rv64mc.ProofF.Shared Rv64mc.ProofF.Shared.Contracts LeanVM.Parameters LeanVM.Protocol.Compile
open Rv64mc.ProofF.Bus.VerifyBusBalance
open Rv64mc.GenF.Verifier.Walk (Link tmpl)
open Rv64mc.ProofF.Walk.Cut (C3 Bk)
open Rv64mc.ProofF.Layout.Tables (getMem_sl_ne)

variable {V : Ent} {L : Link} {need : Nat}

/-- **Labels 285 to 300**: from `S285`, the `BusResult`'s move and the tables' fold, to `C3`. -/
theorem segFold (hO : Ok V L need) (hK : ∀ v, K3 V v)
    (v : Cut.V) (k : Bk) (lv : List Hole) (r : Reg → Word) (M : MachineState) (hS : S285 V v k lv r M) :
    At V 570 r M := by
  have hfr := hS.fr
  have hp := hO.fx.ctx.hp
  have hL := hO.fx.hL
  have hfrn := hO.frn
  obtain ⟨nM, hmc, hnM⟩ := hO.callees.memcpy
  obtain ⟨nF, hfo, hnF⟩ := hO.callees.fold
  have h2 : r .x2 = V.sp := hfr.sp.trans hO.sp_eq
  have hWs : WindowsH V.env V.top M := hO.fx.ctx.win.after hfr.code
  have hly := V.env.layout
  have hal16 : V.top.toNat % 16 = 0 := hO.fx.ctx.al
  have hao := V.env.alloc_ok
  unfold AllocEnv.Ok at hao
  have hLA : LayoutAtH M (V.sp + 1264#64) v.l (V.R0 .x11) k.bL := by
    have := hS.layout; unfold Cut.LayAt at this; rwa [hO.sl_eq] at this
  have hLm : ∀ b ∈ k.bL, InHeapB V.env b := fun b hb => (hS.heap.fresh b (by simp [Cut.Bk.toB, hb])).2
  have htab := Bus.Obligations.buildLayoutRust_tables hS.run.a.built
  have stash : True → S285 V v k lv r M := fun _ => hS
  clear hS
  unfold At Layout.Frame.At
  rv_introT h2
  rv_symTH hp stop [602] with [hL, hnM, hnF] using [hmc, hfo v.l.tables]
  all_goals have hS := stash trivial
  · exact hfr.static
  · exact hO.readOk (by decide) (by decide)
  all_goals (have hk1 : ∀ y : Word, (y.toNat < V.env.stackLimit.toNat ∨
                  (V.sp.toNat ≤ y.toNat ∧ (y.toNat < V.sp.toNat + 664 ∨ V.sp.toNat + 760 ≤ y.toNat))) →
                  m1.getMem y = M.getMem y := fun y hy => hret1_14 y fun h => by
                unfold StackW at h; rw [hO.sl_toNat (by decide)] at h
                simp only [show (96#64).toNat = 96 from rfl] at h
                omega)
  all_goals (have hB3 : Multilinear.ExtendClaims.BK M (((m1.setMem (V.sp + 640#64) (r .x18)).setMem
                  (V.sp + 648#64) (r .x9)).setMem (V.sp + 656#64) (r .x8)) k.bL := fun y ⟨b, hb, hm⟩ => by
                have hi := hLm b hb
                unfold InHeapB at hi
                simp only [Hole.Mem, Hole.stop] at hm
                rw [MachineState.getMem_setMem_ne fun he => by
                    have := congrArg BitVec.toNat he; rw [hO.sl_toNat (by decide)] at this; omega,
                  MachineState.getMem_setMem_ne fun he => by
                    have := congrArg BitVec.toNat he; rw [hO.sl_toNat (by decide)] at this; omega,
                  MachineState.getMem_setMem_ne fun he => by
                    have := congrArg BitVec.toNat he; rw [hO.sl_toNat (by decide)] at this; omega]
                exact hk1 y (.inl (by omega)))
  all_goals (obtain ⟨f1, f2, f3, f4⟩ := fold_pre hO hWs hLA hLm htab hB3
                (hk1 _ (.inr ⟨by rw [hO.sl_toNat (by decide)]; omega,
                  .inr (by rw [hO.sl_toNat (by decide)]; omega)⟩))
                (hk1 _ (.inr ⟨by rw [hO.sl_toNat (by decide)]; omega,
                  .inr (by rw [hO.sl_toNat (by decide)]; omega)⟩)))
  · exact f1
  · exact f2
  · exact f3
  · exact f4
  · exact hK v k lv _ _ (fold_c3 hO hS hret1_14 hret1_16 hret1_18 hret2_14 hret2_15 hret2_17 rfl rfl rfl
      (Tactic.rf_get_x2 ..) (Tactic.rf_get_x23 ..) (Tactic.rf_get_x25 ..) (Tactic.rf_get_x26 ..)
      (Tactic.rf_get_x27 ..) (Tactic.rf_get_x21 ..) (Tactic.rf_get_x10 ..))

/-! ## Axioms -/

/-- info: 'Rv64mc.ProofF.Walk.segFold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Rv64mc.ProofF.Walk.segFold

end Rv64mc.ProofF.Walk
