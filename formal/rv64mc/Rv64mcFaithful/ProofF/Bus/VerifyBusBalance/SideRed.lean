/-
  Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideRed

  **Part B36's tail** (wave B2), labels 2886 to 2929: the product's reduction added to the partial total, the block
  counter raised, the side and the count reloaded; to `BInv (j + 1)` at 2930, or to `BOut` at 3313 after the side's
  last block.

  ## Main results

  * `limbs_add_one`: the limbs of a value plus one
  * `Vx.b36_red`: the run
-/

import Rv64mcFaithful.ProofF.Bus.VerifyBusBalance.SideEv

namespace Rv64mc.ProofF.Bus.VerifyBusBalance.Blk

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Heap Rv64mc.Heap.Llff Rv64mc.ProofF.Heap Rv64mc.ProofF.Shared
open LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.GenF.Verifier.Bus.VerifyBusBalance (Link tmpl)
open Rv64mc.ProofF.Bus.VerifyBusBalance
open Rv64mc.ProofF.Bus.VerifyBusBalance.Bf (Core)
open Rv64mc.ProofF.Layout.FormEval (FormFail)
open Rv64mc.Spec.Field (lo128 hi128)

variable {env : EnvH} {l : Model.LayoutRust} {bc : Model.BytecodeRust} {t : Model.TState} {bs live0 : List Hole}
  {τ0 : Nat} {R0 : Reg → Word} {m0 : MachineState} {live : List Hole} {regs : Reg → Word} {m : MachineState}
  {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} {need : Nat} {Q : State rvIsa → Prop} {ret top : Word}
  {rest : List Frame} {bl bbs : List Hole}

/-- The limbs of a value plus one: the low limb's bit `0` flipped. -/
theorem limbs_add_one (v : E) : Model.limbs (v + 1) = ((Model.limbs v).1 ^^^ 1#64, (Model.limbs v).2) := by
  rw [← Model.eAdd_eq, Model.limbs_one]
  simp [Model.eAdd, Model.eOne]

set_option maxRecDepth 16384 in
/-- **Labels 2886 to 2929**: from `Core` with nothing left to free, block `j`'s counter and the partial total's high
word in the frame and `PR` in the registers; the reduction, to `BInv (j + 1)` at 2930 or `BOut` at 3313. -/
theorem Vx.b36_red (V : Vx env p i L need Q ret top rest l bc t bs bl bbs live0 τ0 R0 m0)
    {bL wb bp bm bk bb : List Hole} {bfs : List (List Hole)} {bfm bt bfb : List Hole} {B : Bcv} {tb : Model.TState}
    {fp0 fp1 : List E} {k : Nat} {fs : List (List Form)} {ts : List E} {S : SideVals} {j : Nat} {b : BusBlock}
    {fj : List (List Form)} {pr : E} {liveE : List Hole} {regsE : Reg → Word} {mE : MachineState}
    (hE : EvCall env l t bs live0 R0 m0 τ0 liveE regsE mE bc bL wb bp bm bk bb bfs bfm bt bfb B tb fp0 fp1 k fs ts S j
      b fj pr)
    (hnf : ¬ FormFail (Model.blockFormRust b (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
      (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2) (l.tables.getD b.owner default).padding)
    (h : Core env l bs live0 R0 m0 τ0 live regs m bc bL wb bp bm bk bb bfs bfm bt [] B tb fp0 fp1 k ts S
      (blocksTo l B.mid.pt k (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
        (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2 S (sideBlocks l k) fs (j + 1)).1 (capsTo l k (j + 1))
      (blocksP k ((sideBlocks l k).take (j + 1) |>.foldl (blockStep k) (fcAt l k)) ((sideBlocks l k).drop (j + 1)) +
        alignSize (4 * GenF.Layouts.E.byteSize)))
    (h190 : m.getMem (spOf R0 + 0x190#64) = BitVec.ofNat 64 j)
    (h188 : m.getMem (spOf R0 + 0x188#64) = (Model.limbs pr).2)
    (hPR : PR (Model.limbs (S.tsel.getD j 0 * Model.paddingWeightRust (B.mid.pt.take b.logRows)
        (BitVec.ofNat 64 b.rows)))
      ((Model.limbs (Model.formEvaluateRust (Model.blockFormRust b (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
        (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2) (l.tables.getD b.owner default).padding)).1 ^^^ 1#64,
        (Model.limbs (Model.formEvaluateRust (Model.blockFormRust b (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.1
        (sideArgs l B.mid.w B.mid.b fp0 fp1 k).2.2.2.2) (l.tables.getD b.owner default).padding)).2) pr regs)
    (k1 : ∀ live' regs' m' bfm' fj' pr', BInv env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm'
      bt B tb fp0 fp1 k fs ts S (j + 1) fj' pr' → Run p i Q ret top rest m0 5860 regs' m')
    (k2 : ∀ live' regs' m' bfm' fn pr', BOut env l t bs live0 R0 m0 τ0 live' regs' m' bc bL wb bp bm bk bb bfs bfm' bt
      B tb fp0 fp1 k fs ts S fn pr' → Run p i Q ret top rest m0 6626 regs' m') :
    Run p i Q ret top rest m0 5772 regs m := by
  intro hcd
  have hw : WindowsH env top m := V.win.after hcd
  have hp := V.hp
  have hL := V.hL
  have hs := V.sp_toNat
  have hlim := V.lim
  have hwt := V.win.top_le
  have e190 : spOf R0 + 0x190#64 = top + 18446744073709550528#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e188 : spOf R0 + 0x188#64 = top + 18446744073709550520#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e148 : spOf R0 + 0x148#64 = top + 18446744073709550456#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have e138 : spOf R0 + 0x138#64 = top + 18446744073709550440#64 := by rw [V.sp_eq, BitVec.add_assoc]; rfl
  have g190 := h190; rw [e190] at g190
  have g188 := h188; rw [e188] at g188
  have g148 := h.loop.words.1; rw [e148] at g148
  have g138 := h.loop.words.2.1; rw [e138] at g138
  have hj := hE.blk.2
  have hn64 : min S.tsel.length (sideBlocks l k).length < 2 ^ 64 :=
    lt_of_le_of_lt (Nat.min_le_left ..) (lt_of_le_of_lt h.loop.tsel_cap (BitVec.isLt _))
  have hiff : BitVec.ofNat 64 (j + 1) = BitVec.ofNat 64 (min S.tsel.length (sideBlocks l k).length) ↔
      j + 1 = min S.tsel.length (sideBlocks l k).length := by
    constructor
    · intro e
      have := congrArg BitVec.toNat e
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hn64] at this
    · intro e; rw [e]
  obtain ⟨p8, p25, p18, p21, p24, p22, p20⟩ := hPR
  have hR : regs .x2 = top + 18446744073709550128#64 := h.fr.sp.trans V.sp_eq
  rv_introT hR
  rv_symTH hp stop [5860, 6626] with [hL]
  all_goals rw [g190, g138, ← BitVec.ofNat_add, hiff] at hc
  · refine k2 _ _ _ _ _ _ (bout_of_core hE hnf (core_regs h ((Tactic.rf_get_x2 ..).trans hR_1.symm)
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)) ((Tactic.rf_get_x24 ..).trans g148)
      ((Tactic.rf_get_x23 ..).trans (by rw [g190, ← BitVec.ofNat_add])) hc ?_) hcd
    rw [prNext, ← Model.eAdd_eq, ← Model.eMul_eq, limbs_add_one, eMul_eq_halves']
    simp only [Tactic.rf_get_x13, Tactic.rf_get_x25, p8, p25, p18, p21, p24, p22, p20, g188, Model.eAdd,
      Prod.mk.injEq]
    constructor <;> field_norm <;> ac_rfl
  · refine k1 _ _ _ _ _ _ (binv_of_core hE hnf (core_regs h ((Tactic.rf_get_x2 ..).trans hR_1.symm)
      (Tactic.rf_get_x26 ..) (Tactic.rf_get_x27 ..)) ((Tactic.rf_get_x24 ..).trans g148)
      ((Tactic.rf_get_x23 ..).trans (by rw [g190, ← BitVec.ofNat_add])) ((Tactic.rf_get_x22 ..).trans g138)
      (by omega) ?_) hcd
    rw [prNext, ← Model.eAdd_eq, ← Model.eMul_eq, limbs_add_one, eMul_eq_halves']
    simp only [Tactic.rf_get_x13, Tactic.rf_get_x25, p8, p25, p18, p21, p24, p22, p20, g188, Model.eAdd,
      Prod.mk.injEq]
    constructor <;> field_norm <;> ac_rfl

end Rv64mc.ProofF.Bus.VerifyBusBalance.Blk
