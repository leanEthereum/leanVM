/-
  Rv64mc.Proof.Bus.BusBalW.Side.TV

  What the side loop's tail (template labels 794 to 842) carries beside `BusBalT`'s invariants: `TlInvH`'s values at
  the tail's start memory `MT` (`TV`: with the forms' `FormsSep` at `MT`, `PWLow` at the side's start `M1` and
  `BKeep` from `M1` to `MT`), and how the current memory agrees with `MT` (`Agr`: below `W`, on `BKeep`'s
  frame ranges, at or above `top`, on every piece of the forms). A step that keeps the heap below `NEXT`, `BKeep`'s
  ranges and the caller's frames keeps `Agr` (`Agr.step`). At the end, with the totals pushed at the current
  memory, `tv_next` gives the next side's `LVals`, `VLowP`, `FormsSep`, `PWLow` (`pwLow_keep`) and `WLive`
  (`wLive_keep`), `tv_last` the result.

  ## Main definitions

  * `TA`, `Agr`, `TV`

  ## Main results

  * `pwLow_keep`, `wLive_keep`, `Agr.refl`, `Agr.step`, `tv_vlowp`, `tv_next`, `tv_last`
-/

import Rv64mc.Proof.Bus.BusBalW.Joins
import Rv64mc.Proof.Bus.BusBalW.Side.Alg
import Rv64mc.Proof.Bus.BusBalW.Side.FormsK
import Rv64mc.Proof.Bus.BusBalW.Block.Keep

namespace Rv64mc.Proof.Bus.BusBalW.Side

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (BKeep FPiece Pieces RW fsep_congr forms_hdr)
open Rv64mc.Spec.Bus

/-- `TlInvH`'s values. -/
structure TA where
  v : V1
  bcp : List E
  pushF : List E
  pullF : List E
  forms : List (List Form)
  totals : List E
  tc : Model.TState
  fwSel : List E
  tabSel : List E
  known : E
  W : Word

/-- The three sides' parameters. -/
abbrev TA.ps (x : TA) (a : Arg) : List SideP := sidePs a.l x.v.weights x.v.beta x.pushF x.pullF

/-- Side `k`'s parameters. -/
abbrev TA.s (x : TA) (a : Arg) (k : Nat) : SideP := (x.ps a).getD k default

/-- Side `k`'s blocks' fold: the forms and the sum. -/
abbrev TA.acc (x : TA) (a : Arg) (k : Nat) : List (List Form) × E :=
  (x.tabSel.zip (x.s a k).blocks).foldl (Model.sideStepRust a.l.tables x.v.point k (x.s a k).weights (x.s a k).beta)
    (x.forms, 0)

/-- Side `k`'s total. -/
abbrev TA.tot (x : TA) (a : Arg) (k : Nat) : E := sideTot x.v.treeValues k x.known x.fwSel x.tabSel (x.acc a k).2

/-- **`M` agrees with the tail's start `MT`**: `NEXT` no lower; below `W`, on `BKeep`'s ranges, at or above `top`
    and on every piece of the forms (header at `sp + 0x298`). -/
def Agr (env : Env) (top W : Word) (MT M : MachineState) : Prop :=
  (env.next MT).toNat ≤ (env.next M).toNat ∧ (∀ c : Word, c.toNat < W.toNat → M.getMem c = MT.getMem c) ∧
    BKeep top MT M ∧ (∀ c : Word, top.toNat ≤ c.toNat → M.getMem c = MT.getMem c) ∧
    ∀ c, FPiece MT (vecPtr MT (top + 18446744073709551128#64)) (vecLen MT (top + 18446744073709551128#64)).toNat c →
      M.getMem c = MT.getMem c

/-- **What the tail carries**, side `k`, at its start `MT`: `LVals` at the side's start `M1`, the selectors,
    `VLowP`, the blocks' forms, the forms' pieces (`Pieces` at some `W0`) below `NEXT`; the blocks' forms
    `FormsSep`, `PWLow` at `M1`, `BKeep` from `M1` to `MT`. -/
def TV (env : Env) (a : Arg) (regs : Reg → Word) (top : Word) (k : Nat) (M1 MT : MachineState) (x : TA) : Prop :=
  LVals env a regs top M1 k x.v x.bcp x.pushF x.pullF x.forms x.totals x.tc ∧
    SideSel x.v.point (x.s a k) x.fwSel x.tabSel x.known ∧ VLowP env a regs top x.W MT x.v x.bcp (x.ps a) x.tc ∧
    LiveVecAt env Layouts.Vec.byteSize (ArrayAt Layouts.Vec.byteSize (FormsAt env)) MT
      (top + 18446744073709551128#64) (x.acc a k).1 ∧
    (∃ W0, Pieces env top W0 MT (vecPtr MT (top + 18446744073709551128#64))
      (vecLen MT (top + 18446744073709551128#64)).toNat k) ∧
    Block.FormsSep MT (vecPtr MT (top + 18446744073709551128#64)) (x.acc a k).1 ∧ PWLow env top x.W M1 ∧
    BKeep top M1 MT ∧ WLive env top M1 ∧ (env.next M1).toNat ≤ (env.next MT).toNat

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- **`PWLow` kept** by a memory agreeing on `BKeep`'s ranges: its frame words lie in them. -/
theorem pwLow_keep {env : Env} {top W : Word} {M M' : MachineState} (hlim : 1152 ≤ top.toNat)
    (h : PWLow env top W M) (hk : BKeep top M M') : PWLow env top W M' := by
  obtain ⟨h1, h2⟩ := h
  have r1 : M'.getMem (top + 18446744073709550704#64) = M.getMem (top + 18446744073709550704#64) :=
    hk.2.1 _ (by tn) (by tn)
  have r2 : M'.getMem (top + 18446744073709550696#64) = M.getMem (top + 18446744073709550696#64) :=
    hk.2.1 _ (by tn) (by tn)
  refine ⟨by rw [r1, r2]; exact h1, fun j hj => ?_⟩
  have r : ∀ c, c < 64 → RW top j c M' = RW top j c M := fun c hc => by
    have e : (top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * j + c)).toNat = top.toNat - 424 + 80 * j + c := by
      rw [toNat_add_ofNat (by tn)]; tn
    exact hk.2.2.2 _ (by rw [e]; omega) (by rw [e]; omega)
  rw [r 48 (by omega), r 56 (by omega)]
  exact h2 j hj

/-- **`WLive` kept** by a memory agreeing on `BKeep`'s ranges, `NEXT` no lower: its frame words lie in them. -/
theorem wLive_keep {env : Env} {top : Word} {M M' : MachineState} (hlim : 1152 ≤ top.toNat)
    (h : WLive env top M) (hk : BKeep top M M') (hn : (env.next M).toNat ≤ (env.next M').toNat) :
    WLive env top M' := by
  intro j hj
  have r : ∀ c, c < 64 → RW top j c M' = RW top j c M := fun c hc => by
    have e : (top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * j + c)).toNat = top.toNat - 424 + 80 * j + c := by
      rw [toNat_add_ofNat (by tn)]; tn
    exact hk.2.2.2 _ (by rw [e]; omega) (by rw [e]; omega)
  rw [r 48 (by omega), r 56 (by omega)]
  have := h j hj
  omega

theorem Agr.refl {env : Env} {top W : Word} {M : MachineState} : Agr env top W M M :=
  ⟨le_refl _, fun _ _ => rfl, BKeep.refl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- **`Agr` across a step** keeping the heap below `NEXT`, `BKeep`'s ranges and the caller's frames. -/
theorem Agr.step {env : Env} {a : Arg} {regs : Reg → Word} {top : Word} {k : Nat} {M1 MT M Y : MachineState}
    {x : TA} (hV : TV env a regs top k M1 MT x) (hA : Agr env top x.W MT M)
    (hn : (env.next M).toNat ≤ (env.next Y).toNat)
    (hl : ∀ c : Word, c.toNat < (env.next M).toNat → Y.getMem c = M.getMem c) (hk : BKeep top M Y)
    (ht : ∀ c : Word, top.toNat ≤ c.toNat → Y.getMem c = M.getMem c) : Agr env top x.W MT Y := by
  obtain ⟨-, -, ⟨-, hWn, -, -⟩, -, ⟨W0, hP⟩, -⟩ := hV
  obtain ⟨a1, a2, a3, a4, a5⟩ := hA
  refine ⟨by omega, fun c hc => (hl c (by omega)).trans (a2 c hc), a3.trans hk, fun c hc => (ht c hc).trans (a4 c hc),
    fun c hc => (hl c ?_).trans (a5 c hc)⟩
  have := (hP.1.1 c hc).2
  omega

/-- **`VLowP` at a memory agreeing with the tail's start**, the totals' buffer, unless it has none, at or above
    `W`. -/
theorem tv_vlowp {env : Env} {a : Arg} {regs : Reg → Word} {top : Word} {k : Nat} {M1 MT Y : MachineState}
    {x : TA} (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hV : TV env a regs top k M1 MT x)
    (hA : Agr env top x.W MT Y)
    (hT : (vecCap Y (top + 18446744073709551104#64)).toNat = 0 ∨
      x.W.toNat ≤ (vecPtr Y (top + 18446744073709551104#64)).toNat) :
    VLowP env a regs top x.W Y x.v x.bcp (x.ps a) x.tc ∧
      LiveVecAt env Layouts.Vec.byteSize (ArrayAt Layouts.Vec.byteSize (FormsAt env)) Y
        (top + 18446744073709551128#64) (x.acc a k).1 := by
  obtain ⟨-, -, ⟨hVL, hWn, hPc, -⟩, hF, ⟨W0, hP⟩, -⟩ := hV
  obtain ⟨a1, a2, a3, a4, a5⟩ := hA
  have hlay := env.layout
  obtain ⟨eP, eL⟩ := forms_hdr (env := env) a3 hlim
  have hc := (fsep_congr hP.1 hP.2.1 a1 a5).2.2
  have eF : (top + 18446744073709551128#64).toNat = top.toNat - 488 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  refine ⟨⟨hVL.mono a1 a2 a3 a4, by omega, fun b hb => hPc b ?_, hT⟩, formsV_congr hF (by omega) ?_ a1 a5⟩
  · rw [eP, eL] at hb; exact (hc b).1 hb
  · intro b hb
    unfold InRange at hb
    rw [eF] at hb
    exact a3.2.2.2 b (by omega) (by omega)

/-- **The next side's values**: `LVals` at `k + 1` with the blocks' forms and the total pushed, `VLowP`, the blocks'
    forms `FormsSep`, `PWLow`. -/
theorem tv_next {env : Env} {a : Arg} {regs : Reg → Word} {top : Word} {k : Nat} {M1 MT Y : MachineState}
    {x : TA} (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hk : k < 3) (hV : TV env a regs top k M1 MT x)
    (hA : Agr env top x.W MT Y)
    (hT : (vecCap Y (top + 18446744073709551104#64)).toNat = 0 ∨
      x.W.toNat ≤ (vecPtr Y (top + 18446744073709551104#64)).toNat)
    (hE : EVecAt env Y (top + 18446744073709551104#64) (x.totals ++ [x.tot a k])) (hSt : env.Static Y) :
    LVals env a regs top Y (k + 1) x.v x.bcp x.pushF x.pullF (x.acc a k).1 (x.totals ++ [x.tot a k]) x.tc ∧
      VLowP env a regs top x.W Y x.v x.bcp (x.ps a) x.tc ∧
      Block.FormsSep Y (vecPtr Y (top + 18446744073709551128#64)) (x.acc a k).1 ∧ PWLow env top x.W Y ∧
      WLive env top Y := by
  obtain ⟨hW, hF⟩ := tv_vlowp hlim hV hA hT
  obtain ⟨⟨hG, -, hlen, -⟩, hS, -, hFT, -, hFS, hPW, hK1, hWL, hN1⟩ := hV
  obtain ⟨hTr, hSV⟩ := hW.1 Y (le_refl _) (fun _ _ => rfl) BKeep.refl (fun _ _ => rfl) hSt
  have hlay := env.layout
  refine ⟨⟨run_next hG hk hS, hTr, by rw [List.length_append, hlen]; rfl, hSV, hF, hE⟩, hW,
    Block.formsSep_congr hFS hFT (fun j hj => hA.2.2.1.2.2.2 _ (by tn) (by tn)) hA.2.2.2.2,
    pwLow_keep (by omega) hPW (hK1.trans hA.2.2.1),
    wLive_keep (by omega) hWL (hK1.trans hA.2.2.1) (by have := hA.1; omega)⟩

/-- **After the last side**: the run's result, the transcript and the result's parts at `Y`. -/
theorem tv_last {env : Env} {a : Arg} {regs : Reg → Word} {top : Word} {M1 MT Y : MachineState}
    {x : TA} (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hV : TV env a regs top 2 M1 MT x)
    (hA : Agr env top x.W MT Y)
    (hT : (vecCap Y (top + 18446744073709551104#64)).toNat = 0 ∨
      x.W.toNat ≤ (vecPtr Y (top + 18446744073709551104#64)).toNat)
    (hE : EVecAt env Y (top + 18446744073709551104#64) (x.totals ++ [x.tot a 2])) (hSt : env.Static Y) :
    ∃ r tc, a.G = some (r, tc) ∧ TrF env a regs Y tc ∧ ResV env top Y r := by
  obtain ⟨⟨hG, hTr, -, hSV, hF, -⟩, -⟩ := tv_next hlim (by decide) hV hA hT hE hSt
  refine ⟨_, _, run_last hG, hTr, ?_⟩
  obtain ⟨hPt, -, hCl, hBc⟩ := hSV
  exact ⟨hCl, hBc, hPt.1, hPt.2.1, hF, hE⟩

end Rv64mc.Proof.Bus.BusBalW.Side

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Side.tv_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Side.tv_next

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Side.tv_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Side.tv_last
