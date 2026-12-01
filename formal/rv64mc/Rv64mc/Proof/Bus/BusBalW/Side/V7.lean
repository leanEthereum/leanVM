/-
  Rv64mc.Proof.Bus.BusBalW.Side.V7

  The side loop's head with values, its joins at the block loop's head (label 674) or the tail (794), with no
  executor: from `LInvH`'s values at the side's start `M1`, `BusBalT`'s `DMem` and `sdV`'s `SdX` at `M`, the side's
  values `x` (`fixOf`: the selectors the placements', `known` `dot`'s value) satisfy `FixOk`, the four buffers are
  `DataAt` (`dataT`, `dataP`, `dataW`), the forms and the totals and `VLowP` are kept (`HeadKeep.keepG`), the forms
  `FormsSep` (`Block.formsSep_congr`), and the buffers' static words lie below the stack (`sb_of`): `vbt_of`.

  ## Main definitions

  * `fixOf`

  ## Main results

  * `piece_low`, `rec_keep`, `vbt_of`
-/

import Rv64mc.Proof.Bus.BusBalW.Joins
import Rv64mc.Proof.Bus.BusBalW.Block.Keep
import Rv64mc.Proof.Bus.BusBalW.Side.HeadKeep
import Rv64mc.Proof.Bus.BusBalW.Side.V6
import Rv64mc.Proof.Bus.BusBalW.Side.H1

namespace Rv64mc.Proof.Bus.BusBalW.Side

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime LeanVM.Parameters
  LeanVM.Protocol.Verifier
open Rv64mc.Proof.Bus.BusBalT (LInv DMem BKeep FPiece FR FH RW BLA TabOk Pieces fsep_congr forms_hdr)
open Rv64mc.Spec.Bus

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState}

/-- **The side's values at its block loop**: `LVals`' witnesses, the placements' selectors at the point, `known`. -/
def fixOf (a : Arg) (k : Nat) (v : V1) (bcp pushF pullF : List E) (forms : List (List Form)) (totals : List E)
    (tc : Model.TState) (known : E) : Block.Fix :=
  ⟨v, bcp, pushF, pullF, forms, totals, tc,
    ((sidePs a.l v.weights v.beta pushF pullF).getD k default).layout.framework.map (selE v.point),
    ((sidePs a.l v.weights v.beta pushF pullF).getD k default).layout.tables.map (selE v.point), known⟩

/-- **The forms' pieces at `M`** are `M1`'s, below `NEXT` there and at or above `W`. -/
theorem piece_low {k : Nat} {M1 M : MachineState} {W : Word} {R1 : Reg → Word}
    (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat) (hI : LInv env ret top regs m k R1 M1)
    (hk : BKeep top M1 M) (hn : (env.next M1).toNat ≤ (env.next M).toNat)
    (hlo : ∀ c : Word, c.toNat < (env.next M1).toNat → M.getMem c = M1.getMem c)
    (hPW : ∀ b, FPiece M1 (vecPtr M1 (FH top)) (vecLen M1 (FH top)).toNat b → W.toNat ≤ b.toNat) :
    ∀ b, FPiece M (vecPtr M (FH top)) (vecLen M (FH top)).toNat b →
      b.toNat < (env.next M1).toNat ∧ W.toNat ≤ b.toNat := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hBF, -, -, -, -, M0, -, -, -, -, hFS, -⟩ := hI
  have hc := (fsep_congr hFS hBF hn fun c hc => hlo c (hFS.1 c hc).2).2.2
  obtain ⟨eP, eL⟩ := forms_hdr (env := env) hk hlim
  intro b hb
  rw [eP, eL] at hb
  have h1 := (hc b).1 hb
  exact ⟨(hFS.1 b h1).2, hPW b h1⟩

/-- **A record word kept** by `BKeep`. -/
theorem rec_keep {k c : Nat} {M1 M : MachineState} (hk : BKeep top M1 M) (hk3 : k < 3) (hc : c ≤ 72)
    (hlim : 1152 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) : RW top k c M = RW top k c M1 := by
  have e : (top + 18446744073709551192#64 + BitVec.ofNat 64 (80 * k + c)).toNat = top.toNat - 424 + 80 * k + c := by
    rw [toNat_add_ofNat (by tn)]; tn
  exact hk.2.2.2 _ (by omega) (by omega)

/-- A list's length from its `SliceArgs` length word. -/
theorem slice_len {M : MachineState} {q w : Word} {es : List (Word × Word)} (h : SliceArgs EListAt M q w es) :
    w.toNat = es.length := by
  rw [h.1, BitVec.toNat_ofNat]
  have := h.2.1
  simp only [Layouts.E.byteSize] at this
  omega

/-- **A table at `M` as `DataAt`**: allocated since `M1`, so apart from the forms' pieces (below `NEXT` there). -/
theorem dataT {M1 M : MachineState} {t : Word} {xs : List E}
    (hT : TabV env M t (xs.map Model.limbs)) (hO : TabOk env M1 M t xs.length)
    (hpc : ∀ b, FPiece M (vecPtr M (FH top)) (vecLen M (FH top)).toNat b → b.toNat < (env.next M1).toNat) :
    Block.DataAt env top M t xs := by
  obtain ⟨he, hb⟩ := hT
  simp only [List.length_map] at hb
  refine ⟨he, .inl hb, fun b hin hP => ?_⟩
  have := hpc b hP
  unfold InRange at hin
  rcases hO with h | ⟨h1, -, -⟩
  · omega
  · omega

/-- **A buffer below `W` or static as `DataAt`**. -/
theorem dataB {M : MachineState} {q W : Word} {xs : List E} (he : EListAt M q (xs.map Model.limbs))
    (hB : Below env W q (16 * xs.length)) (hL : env.Live M q (16 * xs.length) ∨ env.heapEnd.toNat ≤ q.toNat)
    (hnx : (env.next M).toNat ≤ env.heapEnd.toNat)
    (hpc : ∀ b, FPiece M (vecPtr M (FH top)) (vecLen M (FH top)).toNat b →
      b.toNat < (env.next M).toNat ∧ W.toNat ≤ b.toNat) :
    Block.DataAt env top M q xs := by
  refine ⟨he, hL, fun b hin hP => ?_⟩
  have := hpc b hP
  unfold InRange at hin
  rcases hB with h | h | h <;> omega

/-- **The joins' values at the block loop's head or the tail**: `FixOk`, `VB` but `known`'s words (the four
    buffers `DataAt`, the forms and `FormsSep`), `VLowP` and the totals at `M`, the buffers' static words below the
    stack. -/
theorem vbt_of {a : Arg} {k : Nat} {M1 M : MachineState} {t1 t2 t3 W : Word} {v : V1} {bcp pushF pullF : List E}
    {forms : List (List Form)} {totals : List E} {tc : Model.TState} {known : E} {x : Block.Fix}
    (hx : x = fixOf a k v bcp pushF pullF forms totals tc known) (hlim : env.stackLimit.toNat + 1152 ≤ top.toNat)
    (htop : top.toNat ≤ 0xc0000000) (hLV : LVals env a regs top M1 k v bcp pushF pullF forms totals tc)
    (hVP : VLowP env a regs top W M1 v bcp (sidePs a.l v.weights v.beta pushF pullF) tc)
    (hFS : Block.FormsSep M1 (vecPtr M1 (FH top)) forms) (hPW : PWLow env top W M1) (hWL : WLive env top M1)
    (hD : DMem env ret top regs m k M1 t1 t2 t3 M)
    (hX : SdX env top M1 t1 t2 (x.fwSel.map Model.limbs) (x.tabSel.map Model.limbs) M)
    (hdot : Model.dotRust x.fwSel ((x.s a k).fps.map ((x.s a k).beta + ·)) = some known) :
    Block.FixOk env a regs top k M1 x ∧ Block.DataAt env top M t1 x.fwSel ∧ Block.DataAt env top M t2 x.tabSel ∧
      Block.DataAt env top M (Block.ptP top M1) x.v.point ∧
      Block.DataAt env top M (Block.ptW top k M1) (x.s a k).weights ∧
      LiveVecAt env Layouts.Vec.byteSize (ArrayAt Layouts.Vec.byteSize (FormsAt env)) M (FH top) x.forms ∧
      Block.FormsSep M (vecPtr M (FH top)) x.forms ∧
      VLowP env a regs top W M x.v x.bcp (sidePs a.l x.v.weights x.v.beta x.pushF x.pullF) x.tc ∧
      EVecAt env M (top + 18446744073709551104#64) x.totals ∧
      (∀ b : Word, (InRange t1 (16 * x.fwSel.length) b ∨ InRange t2 (16 * x.tabSel.length) b ∨
        InRange (Block.ptP top M1) (16 * x.v.point.length) b ∨
        InRange (Block.ptW top k M1) (16 * (x.s a k).weights.length) b) →
        env.heapEnd.toNat ≤ b.toNat → b.toNat < env.stackLimit.toNat ∧ b ≠ env.nextAddr) := by
  have hlay := env.layout
  obtain ⟨R1, hI⟩ := hD.2.1
  have hk3 : k < 3 := hI.2.2.2.2.2.1
  have hnx1 := hI.2.2.2.2.2.2.1.1.1.2.1
  have hB := hD.1
  have hnx := hB.1.1.2.1
  have hst := hB.1.2.2.1
  have hBK := hD.2.2.1
  have hn := hD.2.2.2.1
  obtain ⟨hTV1, hTV2, hH, hlo, h512⟩ := hX
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hBF, -, -, -, -, M0, -, -, -, -, hFS1, hTO⟩ := id hI
  obtain ⟨hVPM, hFM, hTM⟩ := keepG hlim hVP ⟨hFS1, hBF, hTO⟩ hLV.2.2.2.2.1 hLV.2.2.2.2.2 hn hlo hBK hH h512
  have hpc := piece_low hlim hI hBK hn hlo hVP.2.2.1
  have hpcM : ∀ b, FPiece M (vecPtr M (FH top)) (vecLen M (FH top)).toNat b →
      b.toNat < (env.next M).toNat ∧ W.toNat ≤ b.toNat := fun b hb => ⟨by have := (hpc b hb).1; omega, (hpc b hb).2⟩
  have hSV := hLV.2.2.2.1
  have hkl : k < (sidePs a.l v.weights v.beta pushF pullF).length := by rw [sidePs_length]; exact hk3
  have eg : (sidePs a.l v.weights v.beta pushF pullF).getD k default = (sidePs a.l v.weights v.beta pushF pullF)[k] :=
    List.getD_eq_getElem ..
  obtain ⟨-, sw, -, -, -, -, lf, lt⟩ := hSV.2.1 k hkl
  have hSVM := (hVP.1 M hn (fun c hc => hlo c (by have := hVP.2.1; omega)) hBK hH hst).2
  obtain ⟨-, swM, -, -, -, -, -, -⟩ := hSVM.2.1 k hkl
  rw [rec_keep hBK hk3 (by omega) (by omega) htop, rec_keep hBK hk3 (by omega) (by omega) htop] at swM
  obtain ⟨⟨pl, pe⟩, plv, -⟩ := hSV.1
  have hpl := slice_len ⟨pl, pe⟩
  have hwl := slice_len sw
  simp only [List.length_map] at hpl hwl
  have hT1 := hD.2.2.2.2.1
  have hT2 := hD.2.2.2.2.2.1
  rw [lf] at hT1
  rw [lt] at hT2
  have hlw := hWL k hk3
  have hPt := hPW.1
  have hPw := hPW.2 k hk3
  rw [hpl] at hPt
  rw [hwl] at hPw hlw
  simp only [Layouts.E.byteSize, Env.Live] at plv
  have pe' : EListAt M (M1.getMem (top + 18446744073709550704#64)) (v.point.map Model.limbs) :=
    pe.keep fun b hb => hlo b (by
      unfold InRange at hb; simp only [Layouts.E.byteSize, List.length_map] at hb; omega)
  have dP := dataB pe' hPt (.inl (by unfold Env.Live; omega)) hnx hpcM
  have dW := dataB swM.2 hPw (by rcases hlw with h | h; exacts [.inl (by unfold Env.Live; omega), .inr h.1])
    hnx hpcM
  have h1 := hTV1.2
  have h2 := hTV2.2
  simp only [List.length_map] at h1 h2
  subst hx
  refine ⟨⟨hLV, mapM_sel _ _, mapM_sel _ _, hdot⟩,
    dataT hTV1 (by simp only [fixOf, List.length_map, eg]; exact hT1) (fun b hb => (hpc b hb).1),
    dataT hTV2 (by simp only [fixOf, List.length_map, eg]; exact hT2) (fun b hb => (hpc b hb).1), dP,
    by simp only [fixOf, Block.Fix.s, eg]; exact dW, hFM, ?_, hVPM, hTM, ?_⟩
  · refine Block.formsSep_congr hFS hLV.2.2.2.2.1 (fun j hj => ?_) fun c hc => hlo c (hFS1.1 c hc).2
    have e : (FH top + BitVec.ofNat 64 (8 * j)).toNat = top.toNat - 488 + 8 * j := by
      rw [toNat_add_ofNat (by tn)]; tn
    exact hBK.2.2.2 _ (by omega) (by omega)
  · intro b hb hge
    simp only [fixOf, Block.Fix.s, eg, List.length_map, Block.ptP, Block.ptW] at hb h1 h2
    have := plv
    unfold InRange at hb
    rcases hb with hb | hb | hb | hb
    · omega
    · omega
    · omega
    · rcases hlw with h | h
      · omega
      · exact ⟨by omega, fun e => by rw [e] at hb; omega⟩

end Rv64mc.Proof.Bus.BusBalW.Side

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Side.vbt_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Side.vbt_of
