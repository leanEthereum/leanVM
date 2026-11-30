/-
  Rv64mc.Proof.Bus.BusBalBX.PC

  **Part C of `verify_bus_balance`'s third no-abort proof, the side loop** (`partCX`): `BusBalB.PC.partC` with the
  exit's join `OInvBX`. Only the last part of the tail is restated (`eeBX`, `BusBalB.PC.eeB`'s run): after side `2`'s
  push its next-head facts (`PushX`) hold, and give `PtTot` (`ptTot_of`): the point's length word is the depth word
  (`PtLenW`), the push layout in the frame is the Model layout's (`LayW`'s `BLM`), and the totals' `Pieces` count
  three. The head, the block loop and the tail's other parts are `BusBalB.PC`'s.

  ## Main results

  * `eeBX`, `tailBX_ok`, `partCX`
-/

import Rv64mc.Proof.Bus.BusBalBX.Defs
import Rv64mc.Proof.Bus.BusBalB.PC

namespace Rv64mc.Proof.Bus.BusBalBX

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalB Rv64mc.Proof.Bus.BusBalB.PC
open Rv64mc.Proof.Bus.BusBalT (Ctx push_mem push_at linv_of csep_of)
open Rv64mc.Proof.Layout.LayoutLimbB (ConstBF)
open Rv64mc.Proof.Layout.AddScaledBG (SpecBG)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option rv_sym.heap true in
/-- **The push and the next side with no abort** (labels 836 to 842): `LInvB (k + 1)` at label 477, or `OInvBX` at
    843. -/
theorem eeBX (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + 1152 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 : Word)
    (hhead : k + 1 < 3 → ∀ R M, LInvB env ret top regs m (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩)
    (hexit : k = 2 → ∀ R M, OInvBX env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1686, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, EQInvB env ret top regs m k M1 t1 t2 t3 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1672, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h23, hk3, h26, hk, hD, hS, hX⟩, j, hj, hXT⟩
  have hlim := hstk
  obtain ⟨hu1, hu2, hu8⟩ := push_at hW hk3 hD hk
  generalize hu : vecPtr M (top + 18446744073709551104#64) + BitVec.ofNat 64 k <<< 4 = u at h26 hu1 hu2 hu8
  have htop := hW.top_le
  have hc0 := hD.1.1.2.1
  have hn0 := hD.1.1.1.1
  have hs0 := hD.1.1.2.2.1
  have hnM := hD.1.1.1.2.1
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x23 = BitVec.ofNat 64 (k + 1) ∧
      R .x26 = u := ⟨h2, h8, h23, h26⟩
  have hY := PLift.up (And.intro hD (And.intro hS (And.intro hX (And.intro hk hu))))
  have hZ := PLift.up (And.intro hXT hj)
  clear h2 h8 h23 h26 hD hS hX hk hu hXT hj
  rv_introT hR
  rv_symT hp stop [954, 1686] with [hlim, h16, hu1, hu2, hu8]
  all_goals
    obtain ⟨hD, hS, hX, hk, hu⟩ := hY.down
    obtain ⟨hXT, hj⟩ := hZ.down
    obtain ⟨b, hF, ⟨M0, hm0, hS0, hCl0, hFc, hP⟩, hCl, -, hv⟩ :=
      push_mem (a := R .x10) (b := R .x11) hC hlim hk3 hD hS hX hk hu.symm
    have hPX := pushB hC hlim hD hk hu.symm hXT hj hP
  · have hk1 : k + 1 < 3 := by
      have : k + 1 ≠ 3 := fun h => hc (by rw [h])
      omega
    obtain ⟨hT, hV, hDp, hPt, hLW, hSX, hFH⟩ := hPX
    refine hhead hk1 _ _ ⟨?_, txb_mono hT (tail_fit hj), hV, hDp, hPt, hLW, hSX, hFH⟩
    exact linv_of rfl rfl rfl rfl hS.2.2.2.2.2.2.1 hk1 b hF (by rw [hv]; exact hX.2.2) ⟨M0, hm0, hS0, hCl0, hFc, hP⟩
  · have hk2 : k = 2 := by
      have h := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_ofNat] at h
      omega
    obtain ⟨l, bc, W, hL, hI, -, hB, -, -, hPc⟩ := hPX.2.2.2.2.1
    refine hexit hk2 _ _ ⟨oinvB_of ?_ (txb_mono hPX.1 (tail_bb hk3 hj)) hPX.2.2.2.2.2.2.1 hPX.2.2.2.2.2.2.2,
      ptTot_of hL hI hB hPX.2.2.2.1 (by rw [hPc.2.2.2.1, hk2])⟩
    exact ⟨rfl, rfl, b, hCl, hF.2.2.2.1, hF.2.1.1, hF.2.2.2.2.2.2.2.1, hP.2.1, hP.2.2.1,
      csep_of hlim hF.2.2.2.2.2.2.2.2.2.2.2 hCl0 hFc hP⟩

/-- **The side loop's tail with no abort**: `BusBalB.PC.tailB_ok` with the exit's join `OInvBX`. -/
theorem tailBX_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nU nG : Nat} (hnU : 1152 + nU ≤ need) (hnG : 1152 + nG ≤ need)
    (hsum : SumW env p L.sumChainIntoIterEIntoIterE.idx nU) (hgo : GoEW env p L.rawVecE_GrowOne.idx nG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) (k : Nat) (M1 : MachineState) (t1 t2 t3 : Word)
    (hhead : k + 1 < 3 → ∀ R M, LInvB env ret top regs m (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩)
    (hexit : k = 2 → ∀ R M, OInvBX env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1686, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, TlInvB env ret top regs m k M1 t1 t2 t3 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hpush := edB env p i L hp hlim h16 hW k M1 t1 t2 t3 (eeBX env p i L hp hlim h16 hW hC k M1 t1 t2 t3 hhead hexit)
  exact eaB env p i L hp hL hnU hsum hstk h16 hW hC k M1 t1 t2 t3
    (ebB env p i L hp hlim hW k M1 t1 t2 t3 (ecB env p i L hp hL hnG hgo hstk h16 hW hC hCB k M1 t1 t2 t3 hpush)
      hpush)

/-- **The side loop with no abort** to `OInvBX`: `BusBalB.PC.partC`'s induction over the sides with `tailBX_ok`. -/
theorem partCX (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nA nR nE nD nS nP nM nF nU nG : Nat} (hnA : 1152 + nA ≤ need)
    (hnR : 1152 + nR ≤ need) (hnE : 1152 + nE ≤ need) (hnD : 1152 + nD ≤ need)
    (hnC : 1152 + Spec.Layout.Constant.need ≤ need) (hnS : 1152 + nS ≤ need) (hnP : 1152 + nP ≤ need)
    (hnM : 1152 + nM ≤ need) (hnF : 1152 + nF ≤ need) (hnU : 1152 + nU ≤ need) (hnG : 1152 + nG ≤ need)
    (hal : AllocW env p L.alloc.idx nA) (hrs : Runtime.ReserveB.ReserveSpecBW env 8 16 p L.reserve.idx nR)
    (heq : Whir.StackWeightEvaluateB.EqAboveSafeB env p L.eqAbove.idx nE) (hdot : DotW env p L.dot.idx nD)
    (hcon : ConstBF env p L.constant.idx) (hadd : SpecBG env p L.addScaled.idx nS)
    (hpw : PwW env p L.paddingWeight.idx nP) (hmul : MulW env p L.mul.idx nM)
    (hev : FvW env p L.form_Evaluate.idx nF) (hsum : SumW env p L.sumChainIntoIterEIntoIterE.idx nU)
    (hgo : GoEW env p L.rawVecE_GrowOne.idx nG) : PartCX env p i need := by
  intro Q ret top rest regs m hstk h16 hW hC hCB _ _ hexit R0 M0 h0
  have side : ∀ n k, k + n = 2 → ∀ R M, LInvB env ret top regs m k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩ := by
    intro n
    induction n with
    | zero =>
      intro k hk
      have tl := fun M1 t1 t2 t3 => tailBX_ok env p i L hp hL hnU hnG hsum hgo hstk h16 hW hC hCB k M1 t1 t2 t3
        (fun h => absurd h (by omega)) (fun _ => hexit)
      exact headB_ok env p i L hp hL hnA hnR hnE hnD hal hrs heq hdot hstk h16 hW hC hCB k
        (fun M1 t1 t2 t3 cnt => bloopB env p i L hp hL hnC hnS hnP hnM hnF hcon hadd hpw hmul hev hstk h16 hW hC
          hCB k M1 t1 t2 t3 cnt (tl M1 t1 t2 t3)) tl
    | succ n ih =>
      intro k hk
      have tl := fun M1 t1 t2 t3 => tailBX_ok env p i L hp hL hnU hnG hsum hgo hstk h16 hW hC hCB k M1 t1 t2 t3
        (fun _ => ih (k + 1) (by omega)) (fun h => absurd h (by omega))
      exact headB_ok env p i L hp hL hnA hnR hnE hnD hal hrs heq hdot hstk h16 hW hC hCB k
        (fun M1 t1 t2 t3 cnt => bloopB env p i L hp hL hnC hnS hnP hnM hnF hcon hadd hpw hmul hev hstk h16 hW hC
          hCB k M1 t1 t2 t3 cnt (tl M1 t1 t2 t3)) tl
  exact side 2 0 rfl R0 M0 (linvB_zero h0)

end Rv64mc.Proof.Bus.BusBalBX

/-- info: 'Rv64mc.Proof.Bus.BusBalBX.eeBX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBX.eeBX

/-- info: 'Rv64mc.Proof.Bus.BusBalBX.partCX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBX.partCX
