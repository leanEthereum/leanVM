/-
  Rv64mc.Proof.Bus.BusBalBC.CT3

  The side loop's tail over a join parameter `J` reading only the claims' words, its last part (template labels 836
  to 842) and the whole tail: `BusBalBX.eeBX` with `J` across the push (`j_push`), ending in `LInvB (k + 1)` and `J`
  at label 477 or `OInvBX` and `J` at 843; `tailG_ok` chains the tail's parts from the join (`TlInvB` and `J`,
  label 794).

  ## Main results

  * `eeG`, `tailG_ok`
-/

import Rv64mc.Proof.Bus.BusBalBC.CT2
import Rv64mc.Proof.Bus.BusBalBX.PC

namespace Rv64mc.Proof.Bus.BusBalBC

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalB Rv64mc.Proof.Bus.BusBalB.PC
open Rv64mc.Proof.Bus.BusBalBX (OInvBX ptTot_of)
open Rv64mc.Proof.Bus.BusBalT (Ctx push_mem push_at linv_of csep_of)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option rv_sym.heap true in
/-- **The push and the next side with no abort** (labels 836 to 842), `J` carried: `LInvB (k + 1)` at label 477,
    or `OInvBX` at 843. -/
theorem eeG (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + 1152 ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) {J : MachineState → Prop} (hJ : KeepJ top J) (k : Nat) (M1 : MachineState)
    (t1 t2 t3 : Word)
    (hhead : k + 1 < 3 → ∀ R M, LInvB env ret top regs m (k + 1) R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩)
    (hexit : k = 2 → ∀ R M, OInvBX env ret top regs m R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1686, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, EQInvB env ret top regs m k M1 t1 t2 t3 R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1672, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨h2, h8, h23, hk3, h26, hk, hD, hS, hX⟩, j, hj, hXT⟩, hjM⟩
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
  have hJp := PLift.up hjM
  clear h2 h8 h23 h26 hD hS hX hk hu hXT hj hjM
  rv_introT hR
  rv_symT hp stop [954, 1686] with [hlim, h16, hu1, hu2, hu8]
  all_goals
    obtain ⟨hD, hS, hX, hk, hu⟩ := hY.down
    obtain ⟨hXT, hj⟩ := hZ.down
    obtain ⟨b, hF, ⟨M0, hm0, hS0, hCl0, hFc, hP⟩, hCl, -, hv⟩ :=
      push_mem (a := R .x10) (b := R .x11) hC hlim hk3 hD hS hX hk hu.symm
    have hPX := pushB hC hlim hD hk hu.symm hXT hj hP
    have jY := j_push (a := R .x10) (b := R .x11) (v := BitVec.ofNat 64 (k + 1)) hJ hJp.down hlim hk3 hD hk
      hu.symm
  · have hk1 : k + 1 < 3 := by
      have : k + 1 ≠ 3 := fun h => hc (by rw [h])
      omega
    obtain ⟨hT, hV, hDp, hPt, hLW, hSX, hFH⟩ := hPX
    refine hhead hk1 _ _ ⟨⟨?_, txb_mono hT (tail_fit hj), hV, hDp, hPt, hLW, hSX, hFH⟩, jY⟩
    exact linv_of rfl rfl rfl rfl hS.2.2.2.2.2.2.1 hk1 b hF (by rw [hv]; exact hX.2.2) ⟨M0, hm0, hS0, hCl0, hFc, hP⟩
  · have hk2 : k = 2 := by
      have h := congrArg BitVec.toNat hc
      simp only [BitVec.toNat_ofNat] at h
      omega
    obtain ⟨l, bc, W, hL, hI, -, hB, -, -, hPc⟩ := hPX.2.2.2.2.1
    refine hexit hk2 _ _ ⟨⟨oinvB_of ?_ (txb_mono hPX.1 (tail_bb hk3 hj)) hPX.2.2.2.2.2.2.1 hPX.2.2.2.2.2.2.2,
      ptTot_of hL hI hB hPX.2.2.2.1 (by rw [hPc.2.2.2.1, hk2])⟩, jY⟩
    exact ⟨rfl, rfl, b, hCl, hF.2.2.2.1, hF.2.1.1, hF.2.2.2.2.2.2.2.1, hP.2.1, hP.2.2.1,
      csep_of hlim hF.2.2.2.2.2.2.2.2.2.2.2 hCl0 hFc hP⟩

/-- **The side loop's tail with no abort over `J`**, function `i` of `p` with `need` bytes of stack: from the join
    (`TlInvB` and `J`, label 794, pc 1588) to the next side's head (`LInvB (k + 1)` and `J`, label 477, pc 954) or
    the loop's exit (`OInvBX` and `J`, label 843, pc 1686). -/
theorem tailG_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nU nG : Nat} (hnU : 1152 + nU ≤ need) (hnG : 1152 + nG ≤ need)
    (hsum : SumW env p L.sumChainIntoIterEIntoIterE.idx nU) (hgo : GoEW env p L.rawVecE_GrowOne.idx nG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env top regs m) {J : MachineState → Prop} (hJ : KeepJ top J) (k : Nat)
    (M1 : MachineState) (t1 t2 t3 : Word)
    (hhead : k + 1 < 3 → ∀ R M, LInvB env ret top regs m (k + 1) R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 954, ret, top⟩ :: rest, R, M⟩)
    (hexit : k = 2 → ∀ R M, OInvBX env ret top regs m R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1686, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, TlInvB env ret top regs m k M1 t1 t2 t3 R M ∧ J M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1588, ret, top⟩ :: rest, R, M⟩ := by
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hpush := edG env p i L hp hlim h16 hW k M1 t1 t2 t3
    (eeG env p i L hp hlim h16 hW hC hJ k M1 t1 t2 t3 hhead hexit)
  exact eaG env p i L hp hL hnU hsum hstk h16 hW hC hJ k M1 t1 t2 t3
    (ebG env p i L hp hlim hW k M1 t1 t2 t3
      (ecG env p i L hp hL hnG hgo hstk h16 hW hC hCB hJ k M1 t1 t2 t3 hpush) hpush)

end Rv64mc.Proof.Bus.BusBalBC

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.eeG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.eeG

/-- info: 'Rv64mc.Proof.Bus.BusBalBC.tailG_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalBC.tailG_ok
