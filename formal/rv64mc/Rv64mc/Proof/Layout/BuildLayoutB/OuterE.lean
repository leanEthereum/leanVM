/-
  Rv64mc.Proof.Layout.BuildLayoutB.OuterE

  `build_layout`'s outer loop with no abort, closed: label 208 (`count`'s length written, `XS.setlen`; the next
  table's head with `OInB (k + 1)` or the loop's exit with `MSB`, `pe_okB`), table `k`'s body from its head
  (`ob_okB`: `pa_okB`, `pb_okB`, `pc_okB`, `in_loopB`, `pe_okB`), and the loop by induction on the tables left
  (`outer_okB`), giving `OuterTnB`.

  ## Main results

  * `XS.setlen`, `pe_okB`, `ob_okB`, `outer_okB`
-/

import Rv64mc.Proof.Layout.BuildLayoutB.OuterA
import Rv64mc.Proof.Layout.BuildLayoutB.OuterC
import Rv64mc.Proof.Layout.BuildLayoutB.OuterL

namespace Rv64mc.Proof.Layout.BuildLayoutB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Layout.BuildLayoutT Rv64mc.Proof.Layout.BuildLayoutInvB Rv64mc.Proof.Layout.BuildLayoutBudB
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- **`XS` across `count`'s length store** (label 209): `count`'s length becomes `nC`. -/
theorem XS.setlen {top : Word} {N cP cQ cC lP lQ lC' lC nC : Nat} {M : MachineState}
    (hlim : env.stackLimit.toNat + 544 ≤ top.toNat) (h : XS env top N cP cQ cC lP lQ lC' M) (hn : nC < 2 ^ 64)
    (hl : nC ≤ lC) :
    XS env top N cP cQ cC lP lQ lC (M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC)) := by
  have rd : ∀ c : Word, c ≠ 18446744073709551224#64 →
      (M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC)).getMem (top + c) = M.getMem (top + c) :=
    fun c h => Transcript.getMem_setMem_off h
  have a8 : ∀ c d : Word, top + c + d = top + (c + d) := fun c d => BitVec.add_assoc _ _ _
  obtain ⟨g1, g2, g3, g4, g5, g6, -⟩ := h
  unfold XS
  simp only [vecCap_eq, vecLen_eq] at g2 g3 g4 g5 g6 ⊢
  rw [next_slot hlim (by decide), rd _ (by decide), rd _ (by decide), rd _ (by decide), a8, a8, a8,
    rd _ (by decide), rd _ (by decide)]
  refine ⟨g1, g2, g3, g4, ?_, ?_, ?_⟩
  · rw [← a8]; exact g5
  · rw [← a8]; exact g6
  · simp only [BitVec.reduceAdd, MachineState.getMem_setMem_eq, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hn]; exact hl

set_option rv_sym.heap true in
/-- **From label 208** (pc 416) with no abort: `count`'s length written, the next table's head (pc 424) or the
    loop's exit (pc 630). -/
theorem pe_okB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (_hL : L.WF p)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + 544 ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    {N1 k : Nat}
    (h424 : ∀ R M, OInB env top ret regs m N1 (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 424, ret, top⟩ :: rest, R, M⟩)
    (h630 : ∀ R M, MSB env top ret regs m N1 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, P208B env top ret regs m N1 k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 416, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨MT, B, hcx, hq, hl, nC, r2, r27, r21, r9, r20, hk, hnm, r18, hle, hcap, hS, hTM, hnC, hX⟩
  have hSF := SFc.setlen hneed hS hcap
  have hM := hS.1
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM := hM.1.2.1
  have hl6 : hl.toNat ≤ 6 := by have := hS.2.2.2.1.2.1; omega
  have hn64 : nC < 2 ^ 64 := by
    have := hS.2.2.2.2.2.2.2.1.1.2.1.2.2.2
    simp only [Runtime.GrowOne.rvCapAt_eq] at this; rw [vecCap_eq] at hcap; omega
  have hX' := XS.setlen hneed hX hn64 hnC
  have ha98 : (top + 18446744073709551224#64).toNat % 8 = 0 := by
    obtain ⟨s, hs⟩ : ∃ s, top.toNat = s + 392 := ⟨top.toNat - 392, by omega⟩
    rw [top_sub (k := 392) rfl (by omega), hs, Nat.add_sub_cancel]; omega
  have hM6 : outerB (k + 1) ≤ outerB 6 := outerB_mono (by omega)
  replace hSF := fun _ : True => hSF
  replace hX' := fun _ : True => hX'
  replace hTM := fun _ : True => hTM
  clear hS hX
  rv_introT r2
  rv_symT hp stop [424, 630] with [_hL]
  all_goals first
    | (refine h630 _ _ ⟨MT, B, hcx, hq, hl, ?_, ?_, ?_, hTM trivial, ?_⟩
       · rw [Tactic.rf_get_x2]
       · rw [Tactic.rf_get_x19, r9]
       · rw [r18]; exact hSF trivial
       · rw [r18]; exact Nat.le_trans (hX' trivial).1 (Nat.add_le_add_left hM6 _))
    | (refine h424 _ _ ⟨MT, B, hcx, hq, hl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hnm, hTM trivial, ?_⟩
       · rw [Tactic.rf_get_x2]
       · rw [Tactic.rf_get_x27, r27, BitVec.ofNat_add_ofNat]
       · rw [Tactic.rf_get_x21, r21]
       · rw [Tactic.rf_get_x19, r9]
       · rw [Tactic.rf_get_x20, r20]
       · have h := ‹¬R .x27 + 1#64 = R .x21›
         rw [r27, r21, BitVec.ofNat_add_ofNat] at h
         by_contra hc
         exact h (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega))
       · rw [r18]; exact hSF trivial
       · rw [r18]; exact hX' trivial)

/-- **Table `k`'s body with no abort**, from the outer loop's head (pc 424) to the next table's head or the loop's
    exit. -/
theorem ob_okB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needE needC needR needA needCo needL needD needP : Nat} (hnE : 544 + needE ≤ need)
    (hnC : 544 + needC ≤ need) (hnR : 544 + needR ≤ need) (hnA : 544 + needA ≤ need) (hnCo : 544 + needCo ≤ need)
    (hnL : 544 + needL ≤ need) (hnD : 544 + needD ≤ need) (hnP : 544 + needP ≤ need)
    (hext : HoldsT env p L.extendTrustedMapIterVecFH61757d77.idx needE (ExtendTrustedB.PreB env)
      (fun regs m r' m' => ExtendTrustedBParts.PostKB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + ExtendTrustedBParts.etBudget regs m) ExtendTrustedT.OutT)
    (hcc : HoldsT env p L.countColumns.idx needC TableB.OpPre
      (fun r m r' m' => (Spec.Layout.Table.CountColumnsPost env r m r' m' ∧ CountColumnsWinT.SliceIn r m r' m') ∧
        (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hres : Runtime.ReserveB.ReserveSpecBW env 8 48 p L.vecBusBlock_Reserve.idx needR)
    (halloc : StateDerivedB.AllocW env p L.alloc.idx needA)
    (hcol : HoldsT env p L.col.idx needCo (ColB.ColPreB env)
      (fun regs m r' m' => (Spec.Layout.Constant.Post env (Model.colRust (regs .x11).toNat (regs .x12).toNat) regs
        m r' m' ∧ TermAlT.FormAl m' (regs .x10)) ∧ (env.next m').toNat ≤ (env.next m).toNat + ColB.colBudget regs m)
      Spec.Layout.Term.Out)
    (hcl : ExtendTrustedB.CloneFormsW env p L.clone.idx needL)
    (hdr : DropNB env p L.dropGlueVecForm.idx needD)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) {N1 k : Nat} (hroom : N1 + outerB 6 ≤ env.heapEnd.toNat)
    (h424 : ∀ R M, OInB env top ret regs m N1 (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 424, ret, top⟩ :: rest, R, M⟩)
    (h630 : ∀ R M, MSB env top ret regs m N1 R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, OInB env top ret regs m N1 k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 424, ret, top⟩ :: rest, R, M⟩ :=
  have he := pe_okB hp hL (by omega) hW h16 h424 h630
  pa_okB hp hL hnE hext hneed hW h16 hpre hroom (pb_okB hp hL hnE hext hneed hW h16 hroom
    (pc_okB hp hL hnC hnR hcc hres hneed hW h16 hroom
      (fun _ => in_loopB hp hL hnA hnCo hnL hnD hnP halloc hcol hcl hdr hpanic hneed hW h16 hroom he 0) he))

/-- **The outer loop with no abort** (pc 424 to 630), by induction on the tables left: `OuterTnB`. -/
theorem outer_okB {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needE needC needR needA needCo needL needD needP : Nat} (hnE : 544 + needE ≤ need)
    (hnC : 544 + needC ≤ need) (hnR : 544 + needR ≤ need) (hnA : 544 + needA ≤ need) (hnCo : 544 + needCo ≤ need)
    (hnL : 544 + needL ≤ need) (hnD : 544 + needD ≤ need) (hnP : 544 + needP ≤ need)
    (hext : HoldsT env p L.extendTrustedMapIterVecFH61757d77.idx needE (ExtendTrustedB.PreB env)
      (fun regs m r' m' => ExtendTrustedBParts.PostKB env regs m r' m' ∧
        (env.next m').toNat ≤ (env.next m).toNat + ExtendTrustedBParts.etBudget regs m) ExtendTrustedT.OutT)
    (hcc : HoldsT env p L.countColumns.idx needC TableB.OpPre
      (fun r m r' m' => (Spec.Layout.Table.CountColumnsPost env r m r' m' ∧ CountColumnsWinT.SliceIn r m r' m') ∧
        (env.next m').toNat ≤ (env.next m).toNat + 0))
    (hres : Runtime.ReserveB.ReserveSpecBW env 8 48 p L.vecBusBlock_Reserve.idx needR)
    (halloc : StateDerivedB.AllocW env p L.alloc.idx needA)
    (hcol : HoldsT env p L.col.idx needCo (ColB.ColPreB env)
      (fun regs m r' m' => (Spec.Layout.Constant.Post env (Model.colRust (regs .x11).toNat (regs .x12).toNat) regs
        m r' m' ∧ TermAlT.FormAl m' (regs .x10)) ∧ (env.next m').toNat ≤ (env.next m).toNat + ColB.colBudget regs m)
      Spec.Layout.Term.Out)
    (hcl : ExtendTrustedB.CloneFormsW env p L.clone.idx needL)
    (hdr : DropNB env p L.dropGlueVecForm.idx needD)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx needP) :
    OuterTnB env p i need := by
  intro Q ret top rest regs m N1 hneed hW h16 hpre hroom h630
  have key : ∀ d k, 6 - k = d → ∀ R M, OInB env top ret regs m N1 k R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 424, ret, top⟩ :: rest, R, M⟩ := by
    intro d
    induction d with
    | zero =>
      intro k hk R M hI
      obtain ⟨_, _, _, _, hl, _, _, _, _, _, hkl, hS, _⟩ := hI
      have := hS.2.2.2.1.2.1
      omega
    | succ d ih =>
      intro k hk
      exact ob_okB hp hL hnE hnC hnR hnA hnCo hnL hnD hnP hext hcc hres halloc hcol hcl hdr hpanic hneed hW h16
        hpre hroom (ih (k + 1) (by omega)) h630
  exact key _ 0 rfl

end Rv64mc.Proof.Layout.BuildLayoutB

/-- info: 'Rv64mc.Proof.Layout.BuildLayoutB.outer_okB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Layout.BuildLayoutB.outer_okB
