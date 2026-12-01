/-
  Rv64mc.Proof.Layout.BuildLayoutT.OuterE

  `build_layout`'s outer loop closed: label 208 (`count`'s length written, `SFc.setlen`; the next table's head or the
  loop's exit, `pe_ok`), table `k`'s body from its head (`ob_ok`: `pa_ok`, `pb_ok`, `pc_ok`, `in_loop`, `pe_ok`), and
  the loop by `Total.loop` on the tables left (`outer_ok`), giving `OuterTn`.

  ## Main results

  * `SFc.setlen`, `pe_ok`, `ob_ok`, `outer_ok`
-/

import Rv64mc.Proof.Layout.BuildLayoutT.OuterL
import Rv64mc.Proof.Layout.BuildLayoutT.OuterStmt

namespace Rv64mc.Proof.Layout.BuildLayoutT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Layout.StateDerivedT (get_ne top_sub)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Gen.Verifier.Layout.BuildLayout (Link tmpl)

variable {env : Env}

/-- **`count`'s length written** (label 209): `SFc` with `nC` blocks, `nC` stored as the length, gives `SF`. -/
theorem SFc.setlen {M MT : MachineState} {top ret : Word} {regs : Reg → Word} {m : MachineState}
    {B hc hp hl : Word} {nC : Nat} (hlim : env.stackLimit.toNat + 544 ≤ top.toNat)
    (hS : SFc env top ret regs m MT B hc hp hl nC M) (hn : nC ≤ (vecCap M (hC top)).toNat) :
    SF env top ret regs m MT B hc hp hl (M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC)) := by
  obtain ⟨hM, ⟨f1, f2, f3⟩, ⟨w0, w10, w18, w38, w40, w48, w50⟩, ⟨hb, h1, h2, h3⟩, ⟨hT, hw, ha, hB, hnT, hK⟩,
    vP, vQ, vC, dPQ, dPC, dQC⟩ := hS
  have hlay := env.layout
  have hnx := hM.1.2.1
  have hN : env.next (M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC)) = env.next M :=
    next_slot hlim (by decide)
  have hK' : Kb (env.next M).toNat M (M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC)) :=
    (Kb.refl _ _).slot hlim hnx (by decide)
  have rd : ∀ c : Word, 18446744073709551072 ≤ c.toNat → c ≠ 18446744073709551224#64 →
      (M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC)).getMem (top + c) = M.getMem (top + c) :=
    fun c _ h => Transcript.getMem_setMem_off h
  have a8 : ∀ c d : Word, top + c + d = top + (c + d) := fun c d => BitVec.add_assoc _ _ _
  have iP := fun x => InB.congr (x := x) (M := M) (h := hP top)
    (M' := M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC))
    (by rw [vecCap_eq, vecCap_eq, rd _ (by decide) (by decide)])
    (by rw [vecPtr_eq, vecPtr_eq, a8, rd _ (by decide) (by decide)])
  have iQ := fun x => InB.congr (x := x) (M := M) (h := hQ top)
    (M' := M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC))
    (by rw [vecCap_eq, vecCap_eq, rd _ (by decide) (by decide)])
    (by rw [vecPtr_eq, vecPtr_eq, a8, rd _ (by decide) (by decide)])
  have cC : vecCap (M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC)) (hC top) = vecCap M (hC top) := by
    rw [vecCap_eq, vecCap_eq, rd _ (by decide) (by decide)]
  have pC : vecPtr (M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC)) (hC top) = vecPtr M (hC top) := by
    rw [vecPtr_eq, vecPtr_eq, a8, rd _ (by decide) (by decide)]
  have iC := fun x => InB.congr (x := x) cC pC
  have lC : (vecLen (M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC)) (hC top)).toNat = nC := by
    rw [vecLen_eq, a8]
    simp only [BitVec.reduceAdd, MachineState.getMem_setMem_eq, BitVec.toNat_ofNat]
    have := vC.1.2.1.2.2.2; simp only [Runtime.GrowOne.rvCapAt_eq] at this; rw [vecCap_eq] at hn; omega
  have lP : vecLen (M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC)) (hP top) = vecLen M (hP top) := by
    rw [vecLen_eq, vecLen_eq, a8, rd _ (by decide) (by decide)]
  have lQ : vecLen (M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC)) (hQ top) = vecLen M (hQ top) := by
    rw [vecLen_eq, vecLen_eq, a8, rd _ (by decide) (by decide)]
  have keep : ∀ {o : Word} {k : Nat}, VI env (env.next MT).toNat M (hP top) (hQ top) (hC top) o k →
      o = hP top ∨ o = hQ top → VI env (env.next MT).toNat (M.setMem (top + 18446744073709551224#64)
        (BitVec.ofNat 64 nC)) (hP top) (hQ top) (hC top) o k := fun {o k} hv ho => by
    rcases ho with rfl | rfl
    · exact hv.keep (by rw [hN]) hK' (rd _ (by decide) (by decide)) (by rw [a8, rd _ (by decide) (by decide)])
        (by rw [a8, rd _ (by decide) (by decide)]) iP iQ iC
    · exact hv.keep (by rw [hN]) hK' (rd _ (by decide) (by decide)) (by rw [a8, rd _ (by decide) (by decide)])
        (by rw [a8, rd _ (by decide) (by decide)]) iP iQ iC
  refine ⟨ms hlim (by decide) (by decide) hM, ⟨by rw [rd _ (by decide) (by decide)]; exact f1,
    by rw [rd _ (by decide) (by decide)]; exact f2, by rw [rd _ (by decide) (by decide)]; exact f3⟩,
    ⟨by rw [rd _ (by decide) (by decide)]; exact w0, by rw [rd _ (by decide) (by decide)]; exact w10,
    by rw [rd _ (by decide) (by decide)]; exact w18, by rw [rd _ (by decide) (by decide)]; exact w38,
    by rw [rd _ (by decide) (by decide)]; exact w40, by rw [rd _ (by decide) (by decide)]; exact w48,
    by rw [rd _ (by decide) (by decide)]; exact w50⟩, ⟨hb.mono (by rw [hN]), h1, h2, h3⟩,
    ⟨hT, hw, ha, hB, by rw [hN]; exact hnT, hK.trans hK' hnT⟩, by rw [lP]; exact keep vP (.inl rfl),
    by rw [lQ]; exact keep vQ (.inr rfl), ?_, ?_, ?_, ?_⟩
  · rw [lC]
    obtain ⟨hV, hnc, hbC, hBC⟩ := vC
    have hw := hV.1
    have hlt := FormReprT.vecT_lt hV
    have hbuf := PairFormT.vecT_bufCap hV
    have hc63 := hV.2.1.2.2.2
    simp only [Runtime.GrowOne.rvCapAt_eq] at hc63
    have q16 : top + 18446744073709551208#64 + 16#64 = top + 18446744073709551224#64 := by rw [a8]; rfl
    refine ⟨vecT_of hw hV.2.1.2.1 (rd _ (by decide) (by decide)) (by rw [a8, rd _ (by decide) (by decide)])
      (by rw [q16, MachineState.getMem_setMem_eq]) ?_ ?_ hc63, by rw [cC]; exact hn, by rw [cC, pC]; exact hbC,
      fun j hj => ?_⟩
    · rw [vecCap_eq, vecPtr_eq, a8] at hbuf; exact hbuf.mono (by rw [hN])
    · have e : (vecCap M (hC top)).toNat = (M.getMem (top + 18446744073709551208#64)).toNat := by rw [vecCap_eq]
      simp only [BitVec.toNat_ofNat]; omega
    · obtain ⟨hf, ho⟩ := hBC j (by omega)
      obtain ⟨e, -, hb⟩ := VI.blk_lt ⟨hV, hnc, hbC, hBC⟩ (show j < nC by omega)
      rw [pC]
      obtain ⟨hf', hsub⟩ := ExtendTrustedT.VecFormT.keep' hf (by rw [hN]) (fun b h1 h2 => hK' b (by
        unfold ExtendTrustedT.bufHi at hb; omega)) fun x hx => hK' x (ExtendTrustedT.VecFormT.foot_lt hf hx)
      refine ⟨hf', fun b hb' => ?_⟩
      obtain ⟨o1, o2, o3⟩ := ho b (hsub b hb')
      exact ⟨fun h => o1 ((iP b).1 h), fun h => o2 ((iQ b).1 h), fun h => o3 ((iC b).1 h)⟩
  all_goals
    have cP : vecCap (M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC)) (hP top) = vecCap M (hP top) := by
      rw [vecCap_eq, vecCap_eq, rd _ (by decide) (by decide)]
    have pP : vecPtr (M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC)) (hP top) = vecPtr M (hP top) := by
      rw [vecPtr_eq, vecPtr_eq, a8, rd _ (by decide) (by decide)]
    have cQ : vecCap (M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC)) (hQ top) = vecCap M (hQ top) := by
      rw [vecCap_eq, vecCap_eq, rd _ (by decide) (by decide)]
    have pQ : vecPtr (M.setMem (top + 18446744073709551224#64) (BitVec.ofNat 64 nC)) (hQ top) = vecPtr M (hQ top) := by
      rw [vecPtr_eq, vecPtr_eq, a8, rd _ (by decide) (by decide)]
    unfold Disj ExtendTrustedT.bufHi
  · rw [cP, pP, cQ, pQ]; exact dPQ
  · rw [cP, pP, cC, pC]; exact dPC
  · rw [cQ, pQ, cC, pC]; exact dQC

set_option rv_sym.heap true in
/-- **From label 208** (pc 416): `count`'s length written, the next table's head (pc 424) or the loop's exit
    (pc 630). -/
theorem pe_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (_hL : L.WF p)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hneed : env.stackLimit.toNat + 544 ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0) {k : Nat}
    (h424 : ∀ R M, OIn env top ret regs m (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 424, ret, top⟩ :: rest, R, M⟩)
    (h630 : ∀ R M, MS env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, P208 env top ret regs m k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 416, ret, top⟩ :: rest, R, M⟩ := by
  rintro R M ⟨MT, B, hcx, hq, hl, nC, r2, r27, r21, r9, r20, hk, hnm, r18, hle, hcap, hS⟩
  have hSF := SFc.setlen hneed hS hcap
  have hM := hS.1
  have hWM : Windows env top M := hW.after hM.2.1 hM.1.1
  have hS0 := hM.2.2.1
  have hnM := hM.1.2.1
  have hl6 : hl.toNat ≤ 6 := by have := hS.2.2.2.1.2.1; omega
  have ha98 : (top + 18446744073709551224#64).toNat % 8 = 0 := by
    obtain ⟨s, hs⟩ : ∃ s, top.toNat = s + 392 := ⟨top.toNat - 392, by omega⟩
    rw [top_sub (k := 392) rfl (by omega), hs, Nat.add_sub_cancel]; omega
  replace hSF := fun _ : True => hSF
  clear hS
  rv_introT r2
  rv_symT hp stop [424, 630] with [_hL]
  all_goals first
    | (refine h630 _ _ ⟨MT, B, hcx, hq, hl, ?_, ?_, ?_⟩
       · rw [Tactic.rf_get_x2]
       · rw [Tactic.rf_get_x19, r9]
       · rw [r18]; exact hSF trivial)
    | (refine h424 _ _ ⟨MT, B, hcx, hq, hl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hnm⟩
       · rw [Tactic.rf_get_x2]
       · rw [Tactic.rf_get_x27, r27, BitVec.ofNat_add_ofNat]
       · rw [Tactic.rf_get_x21, r21]
       · rw [Tactic.rf_get_x19, r9]
       · rw [Tactic.rf_get_x20, r20]
       · have h := ‹¬R .x27 + 1#64 = R .x21›
         rw [r27, r21, BitVec.ofNat_add_ofNat] at h
         by_contra hc
         exact h (BitVec.eq_of_toNat_eq (by simp only [BitVec.toNat_ofNat]; omega))
       · rw [r18]; exact hSF trivial)

/-- **Table `k`'s body**, from the outer loop's head (pc 424) to the next table's head or the loop's exit. -/
theorem ob_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needE needC needR needA needCo needL needD needP : Nat} (hnE : 544 + needE ≤ need)
    (hnC : 544 + needC ≤ need) (hnR : 544 + needR ≤ need) (hnA : 544 + needA ≤ need) (hnCo : 544 + needCo ≤ need)
    (hnL : 544 + needL ≤ need) (hnD : 544 + needD ≤ need) (hnP : 544 + needP ≤ need)
    (hext : ExtKeepSpec env p L.extendTrustedMapIterVecFH61757d77.idx needE)
    (hcc : CountColumnsWinT.SpecT env p L.countColumns.idx needC)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 48 p L.vecBusBlock_Reserve.idx needR)
    (halloc : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hcol : ColAlT.colSpecT env p L.col.idx needCo) (hcl : CloneFormsFreshT.SpecT env p L.clone.idx needL)
    (hdr : Runtime.DropT.DropSpecT env p L.dropGlueVecForm.idx needD)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx needP)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hneed : env.stackLimit.toNat + need ≤ top.toNat) (hW : Windows env top m) (h16 : top.toNat % 16 = 0)
    (hpre : PreT env regs m) {k : Nat}
    (h424 : ∀ R M, OIn env top ret regs m (k + 1) R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 424, ret, top⟩ :: rest, R, M⟩)
    (h630 : ∀ R M, MS env top ret regs m R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 630, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, OIn env top ret regs m k R M → rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 424, ret, top⟩ :: rest, R, M⟩ :=
  have he := pe_ok hp hL (by omega) hW h16 h424 h630
  pa_ok hp hL hnE hext hstop hneed hW h16 hpre (pb_ok hp hL hnE hext hstop hneed hW h16
    (pc_ok hp hL hnC hnR hcc hres hstop hneed hW h16
      (fun _ => in_loop hp hL hnA hnCo hnL hnD hnP halloc hcol hcl hdr hpanic hstop hneed hW h16 he 0) he))

/-- **The outer loop** (pc 424 to 630), by `Total.loop` on the tables left: `OuterTn`. -/
theorem outer_ok {p : Lprog (Op Reg) Reg} {i : Nat} {L : Link} (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needE needC needR needA needCo needL needD needP : Nat} (hnE : 544 + needE ≤ need)
    (hnC : 544 + needC ≤ need) (hnR : 544 + needR ≤ need) (hnA : 544 + needA ≤ need) (hnCo : 544 + needCo ≤ need)
    (hnL : 544 + needL ≤ need) (hnD : 544 + needD ≤ need) (hnP : 544 + needP ≤ need)
    (hext : ExtKeepSpec env p L.extendTrustedMapIterVecFH61757d77.idx needE)
    (hcc : CountColumnsWinT.SpecT env p L.countColumns.idx needC)
    (hres : Runtime.ReserveT.ReserveSpecT env 8 48 p L.vecBusBlock_Reserve.idx needR)
    (halloc : HoldsT env p L.alloc.idx needA AllocPre (AllocPost env) (Stop := AbortStop))
    (hcol : ColAlT.colSpecT env p L.col.idx needCo) (hcl : CloneFormsFreshT.SpecT env p L.clone.idx needL)
    (hdr : Runtime.DropT.DropSpecT env p L.dropGlueVecForm.idx needD)
    (hpanic : Runtime.Aborts env p L.panicNounwindFmt.idx needP) :
    OuterTn env p i need := by
  intro Q ret top rest regs m hstop hneed hW h16 hpre h630
  have key : ∀ d k, 6 - k = d → ∀ R M, OIn env top ret regs m k R M →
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
      exact ob_ok hp hL hnE hnC hnR hnA hnCo hnL hnD hnP hext hcc hres halloc hcol hcl hdr hpanic hstop hneed hW h16
        hpre (ih (k + 1) (by omega)) h630
  exact key _ 0 rfl

/-- info: 'Rv64mc.Proof.Layout.BuildLayoutT.outer_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms outer_ok

end Rv64mc.Proof.Layout.BuildLayoutT
