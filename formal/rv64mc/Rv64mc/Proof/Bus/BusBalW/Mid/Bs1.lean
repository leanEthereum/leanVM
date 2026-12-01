/-
  Rv64mc.Proof.Bus.BusBalW.Mid.Bs1

  The bytecode's share's first part (instructions 266 to 298) of `verify_bus_balance` with values: `BusBalT.bs1_ok`'s
  steps over `next_scalar`'s and `sumcheck`'s functional contracts (`ns_sealedF`, `scb_sealedF`, the sumcheck at
  the share's state and value, both fixed before the run by the mirror), from `C2InvFB` to `S1F`, or to an error's
  start (548, 704) with the mirror failing.

  ## Main results

  * `bs1_okF`
-/

import Rv64mc.Proof.Bus.BusBalW.Mid.S1
import Rv64mc.Proof.Bus.BusBalW.Mid.Keep

namespace Rv64mc.Proof.Bus.BusBalW.Mid

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (Ctx BaseM BS1Inv C2Inv CMem SlPre SlPost ScbPre ScbPost FSlot FR slot_al bs_slot
  next_slot ns_not_out cmem_keep claimsC_keep)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

-- The executor's run over both calls and its five continuations with the mirror's values exceed the default.
set_option maxHeartbeats 420000 in
set_option rv_sym.heap true in
/-- **The share and the sumcheck, with values**: `S1F`, or an error's start (548, 704) with the mirror failing. -/
theorem bs1_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needS : Nat} (hnN : 1152 + needN ≤ need) (hnS : 1152 + needS ≤ need)
    (hns : Transcript.NextScalarT.specT env p L.nextScalar.idx needN)
    (hnsP : NextScalar.spec env p L.nextScalar.idx needN)
    (hsc : Transcript.SumcheckW.FnT env p L.sumcheck.idx needS) (hst : EqStatic env L)
    (hstW : inWindow L.d_c96_2ea9ab91.addr (24 * 4) = true ∧ L.d_c96_2ea9ab91.addr.toNat % 8 = 0)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hcm : Common env a p i need Q ret top rest regs m)
    (hnext : ∀ R M, S1F env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 596, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, C2InvFB env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 532, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hstop, hstk, h16, hW, hC, hA, hx2, -, herr⟩ := hcm
  intro R M hFB
  obtain ⟨⟨h2, h8, h22, h23, h19, h18, h24, h26, h27, h20, h21, h25, hB, hL3, hWv, hWl, hPt, hVa, hMe, hCl⟩,
    v, tc, hG, ⟨hT, hpf⟩, hMV⟩ := midV_of hFB
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have ht : 1152 ≤ top.toNat := by omega
  obtain ⟨share, t1, hs1⟩ : ∃ share t1, ∀ x t', Model.TM.nextScalar.run tc = some (x, t') →
      x = share ∧ t' = t1 := by
    cases h : Model.TM.nextScalar.run tc with
    | none => exact ⟨0, tc, fun _ _ h' => by cases h'⟩
    | some q => exact ⟨q.1, q.2, fun x t' h' => by cases h'; exact ⟨rfl, rfl⟩⟩
  have hns' := ns_sealedF (ret := ret) hns hnsP hA hC hx2 hlim hW.top_le tc
  have hsc' := scb_sealedF (ret := ret) hsc hA hC hx2 hlim hW.top_le t1 share 3 (List.replicate 4 none)
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = regs .x11 ∧ R .x18 = m.getMem (regs .x11 + 160#64) := ⟨h2, h8, h22, h23, h18⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro (show CMem env top m M (regs .x11) from
    ⟨hL3, hWv, hWl, hPt, hVa, hMe⟩) hCl))
  have hCX := PLift.up hC
  have hY := PLift.up (And.intro h24 (And.intro h26 (And.intro h27 (And.intro h20 (And.intro h21 h25)))))
  have hVX := PLift.up (And.intro hG (And.intro hT (And.intro hpf (And.intro hMV (And.intro hs1
    (And.intro hst hA))))))
  clear hB h2 h8 h22 h23 hC h19 h18 h24 h26 h27 h20 h21 h25 hL3 hWv hWl hPt hVa hMe hCl hG hT hpf hMV hs1 hst hA
  rv_introT hR
  rv_symT hp stop [596, 548, 704] with [hL, hlim] using [hns', hsc']
  · unfold NsPreF SlPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false]
    exact ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, trivial, hX.down.1⟩, hVX.down.2.1⟩
  · have hQ1 := hret1_16
    unfold NsPostF SlPost at hret1_16
    obtain ⟨-, ee1, ee2, hT1⟩ := nsQ_ok (S := top + 18446744073709551176#64) hQ1 rfl rfl hVX.down.2.2.2.2.1 hc
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at ee1 ee2
    have hB1 := hret1_16.1.1
    have hO := hCX.down.tO
    have hB1' := bs_slot hO hlim (c := 18446744073709551024#64) (v := m1.getMem (top + 18446744073709551184#64))
      (by decide) (by decide) hB1
    have hs1 := env.static_setMem_stack (env.static_setMem_stack hret1_15 (a := top + 18446744073709551024#64)
      (v := m1.getMem (top + 18446744073709551184#64)) (by tn)) (a := top + 18446744073709551032#64)
      (v := m1.getMem (top + 18446744073709551192#64)) (by tn)
    unfold ScbPreF
    refine ⟨?_, ?_, rfl, ee1, ee2, ⟨rfl, eqs_at hVX.down.2.2.2.2.2.1 hs1⟩, .inr hVX.down.2.2.2.2.2.1.1⟩
    · unfold ScbPre FSlot
      simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x15,
        Tactic.rf_get_x16, reduceCtorEq, ite_false]
      refine ⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, trivial, .inr ⟨?_, ?_⟩, ?_⟩
      · rw [hL.d_c96_2ea9ab91]; exact hstW.1
      · rw [hL.d_c96_2ea9ab91]; exact hstW.2
      · exact bs_slot hO hlim (c := 18446744073709551032#64) (by decide) (by decide) hB1'
    · have hA := hVX.down.2.2.2.2.2.2
      exact tr_set hA hx2 hCX.down hlim hB1' (tr_set hA hx2 hCX.down hlim hB1 hT1 (by decide)) (by decide)
  · have hQ1 := hret1_16
    have hQ2 := hret2_16
    unfold ScbPostF ScbPost at hret2_16
    obtain ⟨h1, -, -, -⟩ := nsQ_ok (S := top + 18446744073709551176#64) hQ1 rfl rfl hVX.down.2.2.2.2.1 hc_1
    have h2 := scQ_err (S := top + 18446744073709551176#64) hQ2 rfl rfl hc
    refine herr 704 (by unfold ErrPc; omega) _ _ ⟨⟨rfl, rfl, hret2_16.1.1, fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun _ => rfl, fun h => absurd h (by decide)⟩, ?_⟩
    rw [hVX.down.1, fromShare_run, h1, Option.bind_some, h2]
    rfl
  · have hQ1 := hret1_16
    have hQ2 := hret2_16
    unfold NsPostF SlPost at hret1_16
    unfold ScbPostF at hret2_16
    replace hret2_16 := hret2_16.1
    obtain ⟨h1, ee1, ee2, -⟩ := nsQ_ok (S := top + 18446744073709551176#64) hQ1 rfl rfl hVX.down.2.2.2.2.1 hc_1
    obtain ⟨pt, c, t2, h2, hFr, ec1, ec2, hT2⟩ := scQ_ok (S := top + 18446744073709551176#64) hQ2 rfl rfl hc
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at ee1 ee2 ec1 ec2
    unfold ScbPost at hret2_16
    simp only [updReg, Tactic.rf_get_x10, Tactic.rf_get_x16, reduceCtorEq, ite_false] at hret2_16
    obtain ⟨hB2, -, -, hV2⟩ := hret2_16
    obtain ⟨hV, hL2⟩ := hV2 hc
    obtain ⟨hpl, hpE, hpL⟩ := fresh_pt hFr hL2
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpE hpL
    obtain ⟨-, hCm, hCl⟩ := hX.down
    obtain ⟨y1, y2, y3, y4, y5, y6⟩ := hY.down
    obtain ⟨hG, hT, hpf, hMV, -, -, hA⟩ := hVX.down
    have hlay := env.layout
    have hO := hCX.down.tO
    have es : (top + 18446744073709550464#64).toNat = top.toNat - 1152 := by tn
    have eS : (top + 18446744073709551176#64).toNat = top.toNat - 440 := by tn
    have e1 : (top + 18446744073709551024#64).toNat = top.toNat - 592 := by tn
    have e2 : (top + 18446744073709551032#64).toNat = top.toNat - 584 := by tn
    have e3 : (top + 18446744073709550640#64).toNat = top.toNat - 976 := by tn
    have e4 : (top + 18446744073709550632#64).toNat = top.toNat - 984 := by tn
    have n1 := hret1_14.1
    have n2 := hret2_14.1
    simp (disch := decide) only [next_slot hlim] at n2
    have hr10 : ∀ r : Reg → Word, ∀ v : Word, updReg r Reg.x1 v Reg.x10 = r Reg.x10 := fun r v => by
      simp only [updReg, reduceCtorEq, ite_false]
    have hr11 : ∀ r : Reg → Word, ∀ v : Word, updReg r Reg.x1 v Reg.x11 = r Reg.x11 := fun r v => by
      simp only [updReg, reduceCtorEq, ite_false]
    have K2 : ∀ x : Word, top.toNat - 1152 ≤ x.toNat → x.toNat < top.toNat - 440 → x.toNat ≠ top.toNat - 976 →
        x.toNat ≠ top.toNat - 984 →
        (((MachineState.setMem m2 (top + 18446744073709550640#64)
          (MachineState.getMem m2 (top + 18446744073709551200#64))).setMem
            (top + 18446744073709550632#64) (MachineState.getMem m2 (top + 18446744073709551208#64)))).getMem x =
          ((MachineState.setMem m1 (top + 18446744073709551024#64)
            (MachineState.getMem m1 (top + 18446744073709551184#64))).setMem
              (top + 18446744073709551032#64) (MachineState.getMem m1 (top + 18446744073709551192#64))).getMem x :=
        fun x h1 h2 h3 h4 => by
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e4]; exact h4)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e3]; exact h3)),
        keep2_2 x (by rw [es]; simp (disch := decide) only [next_slot hlim]; omega)
          (ns_not_out hCX.down (S := top + 18446744073709551176#64) (by rw [hr10]; rfl)
            (by rw [hr11]; rfl) (by omega) (by rw [eS]; omega))]
    have K : ∀ x : Word, (x.toNat < (env.next M).toNat ∨ (top.toNat - 1152 ≤ x.toNat ∧ x.toNat < top.toNat - 984) ∨
        (top.toNat - 968 ≤ x.toNat ∧ x.toNat < top.toNat - 592) ∨
        (top.toNat - 576 ≤ x.toNat ∧ x.toNat < top.toNat - 440)) →
        (((MachineState.setMem m2 (top + 18446744073709550640#64)
          (MachineState.getMem m2 (top + 18446744073709551200#64))).setMem
            (top + 18446744073709550632#64) (MachineState.getMem m2 (top + 18446744073709551208#64)))).getMem x =
          M.getMem x := fun x hx => by
      have hx1 : x.toNat < top.toNat - 440 := by omega
      rw [MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e4]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e3]; omega)),
        keep2_2 x (by rw [es]; simp (disch := decide) only [next_slot hlim]; omega)
          (ns_not_out hCX.down (S := top + 18446744073709551176#64) (by rw [hr10]; rfl)
            (by rw [hr11]; rfl) (by omega) (by rw [eS]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e2]; omega)),
        MachineState.getMem_setMem_ne (Tactic.ne_of_toNat (by rw [e1]; omega)),
        keep1_2 x (by rw [es]; omega)
          (ns_not_out hCX.down (S := top + 18446744073709551176#64) (by rw [hr10]; rfl)
            (by rw [hr11]; rfl) (by omega) (by rw [eS]; omega))]
    have nF : (env.next M).toNat ≤ (env.next (((MachineState.setMem m2 (top + 18446744073709550640#64)
        (MachineState.getMem m2 (top + 18446744073709551200#64))).setMem
          (top + 18446744073709550632#64) (MachineState.getMem m2 (top + 18446744073709551208#64))))).toNat := by
      simp (disch := decide) only [next_slot hlim]; omega
    have eC : (top + 18446744073709550968#64).toNat = top.toNat - 648 := by tn
    have kF : ∀ a b, top.toNat - 1152 ≤ a → (b ≤ top.toNat - 984 ∨ (top.toNat - 968 ≤ a ∧ b ≤ top.toNat - 592) ∨
        (top.toNat - 576 ≤ a ∧ b ≤ top.toNat - 440)) → FR a b M _ := fun a b ha hb x h1 h2 => K x (.inr (by omega))
    have hv := GkrT.vecOk_of hV
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv
    have hL2' := hL2
    rw [Runtime.VecHdrT.vecLen_eq, BitVec.add_assoc] at hL2'
    simp only [BitVec.reduceAdd] at hL2'
    rw [hL2'] at hv
    have hn2 := hB2.1.1.2.1
    have hk2 : Kv env top m2 (((MachineState.setMem m2 (top + 18446744073709550640#64)
        (MachineState.getMem m2 (top + 18446744073709551200#64))).setMem
          (top + 18446744073709550632#64) (MachineState.getMem m2 (top + 18446744073709551208#64)))) :=
      (kv_set hlim hn2 (by decide) (not_vw ht e3 (by omega) (by omega))).trans
        (kv_set hlim (by rw [next_slot hlim (by decide)]; exact hn2) (by decide)
          (not_vw ht e4 (by omega) (by omega)))
    have hkM : Kv env top M (((MachineState.setMem m2 (top + 18446744073709550640#64)
        (MachineState.getMem m2 (top + 18446744073709551200#64))).setMem
          (top + 18446744073709550632#64) (MachineState.getMem m2 (top + 18446744073709551208#64)))) :=
      ⟨nF, fun x hx => K x (by rcases hx with hx | hx; exact .inl hx; exact .inr (vw_rng hx))⟩
    have hB2' := bs_slot hO hlim (c := 18446744073709550640#64) (v := m2.getMem (top + 18446744073709551200#64))
      (by decide) (by decide) hB2
    refine hnext _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, y1, y2, y3, y4, y5, y6, hL2',
      bs_slot hO hlim (c := 18446744073709550632#64) (by decide) (by decide) hB2',
      cmem_keep hCm hlim (kF _ _ (by omega) (.inl (by omega))) (kF _ _ (by omega) (.inr (.inl ⟨by omega, by omega⟩)))
        (kF _ _ (by omega) (.inr (.inl ⟨by omega, by omega⟩))) nF,
      claimsC_keep hCl nF (fun b h3 h4 => kF (top.toNat - 648) (top.toNat - 624) (by omega)
        (.inr (.inl ⟨by omega, by omega⟩)) b (by omega) (by omega)) fun b hb => K b (.inl hb),
      _, hv.mono (by simp (disch := decide) only [next_slot hlim]; exact le_rfl)⟩,
      v, share, pt, c, t2, hG.trans (after_run h1 h2),
      ⟨tr_set hA hx2 hCX.down hlim hB2' (tr_set hA hx2 hCX.down hlim hB2 hT2 (by decide)) (by decide),
        (sumcheck_proof h2).trans ((GkrW.nextScalar_proof h1).trans hpf)⟩,
      midV_keep hMV hkM ht, ?_, ?_, ?_, ?_, hpl, elist_keep hpE hpL hk2, liveE_mono hpL hk2⟩
    · rw [K2 _ (by rw [e1]; omega) (by rw [e1]; omega) (by rw [e1]; omega) (by rw [e1]; omega)]; rdf; exact ee1
    · rw [K2 _ (by rw [e2]; omega) (by rw [e2]; omega) (by rw [e2]; omega) (by rw [e2]; omega)]; rdf; exact ee2
    · rdf; exact ec1
    · rdf; exact ec2
  · have hQ1 := hret1_16
    unfold NsPostF SlPost at hret1_16
    have h1 := nsQ_err (S := top + 18446744073709551176#64) hQ1 rfl rfl hc
    refine herr 548 (by unfold ErrPc; omega) _ _ ⟨⟨rfl, rfl, hret1_16.1.1, fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, ?_⟩
    rw [hVX.down.1, fromShare_run, h1]
    rfl

end Rv64mc.Proof.Bus.BusBalW.Mid

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Mid.bs1_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Mid.bs1_okF
