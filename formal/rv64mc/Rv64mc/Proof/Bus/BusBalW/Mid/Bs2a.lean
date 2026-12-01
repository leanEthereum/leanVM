/-
  Rv64mc.Proof.Bus.BusBalW.Mid.Bs2a

  The bytecode's share's second part's first half (instructions 298 to 318) of `verify_bus_balance` with values:
  `BusBalT.bs2a_ok`'s steps over `next_scalar`'s and `concat`'s functional contracts (`ns_sealedF`, `cat_sealedF` at
  the slices `(point[..log_bytecode], slot_point)`), from `S1F` to `S2F`, or to `next_scalar`'s error (298) with the
  mirror failing.

  ## Main results

  * `bs2a_okF`
-/

import Rv64mc.Proof.Bus.BusBalW.Mid.S2
import Rv64mc.Proof.Bus.BusBalW.Mid.Keep

namespace Rv64mc.Proof.Bus.BusBalW.Mid

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier Rv64mc.Spec.Transcript
  Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (Ctx BaseM BS1Inv BS2Inv CMem SlPre SlPost CatPre CatPost FSlot FR slot_al bs_slot
  next_slot ns_not_out cmem_keep claimsC_keep fr_ar heap_keep SlOk)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

set_option rv_sym.heap true in
/-- **The bytecode's value and the bytecode point, with values**: `S2F`, or `next_scalar`'s error (298) with the
    mirror failing. -/
theorem bs2a_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN needC : Nat} (hnN : 1152 + needN ≤ need) (hnC : 1152 + needC ≤ need)
    (hns : Transcript.NextScalarT.specT env p L.nextScalar.idx needN)
    (hnsP : NextScalar.spec env p L.nextScalar.idx needN)
    (hcat : Runtime.ConcatSliceEW.FnT env p L.concat.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hcm : Common env a p i need Q ret top rest regs m)
    (hnext : ∀ R M, S2F env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 636, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, S1F env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 596, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hstop, hstk, h16, hW, hC, hA, hx2, -, herr⟩ := hcm
  intro R M ⟨⟨h2, h8, h22, h23, h18, h24, h26, h27, h20, h21, h25, h9, hB, hCm, hCl, hSl⟩,
    v, share, pt, c, tc, hG, ⟨hT, hpf⟩, hMV, s1, s2, c1, c2, hpl, hpE, hpL⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have ht : 1152 ≤ top.toNat := by omega
  obtain ⟨bv, t3, hs3⟩ : ∃ bv t3, ∀ x t', Model.TM.nextScalar.run tc = some (x, t') → x = bv ∧ t' = t3 := by
    cases h : Model.TM.nextScalar.run tc with
    | none => exact ⟨0, tc, fun _ _ h' => by cases h'⟩
    | some q => exact ⟨q.1, q.2, fun x t' h' => by cases h'; exact ⟨rfl, rfl⟩⟩
  -- the point's prefix and its length
  have hPt := hCm.2.2.2.1
  have hV1 := hMV.1
  have hPV := hV1.2.2.2.1.1
  have hLB : m.getMem (regs .x11 + 160#64) = BitVec.ofNat 64 a.l.logBytecode := hA.1.1.2.1.logBytecode
  have hlb : a.l.logBytecode ≤ v.point.length :=
    lb_le hPt.2.2 hLB (by rw [hPV.1, List.length_map]) hA.1.1.2.1.logBytecode_lt (len_lt hPV.2)
  have hl0 : m.getMem (regs .x11 + 160#64) = BitVec.ofNat 64 (v.point.take a.l.logBytecode).length := by
    rw [List.length_take, Nat.min_eq_left hlb]; exact hLB
  have hle0 : (v.point.take a.l.logBytecode).length ≤
      (M.getMem (top + 18446744073709550696#64)).toNat := by
    have h := hPt.2.2
    rw [hLB, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hA.1.1.2.1.logBytecode_lt] at h
    rw [List.length_take, Nat.min_eq_left hlb]; exact h
  have hE0 := elist_take hPV.2 a.l.logBytecode
  obtain ⟨cq, hvq⟩ := hSl
  have hns' := ns_sealedF (ret := ret) hns hnsP hA hC hx2 hlim hW.top_le tc
  have hcat' := cat_sealedF (ret := ret) hcat hC.tO hlim hW.top_le [v.point.take a.l.logBytecode, pt]
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = regs .x11 ∧ R .x9 = 4#64 := ⟨h2, h8, h22, h23, h9⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hCm (And.intro hCl (show SlOk env M (R .x19) 4#64 from ⟨cq, hvq⟩))))
  have hCX := PLift.up hC
  have hY := PLift.up (And.intro h18 (And.intro h24 (And.intro h26 (And.intro h27 (And.intro h20
    (And.intro h21 h25))))))
  have hVX := PLift.up (And.intro hG (And.intro hT (And.intro hpf (And.intro hMV (And.intro hs3 (And.intro hA
    (And.intro s1 (And.intro s2 (And.intro c1 (And.intro c2 (And.intro hpl (And.intro hpE (And.intro hpL
    (And.intro hlb (And.intro hl0 (And.intro hle0 (And.intro hE0 (And.intro hvq hPt))))))))))))))))))
  clear hB h2 h8 h22 h23 hC h18 h24 h26 h27 h20 h21 h25 h9 hCm hCl hG hT hpf hMV hs3 hA s1 s2 c1 c2 hpl hpE hpL
    hlb hl0 hle0 hE0 hvq hPt hV1 hPV hLB
  rv_introT hR
  rv_symT hp stop [636, 298] with [hL, hlim] using [hns', hcat']
  · unfold NsPreF SlPre FSlot
    simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false]
    exact ⟨⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, trivial, hX.down.1⟩, hVX.down.2.1⟩
  · have hQ1 := hret1_16
    unfold NsPostF SlPost at hret1_16
    have h1 := nsQ_err (S := top + 18446744073709551176#64) hQ1 rfl rfl hc
    refine herr 298 (by unfold ErrPc; omega) _ _ ⟨⟨rfl, rfl, hret1_16.1.1, fun h => absurd h (by decide),
      fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide)⟩, ?_⟩
    rw [hVX.down.1, afterSc_run, h1]
    rfl
  · unfold NsPostF SlPost at hret1_16
    simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hret1_16
    obtain ⟨⟨hB1, hK1, -⟩, -⟩ := hret1_16
    have hO := hCX.down.tO
    have eS : (top + 18446744073709551176#64).toNat = top.toNat - 440 := by tn
    rw [eS] at hK1
    obtain ⟨hB, ⟨-, -, -, ⟨hv, -, hb⟩, -, -⟩, -, hSl⟩ := hX.down
    have e1 : m1.getMem (top + 18446744073709550704#64) = M.getMem (top + 18446744073709550704#64) :=
      hK1 _ (by tn) (by tn) (.inl (by tn))
    have n1 := hret1_14.1
    have hlay := env.layout
    have hlo1 : ∀ b : Word, b.toNat < (env.next M).toNat → m1.getMem b = M.getMem b := fun b hb =>
      keep1_2 b (.inl hb) (ns_not_out hCX.down (S := top + 18446744073709551176#64) rfl rfl (by omega)
        (by rw [eS]; omega))
    have hlo : ∀ b : Word, b.toNat < (env.next M).toNat →
        ((((((m1.setMem (top + 18446744073709550608#64) (m1.getMem (top + 18446744073709551184#64))).setMem
          (top + 18446744073709550616#64) (m1.getMem (top + 18446744073709551192#64))).setMem
          (top + 18446744073709551176#64) (m1.getMem (top + 18446744073709550704#64))).setMem
          (top + 18446744073709551184#64) (R Reg.x18)).setMem
          (top + 18446744073709551192#64) (R Reg.x19)).setMem (top + 18446744073709551200#64) 4#64).getMem b =
          M.getMem b := fun b hb => by
      have hb' : b.toNat < env.stackLimit.toNat ∨ top.toNat ≤ b.toNat := .inl (by omega)
      simp (disch := decide) only [fr_set_ne hlim hb']
      exact hlo1 b hb
    have hnn : (env.next M).toNat ≤ (env.next
        ((((((m1.setMem (top + 18446744073709550608#64) (m1.getMem (top + 18446744073709551184#64))).setMem
          (top + 18446744073709550616#64) (m1.getMem (top + 18446744073709551192#64))).setMem
          (top + 18446744073709551176#64) (m1.getMem (top + 18446744073709550704#64))).setMem
          (top + 18446744073709551184#64) (R Reg.x18)).setMem
          (top + 18446744073709551192#64) (R Reg.x19)).setMem (top + 18446744073709551200#64) 4#64)).toNat := by
      nxf; exact n1
    unfold CatPreF
    refine ⟨?_, rfl, fun k hk => ?_⟩
    · unfold CatPre FSlot
      simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, Tactic.rf_get_x12, reduceCtorEq,
        ite_false]
      refine ⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, ⟨by tn, by tn, slot_al h16 (by decide)⟩, trivial,
        ?_, ?_, ?_⟩
      · rdf
        rw [e1, hY.down.1]
        exact (BusBalT.SlOk.le ⟨_, hv⟩ hb).mono (by nxf; exact n1)
      · rdf
        exact hSl.mono (by nxf; exact n1)
      · exact bs_slot hO hlim (c := 18446744073709551200#64) (by decide) (by decide)
          (bs_slot hO hlim (c := 18446744073709551192#64) (by decide) (by decide)
          (bs_slot hO hlim (c := 18446744073709551184#64) (by decide) (by decide)
          (bs_slot hO hlim (c := 18446744073709551176#64) (by decide) (by decide)
          (bs_slot hO hlim (c := 18446744073709550616#64) (by decide) (by decide)
          (bs_slot hO hlim (c := 18446744073709550608#64) (by decide) (by decide) hB1)))))
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, hpl, hpE, -, -, hl0, hle0, hE0, hvq, -⟩ := hVX.down
      match k, hk with
      | 0, _ =>
        refine slice_mk (X := M) ?_ ?_ hE0 hv hle0 hlo hnn
        · simp only [updReg, Tactic.rf_get_x11, reduceCtorEq, ite_false, Nat.reduceMul, BitVec.add_zero]
          rdf
          exact e1
        · simp only [updReg, Tactic.rf_get_x11, reduceCtorEq, ite_false, Nat.reduceMul, Nat.reduceAdd]
          rdf
          rw [hY.down.1]
          exact hl0
      | 1, _ =>
        refine slice_mk (X := M) ?_ ?_ hpE hvq (by show pt.length ≤ _; rw [hpl]; decide) hlo hnn
        · simp only [updReg, Tactic.rf_get_x11, reduceCtorEq, ite_false, Nat.reduceMul]
          rdf
        · simp only [updReg, Tactic.rf_get_x11, reduceCtorEq, ite_false, Nat.reduceMul, Nat.reduceAdd]
          rdf
          show 4#64 = BitVec.ofNat 64 pt.length
          rw [hpl]
  · have hQ1 := hret1_16
    obtain ⟨-, -, -, -, -, hA, s1, s2, c1, c2, hpl, hpE, hpL, hlb, -, -, -, -, -⟩ := hVX.down
    obtain ⟨hG, hT, hpf, hMV, hs3, -⟩ := hVX.down
    obtain ⟨h1, ee1, ee2, hT1⟩ := nsQ_ok (S := top + 18446744073709551176#64) hQ1 rfl rfl hs3 hc
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at ee1 ee2
    unfold NsPostF SlPost at hret1_16
    unfold CatPostF at hret2_16
    obtain ⟨hret2_16, hFr⟩ := hret2_16
    unfold ConcatSlice.Post at hFr
    unfold CatPost at hret2_16
    simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at hret1_16 hret2_16 hFr
    obtain ⟨⟨hB1, hK1, hH1⟩, -⟩ := hret1_16
    obtain ⟨hB2, hK2, hH2, hV2⟩ := hret2_16
    obtain ⟨hB, hCm, hCl, hSl⟩ := hX.down
    obtain ⟨y18, y24, y26, y27, y20, y21, y25⟩ := hY.down
    have hO := hCX.down.tO
    have hlay := env.layout
    have eS : (top + 18446744073709551176#64).toNat = top.toNat - 440 := by tn
    have eT : (top + 18446744073709551040#64).toNat = top.toNat - 576 := by tn
    have f0 : (top + 18446744073709550608#64).toNat = top.toNat - 1008 := by tn
    have f1 : (top + 18446744073709550616#64).toNat = top.toNat - 1000 := by tn
    have f3 : (top + 18446744073709551184#64).toNat = top.toNat - 432 := by tn
    have f4 : (top + 18446744073709551192#64).toNat = top.toNat - 424 := by tn
    have f5 : (top + 18446744073709551200#64).toNat = top.toNat - 416 := by tn
    rw [eS] at hK1
    rw [eT] at hK2
    have hB1' : BaseM env ret top regs m ((((((m1.setMem (top + 18446744073709550608#64)
        (m1.getMem (top + 18446744073709551184#64))).setMem (top + 18446744073709550616#64)
        (m1.getMem (top + 18446744073709551192#64))).setMem (top + 18446744073709551176#64)
        (m1.getMem (top + 18446744073709550704#64))).setMem (top + 18446744073709551184#64) (R Reg.x18)).setMem
        (top + 18446744073709551192#64) (R Reg.x19)).setMem (top + 18446744073709551200#64) 4#64) :=
      bs_slot hO hlim (c := 18446744073709551200#64) (by decide) (by decide)
        (bs_slot hO hlim (c := 18446744073709551192#64) (by decide) (by decide)
        (bs_slot hO hlim (c := 18446744073709551184#64) (by decide) (by decide)
        (bs_slot hO hlim (c := 18446744073709551176#64) (by decide) (by decide)
        (bs_slot hO hlim (c := 18446744073709550616#64) (by decide) (by decide)
        (bs_slot hO hlim (c := 18446744073709550608#64) (by decide) (by decide) hB1)))))
    have n1 := hret1_14.1
    have n2 := hret2_14.1
    simp (disch := decide) only [next_slot hlim] at n2
    have nF : (env.next M).toNat ≤ (env.next m2).toNat := by omega
    have kF : ∀ a b, top.toNat - 992 ≤ a → b ≤ top.toNat - 576 → FR a b M m2 := by
      intro a b ha hb x h1 h2
      obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := fr_ar (by omega) (Nat.le_trans ha h1) (Nat.lt_of_lt_of_le h2 hb)
      rw [hK2 x c1 c2 (.inl (Nat.lt_of_lt_of_le h2 hb)), GkrT.rd_set (by rw [f5]; exact c8),
        GkrT.rd_set (by rw [f4]; exact c7), GkrT.rd_set (by rw [f3]; exact c6), GkrT.rd_set (by rw [eS]; exact c3.ne),
        GkrT.rd_set (by rw [f1]; exact c5), GkrT.rd_set (by rw [f0]; exact c4), hK1 x c1 c2 (.inl c3)]
    have hlo : ∀ b : Word, b.toNat < (env.next M).toNat → m2.getMem b = M.getMem b := fun b hb => by
      have := hB.1.1.2.1
      rw [heap_keep hCX.down (by omega) hB1' hB2 hH2 b (by nxf; omega), GkrT.rd_set (by rw [f5]; omega),
        GkrT.rd_set (by rw [f4]; omega), GkrT.rd_set (by rw [f3]; omega), GkrT.rd_set (by rw [eS]; omega),
        GkrT.rd_set (by rw [f1]; omega), GkrT.rd_set (by rw [f0]; omega), heap_keep hCX.down (by omega) hB hB1 hH1 b hb]
    have hkv : Kv env top M m2 := ⟨nF, fun x hx => by
      rcases hx with hx | hx
      · exact hlo x hx
      · have h := vw_rng2 hx
        exact kF _ _ le_rfl le_rfl x h.1 (Nat.lt_of_lt_of_le h.2 (Nat.sub_le_sub_left (by decide) _))⟩
    have hTr : TranscriptAt env ((((((m1.setMem (top + 18446744073709550608#64)
        (m1.getMem (top + 18446744073709551184#64))).setMem (top + 18446744073709550616#64)
        (m1.getMem (top + 18446744073709551192#64))).setMem (top + 18446744073709551176#64)
        (m1.getMem (top + 18446744073709550704#64))).setMem (top + 18446744073709551184#64) (R Reg.x18)).setMem
        (top + 18446744073709551192#64) (R Reg.x19)).setMem (top + 18446744073709551200#64) 4#64)
        (regs .x12) t3 := by
      have hn1 := hB1.1.1.2.1
      refine tr_kv hA hx2 hCX.down (by omega) hB1 hT1 (by nxf; exact le_rfl) fun b hb => ?_
      have hb' : b.toNat < env.stackLimit.toNat ∨ top.toNat ≤ b.toNat := by
        rcases hb with hb | hb
        · exact .inl (by omega)
        · exact .inr hb
      simp (disch := decide) only [fr_set_ne hlim hb']
    have hfr : ∀ x : Word, (x = top + 18446744073709551024#64 ∨ x = top + 18446744073709551032#64 ∨
        x = top + 18446744073709550640#64 ∨ x = top + 18446744073709550632#64) → m2.getMem x = M.getMem x := by
      intro x hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact kF _ _ le_rfl le_rfl _ (by tn) (by tn)
      · exact kF _ _ le_rfl le_rfl _ (by tn) (by tn)
      · exact kF _ _ le_rfl le_rfl _ (by tn) (by tn)
      · exact kF _ _ le_rfl le_rfl _ (by tn) (by tn)
    refine hnext _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, y18, y24, y26, y27, y20, y21, y25, rfl, hB2,
      cmem_keep hCm hlim (kF _ _ (by omega) (by omega)) (kF _ _ (by omega) (by omega))
        (kF _ _ (by omega) (by omega)) nF,
      claimsC_keep hCl nF (fun b h3 h4 => kF (top.toNat - 648) (top.toNat - 624) (by omega) (by omega) b
        (by revert h3; tn) (by revert h4; tn)) hlo, hSl.mono nF⟩, hV2⟩,
      v, share, pt, c, bv, t3, hG.trans ((afterSc_run _ _ _ _ _ _ _).trans (by rw [h1]; rfl)),
      ⟨tr_call hA hx2 hCX.down (sp := top + 18446744073709550464#64) (by tn) (by tn) hB1' hTr hret2_14
        fun b hb => by unfold SretVecOut at hb; unfold InRange at hb; simp only [updReg, Tactic.rf_get_x10,
          reduceCtorEq, ite_false, Layouts.Vec.byteSize] at hb; rw [eT] at hb; constructor <;> tn,
        (GkrW.nextScalar_proof h1).trans hpf⟩,
      midV_keep hMV hkv ht, by rw [hfr _ (.inl rfl)]; exact s1, by rw [hfr _ (.inr (.inl rfl))]; exact s2,
      by rw [hfr _ (.inr (.inr (.inl rfl)))]; exact c1, by rw [hfr _ (.inr (.inr (.inr rfl)))]; exact c2, ?_, ?_,
      hpl, elist_keep hpE hpL hkv, liveE_mono hpL hkv,
      evec_of_fresh (by simpa only [List.flatten_cons, List.flatten_nil, List.append_nil] using hFr)
        (by intro h; have := congrArg List.length h; simp [hpl] at this), hlb⟩
    · rw [hK2 _ (by tn) (by tn) (.inl (by tn))]; rdf; exact ee1
    · rw [hK2 _ (by tn) (by tn) (.inl (by tn))]; rdf; exact ee2

end Rv64mc.Proof.Bus.BusBalW.Mid

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Mid.bs2a_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Mid.bs2a_okF
