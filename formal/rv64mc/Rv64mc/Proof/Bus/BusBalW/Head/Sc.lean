/-
  Rv64mc.Proof.Bus.BusBalW.Head.Sc

  From the batched GKR's return (instruction 100) of `verify_bus_balance` to the claims' closure (instruction 164),
  with values: `BusBalT.sc_ok`'s steps over the callees' functional contracts, from `GF` to `SF` (`SInv`, `B3`, the
  head's values `V1` with the run from there `fromShare`), or to an error with the mirror failing (the GKR's, the
  count root's checked test, `next_scalars`', `next_scalar`'s).

  ## Main definitions

  * `SF`

  ## Main results

  * `sc_okF`
-/

import Rv64mc.Proof.Bus.BusBalW.Head.ScLem

namespace Rv64mc.Proof.Bus.BusBalW.Head

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Bus.BusBalT (BaseM Ctx GInv SInv FSlot SlPre SlPost NssPost FR slot_al bs_slot next_slot sc_mem)
open Rv64mc.Proof.Bus.BusBalW.Mid (LiveE NsPreF NsPostF ns_someF ns_noneF)
open Rv64mc.Gen.Verifier.Bus.VerifyBusBalance (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| ((repeat rw [BitVec.toNat_add, BitVec.toNat_ofNat]); omega))

/-- **At the claims' closure with values** (instruction 164): `SInv`, `B3`; the head's values `v` and the run from
    the transcript's state `tc` (`fromShare`): the weights at `sp + 0x1c8`, `beta`'s limbs at `sp + 0x100`,
    `sp + 0xf8`, the point by its words `sp + 0xf0`, `sp + 0xe8`, the tree values by `sp + 0xe0` and `x9`, `memory` at
    `sp + 0x1e0`, `memory_final`'s limbs at `sp + 0xc8`, `sp + 0xd0`, `bytecode_final`'s in `x12`, `x11`; the
    point's buffer allocated. -/
def SF (env : Env) (a : Arg) (ret top : Word) (regs : Reg → Word) (m : MachineState) (R : Reg → Word)
    (M : MachineState) : Prop :=
  SInv env ret top regs m R M ∧ B3 env a top M ∧ ∃ (v : V1) (tc : Model.TState),
    a.G = (fromShare a.l a.bc v).run tc ∧ TrF env a regs M tc ∧ VE env M (top + 18446744073709550920#64) v.weights ∧
    M.getMem (top + 18446744073709550720#64) = (Model.limbs v.beta).1 ∧
    M.getMem (top + 18446744073709550712#64) = (Model.limbs v.beta).2 ∧
    SE env M (M.getMem (top + 18446744073709550704#64)) (M.getMem (top + 18446744073709550696#64)) v.point ∧
    SE env M (M.getMem (top + 18446744073709550688#64)) (R .x9) v.treeValues ∧
    VE env M (top + 18446744073709550944#64) v.memory ∧
    M.getMem (top + 18446744073709550664#64) = (Model.limbs v.memoryFinal).1 ∧
    M.getMem (top + 18446744073709550672#64) = (Model.limbs v.memoryFinal).2 ∧
    R .x12 = (Model.limbs v.bytecodeFinal).1 ∧ R .x11 = (Model.limbs v.bytecodeFinal).2 ∧
    env.Live M (M.getMem (top + 18446744073709550704#64)) (16 * v.point.length)


set_option hygiene false in
/-- A transcript call's `SlPre`, `BaseM` through the frame stores after `b`. -/
local macro "slpre" b:term : tactic => `(tactic| (
  unfold SlPre FSlot
  simp only [updReg, Tactic.rf_get_x2, Tactic.rf_get_x10, Tactic.rf_get_x11, reduceCtorEq, ite_false]
  refine ⟨trivial, ⟨by tn, by tn, slot_al h16 (by decide)⟩, trivial, ?_⟩
  repeat (apply bs_slot hCX.down.tO hlim (by decide) (by decide))
  exact $b))

set_option hygiene false in
/-- `BaseM` through the frame stores after `B`. -/
local macro "bss" b:term : tactic => `(tactic| (
  repeat (apply bs_slot hCX.down.tO hlim (by decide) (by decide))
  exact $b))

set_option hygiene false in
/-- `TrK` across the frame stores, `NEXT` of their base at most the heap's end (`hn`). -/
local macro "trks" hn:term : tactic => `(tactic| (
  repeat (first | exact TrK.refl | refine trK_slot ?_ hlim (by decide) (by first | exact $hn | (nxf; exact $hn)))))

set_option hygiene false in
/-- `HB` across the frame stores, `NEXT` of their base at most the heap's end (`hn`). -/
local macro "hbs" hn:term : tactic => `(tactic| (
  repeat (first | refine HB.slot ?_ hlim (by decide) (by first | exact $hn | (nxf; exact $hn)) | exact HB.refl)))

set_option hygiene false in
/-- An error path's `XInvF`, `BaseM` from `b`; the mirror's failure left. -/
local macro "xe" pc:num b:term : tactic => `(tactic| (
  refine herr $pc (by unfold ErrPc; decide) _ _ ⟨⟨rfl, rfl, $b, ?_, ?_, ?_, ?_⟩, ?_⟩
  iterate 4 (first | (intro h; exact absurd h (by decide)) | (intro _; rfl))))

set_option hygiene false in
/-- The GKR's `some`: its values, `gS`, the run from its state. -/
local macro "gks" : tactic => `(tactic| (
  obtain ⟨hB3, hG, hWV, hb1, hb2, hM⟩ := hV.down
  rcases hg : (Model.verifyGkrRust (pl a.l).depth).run tg with _ | ⟨⟨cr, pt, tv⟩, t'⟩ <;> rw [hg] at hM
  · exact absurd hM ‹_›
  obtain ⟨hPt, hE, hTv, -, hTr, hPL⟩ := hM
  have eg := gS_some hg
  rw [r3_some hg] at hG))

set_option hygiene false in
/-- `next_scalars`' arguments. -/
local macro "nssp" : tactic => `(tactic| (
  gks
  rw [eg]
  unfold NssPreF
  exact ⟨by slpre hX.down.1, tr_step hAX.down hx2 hCX.down (by omega) hX.down.1 hTr.1 (by trks hnM)⟩))

set_option hygiene false in
/-- `next_scalars`' error. -/
local macro "e0" h3:ident c3:ident ck:term : tactic => `(tactic| (
  xe 316 (BusBalT.NssPost.base (NssPostF.t $h3:ident))
  gks
  rw [r4_ok $ck] at hG
  rw [eg] at $h3:ident
  rcases hn : (Model.TM.nextScalars 2).run t' with _ | ⟨mem, t2⟩
  · rw [hG, r5_none hn]
  · exact absurd $c3:ident (fresh_ne (nss_someF $h3:ident rfl rfl rfl hn).1)))

set_option hygiene false in
/-- `memory_final`'s arguments. -/
local macro "nsp1" h3:ident c3:ident : tactic => `(tactic| (
  gks
  rw [eg] at $h3:ident
  rcases hn : (Model.TM.nextScalars 2).run t' with _ | ⟨mem, t2⟩
  · exact absurd (nss_noneF $h3:ident rfl rfl hn) $c3:ident
  rw [selN_1, eg, nS2_some hn]
  have s3 := nss_someF $h3:ident rfl rfl rfl hn
  have b3 := BusBalT.NssPost.base (NssPostF.t $h3:ident)
  unfold NsPreF
  exact ⟨by slpre b3, tr_step hAX.down hx2 hCX.down (by omega) b3 s3.2 (by trks b3.1.1.2.1)⟩))

set_option hygiene false in
/-- `memory_final`'s error. -/
local macro "e1" h3:ident h4:ident c3:ident c4:ident ck:term : tactic => `(tactic| (
  xe 298 (BusBalT.SlPost.base (NsPostF.t $h4:ident))
  gks
  rw [r4_ok $ck] at hG
  rw [eg] at $h3:ident
  rw [selN_1, eg] at $h4:ident
  rcases hn : (Model.TM.nextScalars 2).run t' with _ | ⟨mem, t2⟩
  · exact absurd (nss_noneF $h3:ident rfl rfl hn) $c3:ident
  rw [nS2_some hn] at $h4:ident
  rcases h1 : Model.TM.nextScalar.run t2 with _ | ⟨mf, t3⟩
  · rw [hG, r5_some hn, r6_none h1]
  · exact absurd (ns_someF $h4:ident rfl rfl h1).1 $c4:ident))

set_option hygiene false in
/-- `bytecode_final`'s arguments. -/
local macro "nsp2" h3:ident h4:ident c3:ident c4:ident : tactic => `(tactic| (
  gks
  rw [eg] at $h3:ident
  rw [selN_1, eg] at $h4:ident
  rcases hn : (Model.TM.nextScalars 2).run t' with _ | ⟨mem, t2⟩
  · exact absurd (nss_noneF $h3:ident rfl rfl hn) $c3:ident
  rw [nS2_some hn] at $h4:ident
  rcases h1 : Model.TM.nextScalar.run t2 with _ | ⟨mf, t3⟩
  · exact absurd ((ns_noneF $h4:ident rfl h1).symm.trans $c4:ident) (by decide)
  rw [selN_2, eg, nS2_some hn, nS1_some h1]
  have s4 := ns_someF $h4:ident rfl rfl h1
  have b4 := BusBalT.SlPost.base (NsPostF.t $h4:ident)
  unfold NsPreF
  exact ⟨by slpre b4, tr_step hAX.down hx2 hCX.down (by omega) b4 s4.2.2.2 (by trks b4.1.1.2.1)⟩))

set_option hygiene false in
/-- `bytecode_final`'s error. -/
local macro "e2" h3:ident h4:ident h5:ident c3:ident c4:ident c5:ident ck:term : tactic => `(tactic| (
  xe 298 (BusBalT.SlPost.base (NsPostF.t $h5:ident))
  gks
  rw [r4_ok $ck] at hG
  rw [eg] at $h3:ident
  rw [selN_1, eg] at $h4:ident
  rw [selN_2, eg] at $h5:ident
  rcases hn : (Model.TM.nextScalars 2).run t' with _ | ⟨mem, t2⟩
  · exact absurd (nss_noneF $h3:ident rfl rfl hn) $c3:ident
  rw [nS2_some hn] at $h4:ident $h5:ident
  rcases h1 : Model.TM.nextScalar.run t2 with _ | ⟨mf, t3⟩
  · exact absurd ((ns_noneF $h4:ident rfl h1).symm.trans $c4:ident) (by decide)
  rw [nS1_some h1] at $h5:ident
  rcases h2 : Model.TM.nextScalar.run t3 with _ | ⟨bf, t4⟩
  · rw [hG, r5_some hn, r6_some h1, r7_none h2]
  · exact absurd (ns_someF $h5:ident rfl rfl h2).1 $c5:ident))

set_option hygiene false in
/-- The claims' closure: `SF` from the three scalar calls' posts `h3`, `h4`, `h5` (frames `f3`, `f4`, `f5`), the code's
    tests on their tags `c3`, `c4`, `c5` and the checked test `ck`. -/
local macro "sff" h3:ident h4:ident h5:ident f3:ident f4:ident f5:ident c3:ident c4:ident c5:ident ck:term :
    tactic => `(tactic| (
  gks
  rw [r4_ok $ck] at hG
  rw [eg] at $h3:ident
  rw [selN_1, eg] at $h4:ident
  rw [selN_2, eg] at $h5:ident
  rcases hn : (Model.TM.nextScalars 2).run t' with _ | ⟨mem, t2⟩
  · exact absurd (nss_noneF $h3:ident rfl rfl hn) $c3:ident
  rw [nS2_some hn] at $h4:ident $h5:ident
  rcases h1 : Model.TM.nextScalar.run t2 with _ | ⟨mf, t3⟩
  · exact absurd ((ns_noneF $h4:ident rfl h1).symm.trans $c4:ident) (by decide)
  rw [nS1_some h1] at $h5:ident
  rcases h2 : Model.TM.nextScalar.run t3 with _ | ⟨bf, t4⟩
  · exact absurd ((ns_noneF $h5:ident rfl h2).symm.trans $c5:ident) (by decide)
  rw [r5_some hn, r6_some h1, r7_some h2] at hG
  have s3 := nss_someF (S := top + 18446744073709551176#64) $h3:ident rfl rfl rfl hn
  have s4 := ns_someF (S := top + 18446744073709551176#64) $h4:ident rfl rfl h1
  have s5 := ns_someF (S := top + 18446744073709551176#64) $h5:ident rfl rfl h2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at s4 s5
  have q3 := NssPostF.t $h3:ident
  have q4 := NsPostF.t $h4:ident
  have q5 := NsPostF.t $h5:ident
  unfold NssPost at q3
  unfold SlPost at q4 q5
  simp only [updReg, Tactic.rf_get_x10, reduceCtorEq, ite_false] at q3 q4 q5
  obtain ⟨hB3m, hF3, hK3, hO3⟩ := q3
  obtain ⟨hB4m, hF4, hK4⟩ := q4
  obtain ⟨hB5, hF5, hK5⟩ := q5
  obtain ⟨y1, y2, y3, y4, y5, y6, y7, y8⟩ := hY.down
  obtain ⟨hB0, hL3, hWv, hWl, hRes⟩ := hX.down
  have hC := hCX.down
  have hSI := sc_mem hlim hW.top_le h16 hL3 hWv hWl hRes (by assumption) (by rw [← y1]; assumption)
    (by rw [← y2]; assumption) hF3 hO3 (by assumption) hF4 hF5 $f3:ident.1 $f4:ident.1 $f5:ident.1
  have e176 : (top + 18446744073709551176#64).toNat = top.toNat - 1152 + 712 := by tn
  rw [e176] at hF3 hF4 hF5
  have n3 := $f3:ident.1
  have n4 := $f4:ident.1
  have n5 := $f5:ident.1
  have g1 := hb_call hC (by omega) (by bss hB0) hB3m hK3 n3
  have g2 := hb_call hC (by omega) (by bss hB3m) hB4m hK4 n4
  have g3 := hb_call hC (by omega) (by bss hB4m) hB5 hK5 n5
  have hb35 := (HB.trans (hb_st3 hlim hB3m.1.1.2.1 (by decide) (by decide) (by decide)) g2).trans
    (HB.trans (hb_st2 hlim hB4m.1.1.2.1 (by decide) (by decide)) g3)
  have hbM5 := (HB.trans (hb_st4 hlim hnM (by decide) (by decide) (by decide) (by decide)) g1).trans hb35
  have fr := (FR.refl (M := M) (a := top.toNat - 1152 + 248) (b := top.toNat - 1152 + 480)).set (by tn)
    |>.set (by tn) |>.set (by tn) |>.set (by tn) |>.fk hF3 (by omega) (by omega) (.inl (by omega)) |>.set (by tn)
    |>.set (by tn) |>.set (by tn) |>.fk hF4 (by omega) (by omega) (.inl (by omega)) |>.set (by tn) |>.set (by tn)
    |>.fk hF5 (by omega) (by omega) (.inl (by omega))
  have eW : (top + 18446744073709550920#64).toNat = top.toNat - 1152 + 456 := by tn
  refine hnext _ _ ⟨?_, ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl, rfl, y1, y2, y3, y4, y5, y6, y7, y8, hB5, hSI⟩
  · exact b3_keep hB3 (by omega) (fun x h1 h2 => fr x (by omega) (by omega)) hbM5.1 hbM5.2
  refine ⟨⟨w, beta, pt, tv, mem, mf, bf⟩, t4, hG, ?_⟩
  refine ⟨⟨s5.2.2.2, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [kp_nextScalar _ _ _ h2, kp_nextScalar _ _ _ h1, kp_nextScalars 2 _ _ _ hn]; exact hTr.2
  · exact hWV.keep (by tn) (fun x h1 h2 => fr x (by rw [eW] at h1; omega) (by rw [eW] at h2; omega)) hbM5
  · rw [fr _ (by tn) (by tn)]; exact hb1
  · rw [fr _ (by tn) (by tn)]; exact hb2
  · have := (VE.toSE hPt).keep hbM5
    simp only [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc, BitVec.reduceAdd] at this
    rw [hF5 _ (by tn) (by tn) (.inl (by tn)), hF5 (top + 18446744073709550696#64) (by tn) (by tn) (.inl (by tn))]
    rdf
    rw [hF4 _ (by tn) (by tn) (.inl (by tn)), hF4 (top + 18446744073709550696#64) (by tn) (by tn) (.inl (by tn))]
    rdf
    rw [hF3 _ (by tn) (by tn) (.inl (by tn)), hF3 (top + 18446744073709550696#64) (by tn) (by tn) (.inl (by tn))]
    rdf
    exact this
  · have := (VE.toSE hTv).keep hbM5
    simp only [Runtime.VecHdrT.vecLen_eq, Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc, BitVec.reduceAdd] at this
    rw [hF5 _ (by tn) (by tn) (.inl (by tn))]
    rdf
    rw [hF4 _ (by tn) (by tn) (.inl (by tn))]
    rdf
    rw [hF3 _ (by tn) (by tn) (.inl (by tn))]
    rdf
    exact this
  · refine VE.move (ve_of_fresh s3.1) ?_ ?_ hb35 <;> simp only [BitVec.add_assoc, BitVec.reduceAdd] <;>
      rw [hF5 _ (by tn) (by tn) (.inl (by tn))] <;> rdf <;> rw [hF4 _ (by tn) (by tn) (.inl (by tn))] <;> rdf
  · rw [hF5 _ (by tn) (by tn) (.inl (by tn))]; rdf; exact s4.2.1
  · rw [hF5 _ (by tn) (by tn) (.inl (by tn))]; rdf; exact s4.2.2.1
  · refine ⟨s5.2.1, s5.2.2.1, ?_⟩
    have hl := hPL
    simp only [Runtime.VecHdrT.vecPtr_eq, BitVec.add_assoc, BitVec.reduceAdd] at hl
    unfold Env.Live at hl ⊢
    rw [hF5 _ (by tn) (by tn) (.inl (by tn))]
    rdf
    rw [hF4 _ (by tn) (by tn) (.inl (by tn))]
    rdf
    rw [hF3 _ (by tn) (by tn) (.inl (by tn))]
    rdf
    have := hbM5.1
    omega))

theorem NssPostF.t {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState} {t : Model.TState}
    {r r' : Reg → Word} {M' m' : MachineState} (h : NssPostF env ret top regs m t r M' r' m') :
    NssPost env ret top regs m r M' r' m' := by unfold NssPostF at h; exact h.1

theorem NsPostF.t {env : Env} {ret top : Word} {regs : Reg → Word} {m : MachineState} {t : Model.TState}
    {r r' : Reg → Word} {M' m' : MachineState} (h : NsPostF env ret top regs m t r M' r' m') :
    SlPost env ret top regs m r M' r' m' := by unfold NsPostF at h; exact h.1

set_option linter.constructorNameAsVariable false in
set_option rv_sym.heap true in
/-- **From the GKR's return to the claims' closure, with values**: `SF`, an error with the mirror failing, or
    `slice_index_fail`. -/
theorem sc_okF (env : Env) (a : Arg) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needT needF : Nat} (hnS : 1152 + needS ≤ need) (hnT : 1152 + needT ≤ need)
    (hnF : 1152 + needF ≤ need)
    (hns : Transcript.NextScalarT.specT env p L.nextScalar.idx needS)
    (hnsP : NextScalar.spec env p L.nextScalar.idx needS)
    (hnss : Transcript.NextScalarsT.specT env p L.nextScalars.idx needT)
    (hnssP : NextScalars.spec env p L.nextScalars.idx needT)
    (hsf : Runtime.Aborts env p L.sliceIndexFail.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hcm : Common env a p i need Q ret top rest regs m)
    (hnext : ∀ R M, SF env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 328, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, GF env a ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 200, ret, top⟩ :: rest, R, M⟩ := by
  obtain ⟨hstop, hstk, h16, hW, hC, hA, hx2, -, herr⟩ := hcm
  rintro R M ⟨⟨h2, h8, h22, h23, h19, h18, h24, h26, h27, h20, h21, h25, h9, hB, hL3, hWv, hWl, hRes⟩, hB3, w, beta,
    tg, hG, hWV, hb1, hb2, hM⟩
  have hlim : env.stackLimit.toNat + 1152 ≤ top.toNat := by omega
  have hnss' := nss_sealedF (ret := ret) hnss hnssP hA hC hx2 hlim hW.top_le (gS a.l tg)
  have hns' := nsSel (ret := ret) hns hnsP hA hC hx2 hlim hW.top_le L.base (nS2 (gS a.l tg))
    (nS1 (nS2 (gS a.l tg)))
  have hsf' : HoldsT env p L.sliceIndexFail.idx needF (fun _ _ => True) (fun _ _ _ _ => False)
      (Stop := AbortStop) := hsf.mono_stop fun _ _ _ _ _ h => h
  have hR : R .x2 = top + 18446744073709550464#64 ∧ R .x8 = regs .x10 ∧ R .x22 = regs .x12 ∧
      R .x23 = regs .x11 ∧ R .x9 = 18446744073709551615#64 := ⟨h2, h8, h22, h23, h9⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hwT : Runtime.MemsetT.InWin env (regs .x12) 360 := hB.2.1.2.1
  have hX := PLift.up (And.intro hB (And.intro hL3 (And.intro hWv (And.intro hWl hRes))))
  have hCX := PLift.up hC
  have hY := PLift.up (And.intro h19 (And.intro h18 (And.intro h24 (And.intro h26 (And.intro h27
    (And.intro h20 (And.intro h21 h25)))))))
  have hV := PLift.up (And.intro hB3 (And.intro hG (And.intro hWV (And.intro hb1 (And.intro hb2 hM)))))
  have hAX := PLift.up hA
  clear hB h2 h8 h22 h23 hC hL3 h24 h26 h27 h20 h21 h25 h9 hWv hWl hRes hB3 hG hWV hb1 hb2 hM hA
  rv_introT hR
  rv_symT hp stop [306, 132, 298, 316, 328] with [hL, hlim, hwT, h19, h18] using [hns', hnss', hsf']
  -- the GKR's error
  · xe 306 hX.down.1
    obtain ⟨-, hG, -, -, -, hM⟩ := hV.down
    rcases hg : (Model.verifyGkrRust (pl a.l).depth).run tg with _ | ⟨⟨cr, pt, tv⟩, t'⟩ <;> rw [hg] at hM
    · rw [hG, r3_none hg]
    · exact absurd hc hM.2.2.2.1
  · nssp
  · e0 hret3_16 hc (ck_ok hTr.1 hE (.inl hc_2))
  · nsp1 hret3_16 hc
  · e1 hret3_16 hret4_16 hc_5 hc (ck_ok hTr.1 hE (.inl hc_2))
  · nsp2 hret3_16 hret4_16 hc_5 hc
  · sff hret3_16 hret4_16 hret5_16 hret3_14 hret4_14 hret5_14 hc_5 hc_6 hc (ck_ok hTr.1 hE (.inl hc_2))
  · e2 hret3_16 hret4_16 hret5_16 hc_5 hc_6 hc (ck_ok hTr.1 hE (.inl hc_2))
  · xe 132 hX.down.1
    gks
    rw [hG, r4_err (ck_err hTr.1 hE hc_2 hc)]
  · nssp
  · e0 hret8_16 hc (ck_ok hTr.1 hE (.inr hc_3))
  · nsp1 hret8_16 hc
  · e1 hret8_16 hret9_16 hc_6 hc (ck_ok hTr.1 hE (.inr hc_3))
  · nsp2 hret8_16 hret9_16 hc_6 hc
  · sff hret8_16 hret9_16 hret10_16 hret8_14 hret9_14 hret10_14 hc_6 hc_7 hc (ck_ok hTr.1 hE (.inr hc_3))
  · e2 hret8_16 hret9_16 hret10_16 hc_6 hc_7 hc (ck_ok hTr.1 hE (.inr hc_3))

end Rv64mc.Proof.Bus.BusBalW.Head

/-- info: 'Rv64mc.Proof.Bus.BusBalW.Head.sc_okF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.BusBalW.Head.sc_okF
