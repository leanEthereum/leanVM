module

public import X86.Pilot.WitPH333

/-!
# `Witness::prove`'s head: `dot` (328 to 336)

`s333`: walk `w333`, `dot` by its contract, cut 336 (`Q328` by `q328Call`, the value by `dotV`). `s328`: 328 to
332 to 333 to 336.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts X86.Pilot.WitPWalks X86.Pilot.WitPWalksKit
  X86.Code.F.Prove
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G Geo geo stackPart stack_in bd_stk bd_gone aG mapped_get none_of_kept run_ok)

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **`dot`** (333 to 336). -/
theorem s333 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 960 ≤ K)
    (hdot : Spec (Labels.label dotL) FieldDot.Pre FieldDot.Post) {m : MachineData} (hpre : Pre C R K m)
    {seg rl : List V} {st : MachineState} (a : M333 C R K k m seg rl st) :
    Eventually stepX (H336 C R K k m seg rl) st := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have a1 := gm.al1
  have a2 := gm.al2
  have h0 := gm.h0
  have h8 := gm.h8
  have hga := gm.ga
  have q := a.q
  have bd := q.hk.bd
  obtain ⟨hl, h424, hptr, hl8240⟩ := lens333 hpre q
  obtain ⟨gM, gN, -⟩ := bd_stk hpre (by omega) bd (b := G m) (n := 87936) (by omega) (by omega)
  let E := Env.ofMachine st.data [(G m, 87936)] (fun _ => 0) (Host.addrOf (k + 336)).toBitVec
  have hwf : E.WF := by env_with [⟨gM, gN⟩] [hg, h0, h8, a1, a2]
  have hBG : B m = G m + BitVec.ofNat 64 32 := (below_add _ _).symm
  have hrsp : st.data.regs.get64 .rsp = G m + BitVec.ofNat 64 32 := bd.rsp.trans hBG
  have hr15 : st.data.regs.get64 .r15 = G m + BitVec.ofNat 64 8256 := q.r15.trans (aG m 8224)
  have hm : Match E SF328 st.data := by match_with using [SF328] [hrsp, hr15] [hg, h0, h8, a1, a2, hga]
  have hld : ∀ o, o + 8 ≤ 87936 → E.load 0 o 8 = word st.data.dmem (G m + BitVec.ofNat 64 o) := fun o ho =>
    load_eq (r := 0) rfl gM ho
  walk_keep hp w333 hwf a.pc hm as st1 hm1 hc1 hpc1
  ok_split w333_ok with kp dx cx sp r15 l24 ww rg
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (G m + BitVec.ofNat 64 24) 8) :=
    hm1.sameOutside_range hwf ww (r := 0) (sz := 87936) (lo := 24) (hi := 32) rfl (gN.mono (by decide))
      (by decide)
  have h : CS m 8 st st1 :=
    ⟨(reg_of hm1 sp).trans (eval_ptr rfl 24), hm1.kept hwf, hf1, hm1.df, by decide, by decide⟩
  have hdi : FieldDot.aP st1.data = fw m st.data.dmem 8232 := (reg_all hm1 kp (by simp)).trans a.rdi
  have hsi : FieldDot.nOf st1.data = cn m := by
    have e : st1.data.regs.get64 .rsi = fw m st.data.dmem 8240 := (reg_all hm1 kp (by simp)).trans a.rsi
    unfold FieldDot.nOf; rw [e, ← hl8240, hl]
  have hdx : FieldDot.bP st1.data = fw m st.data.dmem 128 :=
    (reg_of hm1 dx).trans ((hld 160 (by decide)).trans (congrArg (word st.data.dmem) (aG m 128)).symm)
  have hcx : FieldDot.mOf st1.data = cn m := by
    unfold FieldDot.mOf
    rw [show st1.data.regs.get64 .rcx = _ from (reg_of hm1 cx).trans ((hld 456 (by decide)).trans
      (congrArg (word st.data.dmem) (aG m 424)).symm)]
    exact h424
  have hx : CXOk K 32 0 944 := ⟨by decide, by decide, by omega⟩
  have eT : FieldDot.T st1.data = G m + BitVec.ofNat 64 24 - BitVec.ofNat 64 944 := by unfold FieldDot.T; rw [h.sp]
  -- the window apart from the registry
  have g1 : 944 ≤ (G m).toNat + 24 := by omega_only [hg, a1, a2, h0, hK]
  have g2 : (rspOf m).toNat - (stack + 87976 + K) ≤ (G m).toNat + 24 - 944 := by omega_only [hg, a1, a2, h0, hK]
  have g3 : (G m).toNat + 32 ≤ (rspOf m).toNat + 8 := by omega_only [hg, a1, a2]
  have hT : (FieldDot.T st1.data).toNat = (G m).toNat + 24 - 944 := by
    unfold FieldDot.T; rw [toNat_below (by rw [h.sp, toNat_add_ofNat _ _ (by omega)]; omega_only [g1]), h.sp,
      toNat_add_ofNat _ _ (by omega)]
  obtain ⟨-, tN, tG⟩ := bd_stk hpre (by omega_only [hK]) bd (b := FieldDot.T st1.data) (n := 952)
    (by rw [hT]; omega_only [g2]) (by rw [hT]; omega_only [g1, g3])
  -- the table and the slices at the call
  have hbS : ∀ q, InRange (G m + BitVec.ofNat 64 24) 8 q → InRange (Stack K m).1 (Stack K m).2 q := fun q hq =>
    stack_in hpre (by omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (by rw [toNat_add_ofNat _ _ (by omega)]; omega) hq
  obtain ⟨-, w0, w1⟩ := tbAt (by omega) hpre bd h.f1 hbS (t := FieldMul.tableAddr) (by simp)
  have hg' : FieldDot.gOf st1.data = gT := by
    unfold FieldDot.gOf word128 gT; rw [w0, w1]
  obtain ⟨wV, wE, wF⟩ := q.words
  have wc0 : capAt st.data.dmem (ab m 8224) ≠ 0 := by have := wV.le; have := cn_pos m; omega
  have wle := wV.le
  have esA : esAt st1.data.dmem (FieldDot.aP st1.data) (cn m) = eqSumsM (shapeOf m) (cmOf m) (instOf m) := by
    rw [← wE, hdi]
    unfold vecE
    rw [hptr, hl]
    refine StackOpenHead.esAt_congr fun o ho => word_congr fun j hj => h.f1 _ fun hx' => ?_
    have := wF wc0 (o + j) (by omega)
    rw [hptr] at this
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx'
    exact fresh_stk (by omega) hpre this (hbS _ hx')
  have wws := q.kp.wws
  have bc0 : (fw m st.data.dmem 416).toNat ≠ 0 := by have := wws.1.le; have := cn_pos m; omega
  have esB : esAt st1.data.dmem (FieldDot.bP st1.data) (cn m) =
      wordWeightsM (shapeOf m) (firstM (instOf m) seg rl) := by
    rw [← wws.1.els, hdx, h424]
    refine StackOpenHead.esAt_congr fun o ho => word_congr fun j hj => h.f1 _ fun hx' => ?_
    have ble := wws.1.le
    rw [h424] at ble
    have := wws.2 bc0 (o + j) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx'
    exact fresh_stk (by omega) hpre this (hbS _ hx')
  obtain ⟨v0, v1⟩ := dotV hsi hcx esA esB hg'
  refine CallFrame.step (hcCf (by omega) hpre bd h) hpc1 hdot (dotPre hK hpre a h hdi hsi hdx hcx)
    (X := CX m 32 0 944 st1.data) (fun d' hq => ⟨hq.2.2.1.mono fun q hx' => by
      rw [eT] at hx'; exact .inr (.inr (.inr hx')), hq.2.2.2⟩) (hcWs (by omega) hpre bd h hx)
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨qa, qd, qS, qsv⟩ := hq
  have hS : SameOutside st1.data.dmem st2.data.dmem (CX m 32 0 944 st1.data) := qS.mono fun q hx' => by
    rw [eT] at hx'; exact .inr (.inr (.inr hx'))
  have hlv : ∀ q, (st1.data.dmem.get? q).isSome → live st2.data.dmem q = live st1.data.dmem q := fun q _ =>
    live_eq qS (fun i hi hx' => not_inRange_of_apart (show Apart base size (FieldDot.T st1.data) 944 by
      unfold Apart at tG ⊢; omega) base_nw (tN.mono (by decide)) hi hx') q
  have hr : ∀ r ∈ [Reg64.rbx, .rbp, .r15], st2.data.regs.get64 r = st.data.regs.get64 r := fun r hr' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with rfl | rfl | rfl
    · exact (qsv.1 .rbx rfl).trans (reg_all hm1 kp (by simp))
    · exact (qsv.1 .rbp rfl).trans (reg_all hm1 kp (by simp))
    · exact (qsv.1 .r15 rfl).trans ((reg_of hm1 r15).trans ((eval_ptr rfl 8256).trans hr15.symm))
  have q2 := q328Call (by omega) hpre q h hx hsp2 hS qsv.2.1 hlv hcf2 hr
  have kf : ∀ x, 32 ≤ x → 32 + x + 8 ≤ 87936 → fw m st2.data.dmem x = fw m st.data.dmem x := fun x h1 h2 =>
    hcFw (by omega) hpre bd h hx hS (by omega) h2 (.inr (by omega))
  refine ⟨hpc2, q2.hk, q2.tr, q2.kp, q2.words, ?_, ?_, qa.trans v0, qd.trans v1, q2.r15, q2.ob⟩
  · rw [(lens333 hpre q2).2.2.1, kf 400 (by decide) (by decide), kf 8232 (by decide) (by decide)]
    exact a.w400
  · show fw m st2.data.dmem 528 = fw m st2.data.dmem 8240
    rw [kf 528 (by decide) (by decide), kf 8240 (by decide) (by decide)]
    exact a.w528

/-- **`dot`** (328 to 336). -/
theorem s328 {C : Callees} {R : Rep C} {K k : Nat} (hp : Placed code k) (hK : 960 ≤ K)
    (hdot : Spec (Labels.label dotL) FieldDot.Pre FieldDot.Post) : HStep C R K (H328 C R K k) (H336 C R K k) := by
  intro m hpre seg rl st a
  refine Eventually.bind (s328a hp (by omega) hpre a) fun st1 h1 => ?_
  refine Eventually.bind (s332 hp (by omega) hpre h1) fun st2 h2 => ?_
  exact s333 hp hK hdot hpre h2

end

end

end X86.Pilot.WitPHead
