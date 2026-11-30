module

public import X86.Cfg.SpecWLiftKit

/-!
# `Terms::lift`'s pool task, every step's writes confined: the vector turns, the rings

The pilot's `vStep` (`mul_unreduced` into the frame), `v2Step` (`reduce` into the frame), `v3Step`, `r0Step`,
`rStep`, `dStep` over `wstep (Wt m)`.
-/

namespace X86.Pilot.LiftSteps1d

open X86.Sym X86.Model X86.Code.F.New_call_31 X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1 X86.Pilot.LiftSteps1b

@[expose] public section

section
variable [XHost]

/-- **Vector turn `k`'s `mul_unreduced`**: `pi`'s chunk times `g`, unreduced, at 1760; `out`'s chunk copied. -/
theorem vStepW {k : Nat} (hp : Placed code k)
  (hmu : SpecW (Labels.label mulUL) MulUnreduced.Pre MulUnreduced.Wt MulUnreduced.Post)
    {m : MachineData} (hpre : Pre m) {h p t : Nat} (st : MachineState) (hV : AtV k m h p t st) :
    Eventually (wstep (Wt m)) (AtVM k m h p t) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hV.base
  have hb := hV.blk
  have hk := hB.cf.kept
  have hlt := hV.lt
  have hkl := hV.kl
  have hvw := hV.vw
  let E := Env.ofMachine st.data [(G m, 2816), (patA m p, 1048)] (fun _ => 0) (Host.addrOf (k + 136)).toBitVec
  have hwf : E.WF := wfP hpre hlt hk _
  have hmG := (mapG0 hpre hk).1
  have hm : Match E (SV t) st.data := by
    have h0 : Match E (init [2816, 1048] [(.rsp, .ptr 0 32), (.r14, .lit (128 * t)), (.r13, .ptr 0 1760),
        (.r15, .ptr 0 480), (.r12, .ptr 0 608)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 32).symm, hvw.r14,
        hvw.r13.trans (eval_ptr rfl 1760).symm, hvw.r15.trans (eval_ptr rfl 480).symm,
        hvw.r12.trans (eval_ptr rfl 608).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias ?_).withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2816) rfl]; omega)
    rw [Env.base_eq (b := patA m p) (n := 1048) rfl, ofInt0]
    exact hvw.rbx
  have hv1 : vOk t = true := ((Bool.and_eq_true _ _).mp (v_ok t hkl)).1
  have hs0 := v_sp t hkl
  unfold vOk at hv1
  unfold vSp at hs0
  split at hv1
  · rename_i lf hlf
    simp only [hlf] at hs0
    ok_split hv1 with hstop hsp hdi hsi hdx h14 h12 h13 h15 hkp hret hcp hpi hspl hww hrg
    refine walk_casesW hp hlf hwf (fun lf' hl => by
      rw [List.mem_singleton] at hl
      subst hl
      rw [hstop]
      rfl)
      (fun lf hl => mem_of_allOf (allWithin_box hlf (wV_w t hkl) (r := 0) (lo := 0) (hi := 2816) rfl (by decide)
        (covG hpre)) hl) hV.pc hm fun lf' hl st1 ⟨hm1, _, hpc1⟩ => ?_
    rw [List.mem_singleton] at hl
    subst hl
    rw [hstop] at hpc1
    have hcpw : ∀ w < 16, loadSym lf'.S.mem 0 (cpO w) 8 = .load 0 (736 + 128 * t + 8 * w) 8 :=
      fun w hw => beq_iff_eq.mp (List.all_eq_true.mp hcp w (List.mem_range.mpr hw))
    have hpiw : ∀ w < 16, loadSym lf'.S.mem 0 (480 + 8 * w) 8 = .load 1 (24 + 128 * t + 8 * w) 8 :=
      fun w hw => beq_iff_eq.mp (List.all_eq_true.mp hpi w (List.mem_range.mpr hw))
    have hspw : ∀ w < 16, loadSym lf'.S.mem 0 (608 + 8 * w) 8 = .load 0 (224 + 8 * (w % 4)) 8 :=
      fun w hw => beq_iff_eq.mp (List.all_eq_true.mp hspl w (List.mem_range.mpr hw))
    have hs4 : ∀ j < 4, loadSym lf'.S.mem 0 (224 + 8 * j) 8 = .load 0 (224 + 8 * j) 8 :=
      fun j hj => beq_iff_eq.mp (List.all_eq_true.mp hs0 j (List.mem_range.mpr hj))
    have hw1 : ∀ o, o + 8 ≤ 2816 → fwd m st1.data.dmem o = (loadSym lf'.S.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (sz := 2816) (by rw [hrg]; rfl) rfl ho
    have hL0 : ∀ o, o + 8 ≤ 2816 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho => ldG rfl hmG ho
    have hf1 := walk_lw hm1 hwf hww rfl (by decide)
    have hk1 := hm1.kept hwf
    have hcf1 : CallFrame m (LiftModel.SA m) (svWs m) st1.data :=
      hB.cf.keep hf1 (fun q hq j hj h => svWs_out hpre q hq j hj h) hm1.df hk1
    have hb1 := blk_keep hpre hb hf1 fun q h => lw_T hpre h
    have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 24)
    have hself : MulUnreduced.selfOf st1.data = G m + BitVec.ofNat 64 480 :=
      (hm1.regs .rsi _ hsi).trans (eval_ptr rfl 480)
    have hrhs : MulUnreduced.rhsOf st1.data = G m + BitVec.ofNat 64 608 :=
      (hm1.regs .rdx _ hdx).trans (eval_ptr rfl 608)
    have hout : MulUnreduced.outOf st1.data = G m + BitVec.ofNat 64 1760 :=
      (hm1.regs .rdi _ hdi).trans (eval_ptr rfl 1760)
    have hPre := mulPre hpre (hk.trans hk1) hself hrhs hout hsp1
    have hX : ∀ q, InRange (MulUnreduced.outOf st1.data) 256 q → LW m q := fun q hq =>
      call_lw hpre (a := 1760) (n := 256) (by decide) (by decide) (by rw [← hout]; exact hq)
    refine CallFrame.stepW hcf1 hpc1 hmu hPre (fun q h => .inr (lw_T hpre (hX q h)))
      (X := InRange (MulUnreduced.outOf st1.data) 256)
      (fun d' hq => ⟨hq.2.1, hq.2.2⟩) (fun q hq j hj hin => svWs_out hpre q hq j hj (hX _ hin))
      fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
    obtain ⟨hacc, hf2, hsv2⟩ := hq
    have hf2' := hf2
    rw [hout] at hf2'
    have hc2 : ∀ o, o + 8 ≤ 1760 → fwd m st2.data.dmem o = fwd m st1.data.dmem o :=
      fun o ho => fwd_call hpre hf2' (by decide) (.inl ho) (by omega)
    have haW : ∀ e < 8, ∀ hh < 2, MulUnreduced.aW st1.data e hh = piW m p (8 * t + e) hh := by
      intro e he hh hhh
      unfold MulUnreduced.aW
      rw [hself, offA, show 480 + (16 * e + 8 * hh) = 480 + 8 * (2 * e + hh) by omega]
      show fwd m st1.data.dmem _ = _
      rw [hw1 _ (by omega), hpiw _ (by omega),
        ldPat hpre (Nat.le_of_lt hb.lt) hb.frame hk hlt rfl (o := 24 + 128 * t + 8 * (2 * e + hh)) (by omega)]
      unfold piW
      congr 1
      omega
    have hbW : ∀ e < 8, ∀ hh < 2, MulUnreduced.bW st1.data e hh = if hh = 0 then gLo m p h else gHi m p h := by
      intro e he hh hhh
      unfold MulUnreduced.bW
      rw [hrhs, offA, show 608 + (16 * e + 8 * hh) = 608 + 8 * (2 * e + hh) by omega]
      show fwd m st1.data.dmem _ = _
      rw [hw1 _ (by omega), hspw _ (by omega), hL0 _ (by omega), hvw.splat _ (by omega),
        show (2 * e + hh) % 4 % 2 = hh by omega]
    refine ⟨hpc2, hlt, hkl, hV.nz, fun e he c hc q hq => ?_, fun w hw => ?_, ⟨?_, ?_, ?_, ?_, ?_, fun j hj => ?_⟩,
      ⟨?_, ?_⟩, fun x hx w hw => ?_, blk_keep hpre hb1 hf2 fun q hq => lw_T hpre (hX q hq),
      ⟨rsp_back hsp1 hsp2, (hcs2 .rbp rfl).trans ((kp_reg hm1 hkp .rbp (by simp)).trans hB.rbp), hcf2,
        cst_keep hpre (cst_keep hpre hB.cst hf1 fun q h => h) hf2 hX⟩⟩
    · have h0 := hacc e he c hc q hq
      rw [hout, offA, haW e he 0 (by decide), haW e he 1 (by decide), hbW e he 0 (by decide),
        hbW e he 1 (by decide)] at h0
      simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] at h0
      unfold fwd
      rw [show 1760 + 64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * q =
        1760 + (64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * q) by omega]
      exact h0
    · obtain ⟨c1, c2⟩ := cpO_range w hw
      rw [hc2 _ (by omega), hw1 _ (by omega), hcpw w hw, hL0 _ (by omega),
        show 736 + 128 * t + 8 * w = 736 + 16 * (8 * t + w / 2) + 8 * (w % 2) by omega,
        hV.out _ (by omega) _ (Nat.mod_lt _ (by decide))]
      unfold outV8
      simp only [show ¬8 * t + w / 2 < 8 * t by omega, ↓reduceIte]
    · exact (hcs2 .rbx rfl).trans ((kp_reg hm1 hkp .rbx (by simp)).trans hvw.rbx)
    · exact (hcs2 .r14 rfl).trans (hm1.regs .r14 _ h14)
    · exact (hcs2 .r12 rfl).trans ((hm1.regs .r12 _ h12).trans (eval_ptr rfl 608))
    · exact (hcs2 .r13 rfl).trans ((hm1.regs .r13 _ h13).trans (eval_ptr rfl 1760))
    · exact (hcs2 .r15 rfl).trans ((hm1.regs .r15 _ h15).trans (eval_ptr rfl 480))
    · rw [hc2 _ (by omega), hw1 _ (by omega), hs4 j hj, hL0 _ (by omega)]
      exact hvw.splat j hj
    · rw [hc2 40 (by decide), walk_avoid hm1 hwf hww rfl (lo := 32) (hi := 192) (by decide) (by decide) (by decide)
        (by decide)]
      exact hV.pw.w40
    · rw [hc2 56 (by decide), walk_avoid hm1 hwf hww rfl (lo := 32) (hi := 192) (by decide) (by decide) (by decide)
        (by decide)]
      exact hV.pw.w56
    · rw [hc2 _ (by omega)]
      exact walk_out hm1 hwf hww rfl (by decide) hV.out x hx w hw
  · exact absurd hv1 (by decide)

end

end

end X86.Pilot.LiftSteps1d

namespace X86.Pilot.LiftSteps1e

open X86.Sym X86.Model X86.Code.F.New_call_31 X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1 X86.Pilot.LiftSteps1b X86.Pilot.LiftSteps1d

@[expose] public section

section
variable [XHost]

/-- **Vector turn `k`'s `reduce`**: the chunk's products, reduced, at 352. -/
theorem v2StepW {k : Nat} (hp : Placed code k)
  (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt AccReduce.Post)
    {m : MachineData} (hpre : Pre m) {h p t : Nat} (st : MachineState) (hM : AtVM k m h p t st) :
    Eventually (wstep (Wt m)) (AtVR k m h p t) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hM.base
  have hb := hM.blk
  have hk := hB.cf.kept
  have hvw := hM.vw
  let E := Env.ofMachine st.data [(G m, 2816)] (fun _ => 0) (Host.addrOf (k + 139)).toBitVec
  have hwf : E.WF := envG hpre hk _ _
  have hm : Match E SM st.data := matchSM hpre hB.rsp _ _
  ok_split wV2_0 with s0sp s0di s0si s0kp s0ret s0ww s0rg
  refine walk_thenW hp wV2 hwf (by walk_ret)
    (allWithin_box wV2 wV2_w (r := 0) (lo := 0) (hi := 2816) rfl (by decide) (covG hpre)) hM.pc hm
      ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hf1 := walk_lw hm1 hwf s0ww rfl (by decide)
  have hk1 := hm1.kept hwf
  have hcf1 : CallFrame m (LiftModel.SA m) (svWs m) st1.data :=
    hB.cf.keep hf1 (fun q hq j hj h => svWs_out hpre q hq j hj h) hm1.df hk1
  have hb1 := blk_keep hpre hb hf1 fun q h => lw_T hpre h
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 24 := (hm1.regs .rsp _ s0sp).trans (eval_ptr rfl 24)
  have hacc : AccReduce.accOf st1.data = G m + BitVec.ofNat 64 1760 := (hm1.regs .rsi _ s0si).trans hvw.r13
  have hout : AccReduce.outOf st1.data = G m + BitVec.ofNat 64 352 := (hm1.regs .rdi _ s0di).trans (eval_ptr rfl 352)
  have hPre := redPre hpre (hk.trans hk1) (Nat.le_of_lt hb1.lt) hb1.frame hacc hout hsp1
  have hX : ∀ q, InRange (AccReduce.outOf st1.data) 128 q → LW m q := fun q hq =>
    call_lw hpre (a := 352) (n := 128) (by decide) (by decide) (by rw [← hout]; exact hq)
  refine CallFrame.stepW hcf1 hpc1 hred hPre (fun q h => .inr (lw_T hpre (hX q h)))
    (X := InRange (AccReduce.outOf st1.data) 128)
    (fun d' hq => ⟨hq.2.1, hq.2.2⟩) (fun q hq j hj hin => svWs_out hpre q hq j hj (hX _ hin))
    fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  obtain ⟨hres, hf2, hsv2⟩ := hq
  have hf2' := hf2
  rw [hout] at hf2'
  have hc2 : ∀ o, (o + 8 ≤ 352 ∨ 480 ≤ o) → o + 8 ≤ 2816 → fwd m st2.data.dmem o = fwd m st1.data.dmem o :=
    fun o h1 h2 => fwd_call hpre hf2' (by decide) h1 h2
  have hc1 : ∀ o, 32 ≤ o → o + 8 ≤ 2816 → fwd m st1.data.dmem o = fwd m st.data.dmem o :=
    fun o h1 h2 => walk_avoid hm1 hwf s0ww rfl (lo := 32) (hi := 2816) (by decide) h1 h2 (by decide)
  have haccW : ∀ e < 8, ∀ c < 2, ∀ hh < 2, AccReduce.accW st1.data e c hh =
      (MulUnreduced.kar c (piW m p (8 * t + e) 0) (piW m p (8 * t + e) 1) (gLo m p h) (gHi m p h)).extractLsb'
        (64 * hh) 64 := by
    intro e he c hc hh hhh
    unfold AccReduce.accW
    rw [hacc, offA]
    show fwd m st1.data.dmem _ = _
    rw [hc1 _ (by omega) (by omega), show 1760 + (64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * hh) =
      1760 + 64 * (e / 2) + 32 * c + 16 * (e % 2) + 8 * hh by omega]
    exact hM.acc e he c hc hh hhh
  refine ⟨hpc2, hM.lt, hM.kl, hM.nz, fun e he c hc => ?_, fun w hw => ?_, ⟨?_, ?_, ?_, ?_, ?_, fun j hj => ?_⟩,
    ⟨?_, ?_⟩, fun x hx w hw => ?_, blk_keep hpre hb1 hf2 fun q hq => lw_T hpre (hX q hq),
    ⟨rsp_back hsp1 hsp2, (hcs2 .rbp rfl).trans ((kp_reg hm1 s0kp .rbp (by simp)).trans hB.rbp), hcf2,
      cst_keep hpre (cst_keep hpre hB.cst hf1 fun q h => h) hf2 hX⟩⟩
  · have h0 := hres e he c hc
    rw [hout, offA, haccW e he c hc 0 (by decide), haccW e he c hc 1 (by decide)] at h0
    unfold fwd
    rw [show 352 + 16 * e + 8 * c = 352 + (16 * e + 8 * c) by omega, h0]
    exact mulE_kar _ _ _ _ _
  · obtain ⟨c1, c2⟩ := cpO_range w hw
    rw [hc2 _ (.inl c2) (by omega), hc1 _ (by omega) (by omega)]
    exact hM.copy w hw
  · exact (hcs2 .rbx rfl).trans ((kp_reg hm1 s0kp .rbx (by simp)).trans hvw.rbx)
  · exact (hcs2 .r14 rfl).trans ((kp_reg hm1 s0kp .r14 (by simp)).trans hvw.r14)
  · exact (hcs2 .r12 rfl).trans ((kp_reg hm1 s0kp .r12 (by simp)).trans hvw.r12)
  · exact (hcs2 .r13 rfl).trans ((kp_reg hm1 s0kp .r13 (by simp)).trans hvw.r13)
  · exact (hcs2 .r15 rfl).trans ((kp_reg hm1 s0kp .r15 (by simp)).trans hvw.r15)
  · rw [hc2 _ (.inl (by omega)) (by omega), hc1 _ (by omega) (by omega)]
    exact hvw.splat j hj
  · rw [hc2 40 (.inl (by decide)) (by decide), hc1 40 (by decide) (by decide)]
    exact hM.pw.w40
  · rw [hc2 56 (.inl (by decide)) (by decide), hc1 56 (by decide) (by decide)]
    exact hM.pw.w56
  · rw [hc2 _ (.inr (by omega)) (by omega), hc1 _ (by omega) (by omega)]
    exact hM.out x hx w hw

/-- **Vector turn `k`'s add-in**: `out`'s chunk the copy XOR the products; the next turn, or past the last the next
pattern or the rings. -/
theorem v3StepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {h p t : Nat} (st : MachineState)
    (hR : AtVR k m h p t st) :
    Eventually (wstep (Wt m)) (fun st' => AtV k m h p (t + 1) st' ∨ AtP k m h (p + 1) st' ∨ AtR0 k m h st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hR.base
  have hb := hR.blk
  have hk := hB.cf.kept
  have hvw := hR.vw
  have hkl := hR.kl
  have hlt := hR.lt
  let E := Env.ofMachine st.data [(G m, 2816)] (fun _ => 0) 0
  have hwf : E.WF := envG hpre hk _ _
  have hmG := (mapG0 hpre hk).1
  have hm : Match E (SV3 t) st.data := by
    have h0 : Match E (init [2816] [(.rsp, .ptr 0 32), (.r14, .lit (128 * t))]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 32).symm, hvw.r14, trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2816) rfl]; omega)
  have hL0 : ∀ o, o + 8 ≤ 2816 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho => ldG rfl hmG ho
  have leaf : ∀ (S : SState) (st' : MachineState), Match E S st'.data → S.regions = [2816] →
      (List.range 16).all (fun w => loadSym S.mem 0 (736 + 128 * t + 8 * w) 8 ==
        .bin .xor .W64 (.load 0 (cpO w) 8) (.load 0 (352 + 8 * w) 8)) = true →
      writesWithin S [(0, 736 + 128 * t, 864 + 128 * t)] = true →
      OutW m st'.data.dmem (outV8 m h p (t + 1)) ∧
        (∀ o, (o + 8 ≤ 736 + 128 * t ∨ 864 + 128 * t ≤ o) → o + 8 ≤ 2816 →
          fwd m st'.data.dmem o = fwd m st.data.dmem o) ∧ SameOutside st.data.dmem st'.data.dmem (LW m) := by
    intro S st' hm' hrg hall hww
    have hk' : ∀ o, (o + 8 ≤ 736 + 128 * t ∨ 864 + 128 * t ≤ o) → o + 8 ≤ 2816 →
        fwd m st'.data.dmem o = fwd m st.data.dmem o :=
      fun o h1 h2 => walk_one hm' hwf hww rfl (by omega) (by omega) h1 h2
    refine ⟨out_turn hR.out (fun i hi => ?_) hk' hkl, hk', walk_lw hm' hwf hww rfl (lw_turn t hkl)⟩
    obtain ⟨c1, c2⟩ := cpO_range i hi
    unfold fwd
    rw [hm'.word hwf (r := 0) (sz := 2816) (by rw [hrg]; rfl) rfl (o := 736 + 128 * t + 8 * i) (by omega),
      beq_iff_eq.mp (List.all_eq_true.mp hall i (List.mem_range.mpr hi))]
    show BinOp.apply .xor .W64 ((Sym.load 0 (cpO i) 8).eval E) ((Sym.load 0 (352 + 8 * i) 8).eval E) = _
    rw [hL0 _ (by omega), hL0 _ (by omega), xorW, hR.copy i hi,
      show 352 + 8 * i = 352 + 16 * (i / 2) + 8 * (i % 2) by omega, hR.res _ (by omega) _ (Nat.mod_lt _ (by decide)),
      patAcc_gnz hR.nz]
  have hv3 : v3Ok t = true := ((Bool.and_eq_true _ _).mp (v_ok t hkl)).2
  unfold v3Ok at hv3
  try dsimp only at hv3
  split at hv3
  · -- The next turn.
    rename_i lf hlf
    ok_split hv3 with ht7 hstop h14 hbx hcn hwr
    obtain ⟨⟨⟨⟨hsp, hkp⟩, hall⟩, hww⟩, hrg⟩ := hwr
    have t7 := of_decide_eq_true ht7
    refine walk_casesW hp hlf hwf (fun lf' hl => by
      rw [List.mem_singleton] at hl
      subst hl
      rw [hstop]
      trivial)
      (fun lf hl => mem_of_allOf (allWithin_box hlf (wV3_w t hkl) (r := 0) (lo := 0) (hi := 2816) rfl (by decide)
        (covG hpre)) hl) hR.pc hm fun lf' hl st' ⟨hm', hc, hpc'⟩ => ?_
    rw [List.mem_singleton] at hl
    subst hl
    rw [hstop] at hpc'
    obtain ⟨hout, hkeep, hf⟩ := leaf _ st' hm' hrg hall hww
    exact .done _ (.inl ⟨hpc', hlt, by omega, hR.nz, ⟨(hm'.regs .rbx _ hbx).trans hvw.rbx, hm'.regs .r14 _ h14,
      (kp_reg hm' hkp .r12 (by simp)).trans hvw.r12, (kp_reg hm' hkp .r13 (by simp)).trans hvw.r13,
      (kp_reg hm' hkp .r15 (by simp)).trans hvw.r15,
      fun j hj => (hkeep _ (.inl (by omega)) (by omega)).trans (hvw.splat j hj)⟩,
      ⟨(hkeep 40 (.inl (by omega)) (by decide)).trans hR.pw.w40, (hkeep 56 (.inl (by omega)) (by decide)).trans
        hR.pw.w56⟩, hout, blk_keep hpre hb hf fun q h => lw_T hpre h,
      base_keep hpre hB hf (fun q h => h) ((hm'.regs .rsp _ hsp).trans (eval_ptr rfl 32))
        (kp_reg hm' hkp .rbp (by simp)) hm'.df (hm'.kept hwf)⟩)
  · -- Past the last turn: the next pattern or the rings.
    rename_i l0 l1 hlf
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hv3
    obtain ⟨⟨⟨⟨⟨ht, hs0⟩, hs1⟩, hc0⟩, hc1⟩, ⟨⟨h140, hbx0⟩, ⟨⟨⟨⟨hsp0, hkp0⟩, hall0⟩, hww0⟩, hrg0⟩⟩,
      ⟨⟨h141, hbx1⟩, ⟨⟨⟨⟨hsp1, hkp1⟩, hall1⟩, hww1⟩, hrg1⟩⟩⟩ := hv3
    subst ht
    have h56 : E.load 0 56 8 = patsP m + BitVec.ofNat 64 (1048 * patsN m) := (hL0 56 (by decide)).trans hR.pw.w56
    have hcp := cond_pat hpre (E := E) hlt hvw.rbx h56
    have hbxn : BinOp.apply .add .W64 (BitVec.ofNat 64 1048) (st.data.regs.get64 .rbx) = patA m (p + 1) := by
      rw [hvw.rbx, pat_add]
    refine walk_casesW hp hlf hwf (fun lf' hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> first | (rw [hs0]; trivial) | (rw [hs1]; trivial))
      (fun lf hl => mem_of_allOf
        (allWithin_box hlf (wV3_w 7 (by decide)) (r := 0) (lo := 0) (hi := 2816) rfl (by decide)
        (covG hpre)) hl) hR.pc hm
      fun lf' hl st' ⟨hm', hc, hpc'⟩ => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · rw [hs0] at hpc'
      rw [hc0] at hc
      have hn := (hcp _ hc.1).mp rfl
      obtain ⟨hout, hkeep, hf⟩ := leaf _ st' hm' hrg0 hall0 hww0
      refine .done _ (.inr (.inl ⟨hpc', hn, (hm'.regs .rbx _ hbx0).trans hbxn,
        ⟨(hkeep 40 (.inl (by omega)) (by decide)).trans hR.pw.w40,
          (hkeep 56 (.inl (by omega)) (by decide)).trans hR.pw.w56⟩, fun x hx w hw => ?_,
        blk_keep hpre hb hf fun q h => lw_T hpre h,
        base_keep hpre hB hf (fun q h => h) ((hm'.regs .rsp _ hsp0).trans (eval_ptr rfl 32))
          (kp_reg hm' hkp0 .rbp (by simp)) hm'.df (hm'.kept hwf)⟩))
      rw [hout x hx w hw]
      unfold outV8
      simp only [show x < 8 * (7 + 1) by omega, ↓reduceIte]
    · rw [hs1] at hpc'
      rw [hc1] at hc
      have hn : p + 1 = patsN m := by
        have := hcp _ hc.1
        simp only [Bool.false_eq_true, false_iff, Nat.not_lt] at this
        omega
      obtain ⟨hout, hkeep, hf⟩ := leaf _ st' hm' hrg1 hall1 hww1
      refine .done _ (.inr (.inr ⟨hpc', (hkeep 40 (.inl (by omega)) (by decide)).trans hR.pw.w40,
        fun x hx w hw => ?_, blk_keep hpre hb hf fun q h => lw_T hpre h,
        base_keep hpre hB hf (fun q h => h) ((hm'.regs .rsp _ hsp1).trans (eval_ptr rfl 32))
          (kp_reg hm' hkp1 .rbp (by simp)) hm'.df (hm'.kept hwf)⟩))
      rw [hout x hx w hw, ringAcc_zero, ← hn]
      unfold outV8
      simp only [show x < 8 * (7 + 1) by omega, ↓reduceIte]
  · exact absurd hv3 (by decide)

end

end

end X86.Pilot.LiftSteps1e

namespace X86.Pilot.LiftSteps2

open X86.Sym X86.Model X86.Code.F.New_call_31 X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1 X86.Pilot.LiftSteps1b X86.Pilot.LiftSteps1c
  X86.Pilot.LiftSteps1e

@[expose] public section

section
variable [XHost]

/-- **The rings' start**: none (to the copy-out), or the first ring's head with the loop's words. -/
theorem r0StepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {h : Nat} (st : MachineState)
    (hR : AtR0 k m h st) : Eventually (wstep (Wt m)) (fun st' => AtR k m h 0 st' ∨ AtE k m h st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hR.base
  have hb := hR.blk
  have hk := hB.cf.kept
  have hs := sep hpre
  have hH := fxH hpre
  let E := Env.ofMachine st.data [(G m, 2816), (ringsP m, 24)] (fun _ => 0) 0
  have a1 := g_apart hpre hs.kH.symm
  have hwf : E.WF := Env.wf_of ⟨mapG0 hpre hk, ⟨hH.1.of_kept hk, hH.2⟩, trivial⟩ (by simp [E, a1])
  have hmG := (mapG0 hpre hk).1
  have hL0 : ∀ o, o + 8 ≤ 2816 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho => ldG rfl hmG ho
  have hL1 : ∀ o, o + 8 ≤ 24 → (Sym.load 1 o 8).eval E = word m.dmem (ringsP m + BitVec.ofNat 64 o) := fun o ho =>
    loadIn hpre (Nat.le_of_lt hb.lt) hb.frame hk (r := 1) rfl hH.1 hH.2 hs.kH.symm hs.oH.symm ho
  have hm : Match E SR0 st.data := by
    have h0 : Match E (init [2816, 24] [(.rsp, .ptr 0 32)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hB.rsp.trans (eval_ptr rfl 32).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlias ?_).withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2816) rfl]; omega)
    rw [hL0 72 (by decide), hB.cst.c72, Env.base_eq (b := ringsP m) (n := 24) rfl, ofInt0]
  have h16 : E.load 1 16 8 = BitVec.ofNat 64 (ringsN m) := (hL1 16 (by decide)).trans (toN _)
  have hrn : ringsN m < 2 ^ 64 := (word m.dmem (ringsP m + BitVec.ofNat 64 16)).isLt
  have h40 : E.load 0 40 8 = BitVec.ofNat 64 h := (hL0 40 (by decide)).trans hR.w40
  have hcond : ∀ b : Bool, (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0)).eval E = b →
      (b = true ↔ ringsN m = 0) := by
    intro b hb'
    simp only [SBool.eval, Sym.eval, h16, eqz hrn] at hb'
    rw [← hb', decide_eq_true_iff]
  ok_split wR0_0 with s0sp s014 s0kp s0mem s0rg
  ok_split wR0_1 with s1sp s114 s1dx s1kp s180 s1112 s1120 s1ww s1rg
  refine walk_thenW hp wR0 hwf (by walk_ret)
    (allWithin_box wR0 wR0_w (r := 0) (lo := 0) (hi := 2816) rfl (by decide) (covG hpre)) hR.pc hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), trivial⟩
  · -- No rings.
    have h0 := (hcond _ hc.1).mp rfl
    have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf s0mem
    refine ⟨hpc', (hm'.regs .r14 _ s014).trans h40, (fwd_dmem hd 40).trans hR.w40, fun x hx w hw => ?_,
      blk_dmem hb hd,
      base_dmem hB hd ((hm'.regs .rsp _ s0sp).trans (eval_ptr rfl 32)) (kp_reg hm' s0kp .rbp (by simp)) hm'.df⟩
    unfold liftW
    rw [h0, fwd_dmem hd]
    exact hR.out x hx w hw
  · -- The first ring.
    have h0 : ringsN m ≠ 0 := by
      have := hcond _ hc.1
      simp only [Bool.false_eq_true, false_iff] at this
      exact this
    have hf := walk_lw hm' hwf s1ww rfl (by decide)
    have hw : ∀ o, o + 8 ≤ 2816 → fwd m st'.data.dmem o = (loadSym wR0.S1.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 2816) (by rw [s1rg]; rfl) rfl ho
    refine ⟨hpc', by omega, ?_, (hm'.regs .r14 _ s114).trans h40, ⟨?_, ?_, ?_, ?_⟩,
      walk_out hm' hwf s1ww rfl (by decide) hR.out, blk_keep hpre hb hf fun p h => lw_T hpre h,
      base_keep hpre hB hf (fun p h => h) ((hm'.regs .rsp _ s1sp).trans (eval_ptr rfl 32))
        (kp_reg hm' s1kp .rbp (by simp)) hm'.df (hm'.kept hwf)⟩
    · rw [hm'.regs .rdx _ s1dx, hL1 8 (by decide)]
      unfold ringA rvP
      rw [Nat.mul_zero, BitVec.add_zero]
    · rw [walk_avoid hm' hwf s1ww rfl (lo := 40) (hi := 80) (by decide) (Nat.le_refl _) (by decide) (by decide)]
      exact hR.w40
    · exact (hw 80 (by decide)).trans (by rw [s180]; exact h64_eval h40)
    · exact (hw 112 (by decide)).trans (by rw [s1112]; exact ringEnd_eval (hL1 8 (by decide)) h16)
    · refine (hw 120 (by decide)).trans ?_
      rw [s1120]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 64) (h64.eval E) = _
      rw [h64_eval h40, addN, Nat.add_comm]

/-! ## A ring's head -/

/-- **Ring `i`'s head**: an empty part, the next ring or the copy-out; else the first run (`done = 0`). -/
theorem rStepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {h i : Nat} (st : MachineState)
    (hR : AtR k m h i st) :
    Eventually (wstep (Wt m)) (fun st' => AtR k m h (i + 1) st' ∨ AtE k m h st' ∨ AtD k m h i 0 st') st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hR.base
  have hb := hR.blk
  have hk := hB.cf.kept
  have hi := hR.lt
  have hhE : h ≤ eOf m := Nat.le_of_lt hb.lt
  have heB := hpre.eB
  have hhe := hb.lt
  obtain ⟨hwf, hm⟩ := envR hpre hi hB hR.rdx 0
  let E := Env.ofMachine st.data [(G m, 2816), (ringA m i, 88)] (fun _ => 0) 0
  have hmG := (mapG0 hpre hk).1
  have hL0 : ∀ o, o + 8 ≤ 2816 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho => ldG rfl hmG ho
  have hL1 : ∀ o, o + 8 ≤ 88 → (Sym.load 1 o 8).eval E = rgW m i o :=
    fun o ho => ldRing hpre hhE hb.frame hk hi rfl ho
  have h80 : E.load 0 80 8 = BitVec.ofNat 64 (64 * h) := (hL0 80 (by decide)).trans hR.rw.w80
  have h120 : E.load 0 120 8 = BitVec.ofNat 64 (64 * h + 64) := (hL0 120 (by decide)).trans hR.rw.w120
  have h112 : E.load 0 112 8 = rvP m + BitVec.ofNat 64 (88 * ringsN m) := (hL0 112 (by decide)).trans hR.rw.w112
  have h72 : E.load 1 72 8 = BitVec.ofNat 64 (rOff m i) := (hL1 72 (by decide)).trans (toN _)
  have h80' : E.load 1 80 8 = BitVec.ofNat 64 (rLen m i) := (hL1 80 (by decide)).trans (toN _)
  have h16 : E.load 1 16 8 = BitVec.ofNat 64 (eqLoN m i) := (hL1 16 (by decide)).trans (toN _)
  have h40 : E.load 1 40 8 = BitVec.ofNat 64 (eqHiN m i) := (hL1 40 (by decide)).trans (toN _)
  have h64 : E.load 1 64 8 = BitVec.ofNat 64 (tabN m i) := (hL1 64 (by decide)).trans (toN _)
  have hb' : rOff m i < 2 ^ 64 := (rgW m i 72).isLt
  have hbl : eqLoN m i < 2 ^ 64 := (rgW m i 16).isLt
  have hEnd := hpre.rEnd i hi
  have hv := ring_vals h80 h72 h80' h120 h16 h40 (by omega) hb' hEnd hbl
  have hlenB := hpre.lenB i hi
  have hpr := hpre.rProd i hi
  have hz := hpre.loNZ i hi
  -- A nonempty part refutes the traps.
  have traps : loN m h i < hiN m h i →
      cBw.eval E = false ∧ c65.eval E = false ∧ cSL.eval E = false ∧ cZ.eval E = false := fun hne => by
    have hsl := start_len hne
    unfold startN lenN at hsl
    unfold loN hiN at hne hsl
    exact hv.2 hne (by have := Nat.mul_comm (eqHiN m i) (eqLoN m i); omega)
      (by rw [Nat.mul_comm (eqHiN m i)]; exact hpr) hz
  have ne_of : ∀ b, cEm.eval E = b → b = false → loN m h i < hiN m h i := fun b hb1 hb2 => by
    rw [hv.1, hb2] at hb1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at hb1
    exact hb1
  have em_of : ∀ b, cEm.eval E = b → b = true → hiN m h i ≤ loN m h i := fun b hb1 hb2 => by
    rw [hv.1, hb2] at hb1
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt] at hb1
    exact hb1
  have hcr := cond_ring hpre (E := E) hi (x := .reg .rdx) hR.rdx h112
  ok_split wR_0 with s0sp s0dx s0kp s088 s0ww s0rg
  ok_split wR_5 with s5sp s5ax s5r8 s5r9 s5r12 s5kp s556 s588 s5144 s5152 s5160 s5168 s5176 s5184 s5224 s5256 s5ww
    s5rg
  -- An empty part: what the next ring's head and the copy-out share.
  have empty : ∀ st' : MachineState, Match E wR.S0 st'.data → hiN m h i ≤ loN m h i →
      OutW m st'.data.dmem (ringAcc m h (i + 1)) ∧ Blk m h st' ∧ Base m st' ∧ RW m h st'.data.dmem := by
    intro st' hm' hle
    have hf := walk_lw hm' hwf s0ww rfl (by decide)
    have av : ∀ o, (o + 8 ≤ 88 ∨ 96 ≤ o) → o + 8 ≤ 2816 → fwd m st'.data.dmem o = fwd m st.data.dmem o :=
      fun o h1 h2 => walk_one hm' hwf s0ww rfl (by decide) (by decide) h1 h2
    refine ⟨fun x hx w hw => ?_, blk_keep hpre hb hf fun p h => lw_T hpre h,
      base_keep hpre hB hf (fun p h => h) ((hm'.regs .rsp _ s0sp).trans (eval_ptr rfl 32))
        (kp_reg hm' s0kp .rbp (by simp)) hm'.df (hm'.kept hwf),
      ⟨(av 40 (.inl (by decide)) (by decide)).trans hR.rw.w40, (av 80 (.inl (by decide)) (by decide)).trans hR.rw.w80,
        (av 112 (.inr (by decide)) (by decide)).trans hR.rw.w112,
        (av 120 (.inr (by decide)) (by decide)).trans hR.rw.w120⟩⟩
    rw [av _ (.inr (by omega)) (by omega), ringAcc_empty hle hx]
    exact hR.out x hx w hw
  refine walk_thenW hp wR hwf (by walk_ret)
    (allWithin_box wR wR_w (r := 0) (lo := 0) (hi := 2816) rfl (by decide) (covG hpre)) hR.pc hm
      ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inl ?_)),
    fun st' ⟨_, hc, _⟩ => absurd ((traps (ne_of _ hc.2.1 rfl)).1.symm.trans hc.1) (by decide),
    fun st' ⟨_, hc, _⟩ => absurd ((traps (ne_of _ hc.2.2.1 rfl)).2.1.symm.trans hc.1) (by decide),
    fun st' ⟨_, hc, _⟩ => absurd ((traps (ne_of _ hc.2.2.2.1 rfl)).2.2.1.symm.trans hc.1) (by decide),
    fun st' ⟨_, hc, _⟩ => absurd ((traps (ne_of _ hc.2.2.2.2.1 rfl)).2.2.2.symm.trans hc.1) (by decide),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr ?_)), trivial⟩
  · -- An empty part, the next ring.
    have hle := em_of _ hc.2.1 rfl
    have hn := (hcr _ hc.1).mp rfl
    obtain ⟨hout, hblk, hbase, hrw⟩ := empty st' hm' hle
    refine ⟨hpc', hn, ?_, (kp_reg hm' s0kp .r14 (by simp)).trans hR.r14, hrw, hout, hblk, hbase⟩
    rw [hm'.regs .rdx _ s0dx]
    show BinOp.apply .add .W64 (BitVec.ofNat 64 88) (st.data.regs.get64 .rdx) = _
    rw [hR.rdx, ring_add]
  · -- An empty part, the copy-out.
    have hle := em_of _ hc.2.1 rfl
    have hn : i + 1 = ringsN m := by
      have := hcr _ hc.1
      simp only [Bool.false_eq_true, false_iff, Nat.not_lt] at this
      omega
    obtain ⟨hout, hblk, hbase, hrw⟩ := empty st' hm' hle
    refine ⟨hpc', (kp_reg hm' s0kp .r14 (by simp)).trans hR.r14, hrw.w40, ?_, hblk, hbase⟩
    unfold liftW
    rw [← hn]
    exact hout
  · -- A part: the first run.
    have hne := ne_of _ hc.2.2.2.2.1 rfl
    have hf := walk_lw hm' hwf s5ww rfl (by decide)
    have hw : ∀ o, o + 8 ≤ 2816 → fwd m st'.data.dmem o = (loadSym wR.S5.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 2816) (by rw [s5rg]; rfl) rfl ho
    have hsl := start_len hne
    have hlo : loN m h i - 64 * h < 64 := by unfold loN hiN at *; omega
    have e3 : lenS.eval E = BitVec.ofNat 64 (lenN m h i) :=
      lenS_eval h80 h72 h80' h120 (by omega) hb' (by omega) hEnd hne
    have av : ∀ o, (o = 40 ∨ o = 80 ∨ o = 112 ∨ o = 120) → fwd m st'.data.dmem o = fwd m st.data.dmem o := by
      intro o ho
      rcases ho with rfl | rfl | rfl | rfl
      · exact walk_avoid hm' hwf s5ww rfl (lo := 40) (hi := 48) (by decide) (Nat.le_refl _) (by decide) (by decide)
      · exact walk_avoid hm' hwf s5ww rfl (lo := 80) (hi := 88) (by decide) (Nat.le_refl _) (by decide) (by decide)
      · exact walk_avoid hm' hwf s5ww rfl (lo := 112) (hi := 128) (by decide) (Nat.le_refl _) (by decide) (by decide)
      · exact walk_avoid hm' hwf s5ww rfl (lo := 112) (hi := 128) (by decide) (by decide) (by decide) (by decide)
    refine ⟨hpc', by unfold lenN; omega, hm'.regs .rax _ s5ax, (hm'.regs .r8 _ s5r8).trans e3,
      (hm'.regs .r9 _ s5r9).trans (hL1 16 (by decide)), ⟨hi, hne, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ⟨(av 40 (by simp)).trans hR.rw.w40, (av 80 (by simp)).trans hR.rw.w80, (av 112 (by simp)).trans hR.rw.w112,
          (av 120 (by simp)).trans hR.rw.w120⟩⟩, ?_, blk_keep hpre hb hf fun p h => lw_T hpre h,
      base_keep hpre hB hf (fun p h => h) ((hm'.regs .rsp _ s5sp).trans (eval_ptr rfl 32))
        (kp_reg hm' s5kp .rbp (by simp)) hm'.df (hm'.kept hwf)⟩
    · exact (hw 56 (by decide)).trans (by rw [s556]; exact startS_eval h80 h72 (by omega) hb')
    · exact (hw 88 (by decide)).trans (by rw [s588]; exact hR.rdx)
    · exact (hw 144 (by decide)).trans (by rw [s5144]; exact hL1 32 (by decide))
    · exact (hw 152 (by decide)).trans (by rw [s5152]; exact hL1 8 (by decide))
    · exact (hw 160 (by decide)).trans (by rw [s5160]; exact outS_eval h80 h72 (by omega) hb' (eval_ptr rfl 32) hlo)
    · exact (hw 168 (by decide)).trans (by rw [s5168]; exact hL1 16 (by decide))
    · exact (hw 176 (by decide)).trans (by rw [s5176]; exact e3)
    · exact (hw 184 (by decide)).trans (by rw [s5184]; exact hL1 40 (by decide))
    · exact (hw 224 (by decide)).trans (by rw [s5224]; exact hL1 56 (by decide))
    · exact (hw 256 (by decide)).trans (by rw [s5256]; exact hL1 64 (by decide))
    · exact (hm'.regs .r12 _ s5r12).trans (rowsS_eval h64 (rgW m i 64).isLt)
    · intro x hx w hw'
      rw [walk_out hm' hwf s5ww rfl (by decide) hR.out x hx w hw', Nat.add_zero, ringTo_lo]

end

end

end X86.Pilot.LiftSteps2

namespace X86.Pilot.LiftSteps2b

open X86.Sym X86.Model X86.Code.F.New_call_31 X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1 X86.Pilot.LiftSteps1b X86.Pilot.LiftSteps1c X86.Pilot.LiftSteps1e
  X86.Pilot.LiftSteps2

@[expose] public section

section
variable [XHost]

/-- **A run's start**: the `DIV`, `e_hi`, `&eq_lo[lo]`, the run's length; its element 0. -/
theorem dStepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {h i done : Nat} (st : MachineState)
    (hD : AtD k m h i done st) : Eventually (wstep (Wt m)) (AtJ k m h i done 0) st := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hB := hD.base
  have hb := hD.blk
  have hk := hB.cf.kept
  have hrf := hD.rf
  have hi := hrf.lt
  have hdl := hD.dl
  have hz := hpre.loNZ i hi
  have hsv : startN m h i + done < 2 ^ 64 := sv_lt hpre hi hrf hdl
  have hsl := start_len hrf.ne
  have hq := q_lt (hpre.lenB i hi) hrf.ne hdl
  have hrun := run_pos hz hdl
  have hbl : eqLoN m i < 2 ^ 64 := (rgW m i 16).isLt
  have hrE := hpre.rEnd i hi
  have hlen : lenN m h i < 2 ^ 64 := by omega
  have hmod := Nat.mod_lt (startN m h i + done) (Nat.pos_of_ne_zero hz)
  let E := Env.ofMachine st.data [(G m, 2816)] (fun _ => 0) 0
  have hwf : E.WF := envG hpre hk _ _
  have hm : Match E SM st.data := matchSM hpre hB.rsp _ _
  have hmG := (mapG0 hpre hk).1
  have hL0 : ∀ o, o + 8 ≤ 2816 → (Sym.load 0 o 8).eval E = fwd m st.data.dmem o := fun o ho => ldG rfl hmG ho
  ok_split wD1_0 with s0sp s0ax s0dx s014 s0kp s0mem s0rg
  refine walk_thenW hp wD1 hwf (by walk_ret)
    (allWithin_box wD1 wD1_w (r := 0) (lo := 0) (hi := 2816) rfl (by decide) (covG hpre)) hD.pc hm
      ⟨fun ⟨d1, pc1⟩ ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  simp only [Stop.Ok] at hpc1
  subst hpc1
  obtain ⟨S', hS'⟩ := Option.isSome_iff_exists.mp wD1_some
  have hds := wD1_ds
  rw [hS'] at hds
  simp only [Option.map_some, Option.some.injEq] at hds
  ok_split hds with d_ax d_dx d_14 d_sp d_kp d_mem
  have hdp : (divD .W64 .r9 :: b31.drop 6).IsInfixAt Host.prog (k + 233) :=
    List.IsInfixAt.trans (List.IsInfixAt.trans (show (divD .W64 .r9 :: b31.drop 6).IsInfixAt b31 5 from ⟨[], rfl⟩)
      b31_in_code (List.cons_ne_nil _ _)) hp.1 (List.cons_ne_nil _ _)
  have h9 : d1.regs.get64 .r9 = rgW m i 16 := (kp_reg hm1 s0kp .r9 (by simp)).trans hD.r9
  refine Eventually.bindW (div_okW rfl hdp hwf hm1 hS' ?_ ?_
      (written_none s0mem)) fun st2 ⟨hm2, hpc2⟩ => ?_
  · rw [hm1.getR (show wD1.S0.getR (.low .rdx .W64) = some (.lit 0) from s0dx)]
    rfl
  · rw [get_low, low_W64, h9]
    exact hz
  -- The machine after the `DIV`.
  have hd2 : st2.data.dmem = st.data.dmem := Match.dmem_eq hm2 hwf d_mem
  have hsum : BinOp.apply .add .W64 (st.data.regs.get64 .rax) ((Sym.load 0 56 8).eval E) =
      BitVec.ofNat 64 (startN m h i + done) := by
    rw [hD.rax, hL0 56 (by decide), hrf.w56, addN, Nat.add_comm]
  have hr9 : st.data.regs.get64 .r9 = BitVec.ofNat 64 (eqLoN m i) := hD.r9.trans (toN _)
  have r2ax : st2.data.regs.get64 .rax = BitVec.ofNat 64 ((startN m h i + done) / eqLoN m i) := by
    rw [hm2.regs .rax _ d_ax]
    show BinOp.apply .udiv .W64 (BinOp.apply .add .W64 (st.data.regs.get64 .rax) ((Sym.load 0 56 8).eval E))
      (st.data.regs.get64 .r9) = _
    rw [hsum, hr9, udivN hsv hbl]
  have r2dx : st2.data.regs.get64 .rdx = BitVec.ofNat 64 ((startN m h i + done) % eqLoN m i) := by
    rw [hm2.regs .rdx _ d_dx]
    show BinOp.apply .umod .W64 (BinOp.apply .add .W64 (st.data.regs.get64 .rax) ((Sym.load 0 56 8).eval E))
      (st.data.regs.get64 .r9) = _
    rw [hsum, hr9, umodN hsv hbl]
  have r2_14 : st2.data.regs.get64 .r14 = BitVec.ofNat 64 done := (hm2.regs .r14 _ d_14).trans hD.rax
  have r2_9 : st2.data.regs.get64 .r9 = BitVec.ofNat 64 (eqLoN m i) := (kp_reg hm2 d_kp .r9 (by simp)).trans hr9
  have r2_8 : st2.data.regs.get64 .r8 = BitVec.ofNat 64 (lenN m h i) :=
    (kp_reg hm2 d_kp .r8 (by simp)).trans hD.r8
  have r2sp : rspOf st2.data = G m + BitVec.ofNat 64 32 := (hm2.regs .rsp _ d_sp).trans (eval_ptr rfl 32)
  have hk2 : Kept m.dmem st2.data.dmem := by rw [hd2]; exact hk
  let q := (startN m h i + done) / eqLoN m i
  obtain ⟨hwf2, hm2'⟩ := envD2 hpre hi hq hk2 r2sp (by rw [fwd_dmem hd2]; exact hrf.w144) r2ax
  let E2 := Env.ofMachine st2.data [(G m, 2816), (eqHiP m i + BitVec.ofNat 64 (16 * q), 16)] (fun _ => 0) 0
  have hmG2 := (mapG0 hpre hk2).1
  have hL20 : ∀ o, o + 8 ≤ 2816 → (Sym.load 0 o 8).eval E2 = fwd m st.data.dmem o := fun o ho =>
    (ldG rfl hmG2 ho).trans (fwd_dmem hd2 o)
  have hmem : (eqHiP m i, 16 * eqHiN m i) ∈ varObjs m := vRing hi (by simp)
  have hL21 : ∀ o, o + 8 ≤ 16 → (Sym.load 1 o 8).eval E2 = word m.dmem (eqHiP m i + BitVec.ofNat 64 (16 * q + o)) :=
    fun o ho => ldPart hpre (Nat.le_of_lt hb.lt) (by rw [hd2]; exact hb.frame) hk2 (r := 1) rfl
      (hpre.var _ hmem).1 (hpre.var _ hmem).2 (vSep hpre hmem (by simp [fixedObjs]))
      (vSep hpre hmem (by simp [fixedObjs])) (by omega) ho
  have e13 : r13S.eval E2 = BitVec.ofNat 64 (runN m h i done) :=
    r13S_eval r2_9 r2dx r2_8 r2_14 (Nat.le_of_lt hmod) (Nat.le_of_lt hdl) hbl hlen
  have e184 : (Sym.load 0 184 8).eval E2 = BitVec.ofNat 64 (eqHiN m i) :=
    (hL20 184 (by decide)).trans (hrf.w184.trans (toN _))
  have hrunL : runN m h i done ≤ lenN m h i - done := Nat.min_le_right _ _
  have hrunB : runN m h i done ≤ eqLoN m i - (startN m h i + done) % eqLoN m i := Nat.min_le_left _ _
  have e14 : (Sym.reg .r14).eval E2 = BitVec.ofNat 64 done := r2_14
  have eax : (Sym.reg .rax).eval E2 = BitVec.ofNat 64 q := r2ax
  have edx : (Sym.reg .rdx).eval E2 = BitVec.ofNat 64 ((startN m h i + done) % eqLoN m i) := r2dx
  have edn : dnS.eval E2 = BitVec.ofNat 64 (done + runN m h i done) := by
    show BinOp.apply .add .W64 ((Sym.reg .r14).eval E2) (r13S.eval E2) = _
    rw [e13, e14, addN]
  have fQ : cQ.eval E2 = false := by
    show (!CmpOp.apply .ult .W64 ((Sym.reg .rax).eval E2) ((Sym.load 0 184 8).eval E2)) = false
    rw [eax, e184, ultN (a := q) (b := eqHiN m i) (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hsv) (rgW m i 40).isLt]
    simp only [Bool.not_eq_false', decide_eq_true_eq]
    exact hq
  have fC : cC.eval E2 = false := by
    show CmpOp.apply .addC .W64 ((Sym.reg .r14).eval E2) (r13S.eval E2) = false
    rw [e13, e14, addCN (by omega)]
  have fL : cL.eval E2 = false := gtF edn r2_8 (by omega) hlen (by omega)
  have fB : cB.eval E2 = false := gtF (show (Sym.bin .add .W64 (.reg .rdx) r13S).eval E2 = _ by
    show BinOp.apply .add .W64 ((Sym.reg .rdx).eval E2) (r13S.eval E2) = _
    rw [e13, edx, addN]) r2_9 (by omega) hbl (by omega)
  have fR : cR0.eval E2 = false := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (r13S.eval E2) (r13S.eval E2)) (BitVec.ofNat 64 0) = false
    rw [e13, eqz (show runN m h i done < 2 ^ 64 by omega)]
    simp only [decide_eq_false_iff_not]
    omega
  have hpc2' : st2.pc = Host.addrOf (k + 234) := hpc2
  ok_split wD2_6 with s6sp s6bx s613 s614 s6kp s664 s6192 s6288 s6320 s6ww s6rg
  refine walk_thenW hp wD2 hwf2 (by walk_ret)
    (allWithin_box wD2 wD2_w (r := 0) (lo := 0) (hi := 2816) rfl (by decide) (covG hpre)) hpc2' hm2' ⟨
    fun st' ⟨_, hc, _⟩ => absurd (fQ.symm.trans hc.1) (by decide),
    fun st' ⟨_, hc, _⟩ => absurd (fC.symm.trans hc.1) (by decide),
    fun st' ⟨_, hc, _⟩ => absurd (fL.symm.trans hc.1) (by decide),
    fun st' ⟨_, hc, _⟩ => absurd (fB.symm.trans hc.1) (by decide),
    fun st' ⟨_, hc, _⟩ => absurd (fR.symm.trans hc.2.1) (by decide),
    fun st' ⟨_, hc, _⟩ => absurd (fR.symm.trans hc.2.2.1) (by decide),
    fun st' ⟨_, hc, _⟩ => absurd (fR.symm.trans hc.2.2.1) (by decide),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ ?_, trivial⟩
  -- The run's element 0.
  have hf := walk_lw hm' hwf2 s6ww rfl (by decide)
  rw [hd2] at hf
  have hw : ∀ o, o + 8 ≤ 2816 → fwd m st'.data.dmem o = (loadSym wD2.S6.mem 0 o 8).eval E2 :=
    fun o ho => hm'.word hwf2 (r := 0) (sz := 2816) (by rw [s6rg]; rfl) rfl ho
  have hkeep := walk_keepL hm' hwf2 s6ww rfl (L := rfW) (by decide)
  have hrbp : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    (kp_reg hm' s6kp .rbp (by simp)).trans (kp_reg hm2 d_kp .rbp (by simp))
  have hdf : st'.data.df = st.data.df := hm'.df.trans hm2.df
  have hkk : Kept st.data.dmem st'.data.dmem := by rw [← hd2]; exact hm'.kept hwf2
  have e160 : (Sym.load 0 160 8).eval E2 = G m + BitVec.ofNat 64 (736 + 16 * (loN m h i - 64 * h)) :=
    (hL20 160 (by decide)).trans hrf.w160
  have e152 : (Sym.load 0 152 8).eval E2 = eqLoP m i := (hL20 152 (by decide)).trans hrf.w152
  refine ⟨hpc', ⟨hdl, hrun, hm'.regs .rbx _ s6bx, (hm'.regs .r13 _ s613).trans e13, ?_, ?_, ?_, ?_, ?_⟩,
    rf_keep hrf (fun o ho => (hkeep o ho).trans (fwd_dmem hd2 o))
      ((kp_reg hm' s6kp .r12 (by simp)).trans (kp_reg hm2 d_kp .r12 (by simp))), fun x hx w hw' => ?_,
    blk_keep hpre hb hf fun p h => lw_T hpre h,
    base_keep hpre hB hf (fun p h => h) ((hm'.regs .rsp _ s6sp).trans (eval_ptr rfl 32)) hrbp hdf hkk⟩
  · rw [hm'.regs .r14 _ s614]
    show BinOp.apply .add .W64 ((Sym.load 0 160 8).eval E2) (BinOp.apply .shl .W64 (st2.data.regs.get64 .r14)
      (BitVec.ofNat 64 4)) = _
    rw [e160, r2_14, shl4N]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [offA]
    congr 2
    omega
  · refine (hw 64 (by decide)).trans ?_
    rw [s664]
    exact edn
  · refine (hw 192 (by decide)).trans ?_
    rw [s6192]
    show BinOp.apply .add .W64 ((Sym.load 0 152 8).eval E2) (BinOp.apply .shl .W64 (st2.data.regs.get64 .rdx)
      (BitVec.ofNat 64 4)) = _
    rw [e152, r2dx, shl4N]
    simp only [BinOp.apply, low_W64, ext_W64]
  · exact (hw 288 (by decide)).trans (by rw [s6288]; exact hL21 8 (by decide))
  · exact (hw 320 (by decide)).trans (by rw [s6320, hL21 0 (by decide), Nat.add_zero])
  · rw [walk_out hm' hwf2 s6ww rfl (by decide) (outw_dmem hd2 hD.out) x hx w hw', Nat.add_zero]

end

end

end X86.Pilot.LiftSteps2b
