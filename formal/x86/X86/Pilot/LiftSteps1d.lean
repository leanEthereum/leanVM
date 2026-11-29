module

public import X86.Pilot.LiftSteps1b
public import X86.Pilot.LiftWalksV

/-!
# `stack_open::basis::Terms::lift`'s pool task (`New_call_31`): a vector turn's calls

Vector turn `k` of pattern `p` with `g != 0`: from its head `out`'s chunk copied, `pi`'s chunk and four splats of `g`
staged, `mul_unreduced` (`vStep`: `wV k`, one walk of a decided family by `walk_cases`, its contract through
`CallFrame.step`); back from it, `Acc8::reduce` of the accumulator (`v2Step`: `wV2`).
-/

namespace X86.Pilot.LiftSteps1d

open X86.Sym X86.Model X86.Code.F.New_call_31 X86.Pilot.LiftWalks X86.Pilot.LiftModel X86.Pilot.LiftGeo
  X86.Pilot.LiftLemmas X86.Pilot.LiftSteps1 X86.Pilot.LiftSteps1b

@[expose] public section

theorem cpO_range : ∀ w < 16, 192 ≤ cpO w ∧ cpO w + 8 ≤ 352 := by decide

section
variable [Host]

/-- A frame word kept by a callee writing frame bytes `[a, a + n)`. -/
theorem fwd_call {m : MachineData} (hpre : Pre m) {d d' : DataMem} {a n : Nat}
    (hf : SameOutside d d' (InRange (G m + BitVec.ofNat 64 a) n)) (hb : a + n ≤ 2816) {o : Nat}
    (ho : o + 8 ≤ a ∨ a + n ≤ o) (ho' : o + 8 ≤ 2816) : fwd m d' o = fwd m d o := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have ea := g_add hpre (o := a) (by omega)
  have eo := g_add hpre (o := o) (by omega)
  unfold fwd
  exact keepW hf (by rw [eo]; omega) fun p hp => by
    rw [inRange_iff (by rw [ea]; omega), ea] at hp
    rw [eo]
    omega

/-- A callee's frame bytes `[a, a + n)` from 144 up lie in `LW`. -/
theorem call_lw {m : MachineData} (hpre : Pre m) {a n : Nat} (ha : 144 ≤ a) (hb : a + n ≤ 2816) {p : BitVec 64}
    (h : InRange (G m + BitVec.ofNat 64 a) n p) : LW m p := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have ea := g_add hpre (o := a) (by omega)
  rw [inRange_iff (by rw [ea]; omega), ea] at h
  unfold LW
  omega

/-- `mul_unreduced`'s precondition: `pi`'s chunk at 480, the splats at 608, the accumulator at 1760. -/
theorem mulPre {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (hs : MulUnreduced.selfOf d = G m + BitVec.ofNat 64 480) (hr : MulUnreduced.rhsOf d = G m + BitVec.ofNat 64 608)
    (ho : MulUnreduced.outOf d = G m + BitVec.ofNat 64 1760) (hsp : rspOf d = G m + BitVec.ofNat 64 24) :
    MulUnreduced.Pre d := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have eS := g_add hpre (o := 480) (by decide)
  have eR := g_add hpre (o := 608) (by decide)
  have eO := g_add hpre (o := 1760) (by decide)
  have eK := g_add hpre (o := 24) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs]; exact (mapG hpre hk (by decide)).1
  · rw [hs]; exact (mapG hpre hk (by decide)).2
  · rw [hr]; exact (mapG hpre hk (by decide)).1
  · rw [hr]; exact (mapG hpre hk (by decide)).2
  · rw [ho]; exact (mapG hpre hk (by decide)).1
  · rw [ho]; exact (mapG hpre hk (by decide)).2
  · rw [hsp]; exact (mapG hpre hk (by decide)).1
  · rw [hsp]; exact (mapG hpre hk (by decide)).2
  · rw [hs, eS]; omega
  · rw [hr, eR]; omega
  · rw [ho, eO]; omega
  · rw [hs, hr]; unfold Apart; rw [eS, eR]; omega
  · rw [hs, ho]; unfold Apart; rw [eS, eO]; omega
  · rw [hs, hsp]; unfold Apart; rw [eS, eK]; omega
  · rw [hr, ho]; unfold Apart; rw [eR, eO]; omega
  · rw [hr, hsp]; unfold Apart; rw [eR, eK]; omega
  · rw [ho, hsp]; unfold Apart; rw [eO, eK]; omega

/-- **Vector turn `k`'s `mul_unreduced`**: `pi`'s chunk times `g`, unreduced, at 1760; `out`'s chunk copied. -/
theorem vStep {k : Nat} (hp : Placed code k) (hmu : Spec (Labels.label mulUL) MulUnreduced.Pre MulUnreduced.Post)
    {m : MachineData} (hpre : Pre m) {h p t : Nat} (st : MachineState) (hV : AtV k m h p t st) :
    Eventually (step1 Host.exe) (AtVM k m h p t) st := by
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
    refine walk_cases hp hlf hwf (fun lf' hl => by
      rw [List.mem_singleton] at hl
      subst hl
      rw [hstop]
      rfl) hV.pc hm fun lf' hl st1 ⟨hm1, _, hpc1⟩ => ?_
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
    refine CallFrame.step hcf1 hpc1 hmu hPre (X := InRange (MulUnreduced.outOf st1.data) 256)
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
