module

public import X86.Cfg.SpecWMessageC

/-!
# The pool task of `constraints::message_joined`, every step's writes confined: the pairs

The pilot's `gstep`, `astep`, `dstep`, `fstep` over `wstep (Wt m)`: the walks write the frame (`covF`, the
families by `wG_w`, `wA_w`, `wF_w`).
-/

namespace X86.Pilot.MessageSteps10

open X86.Sym X86.Code.F.New_call_9c1f59df X86.Pilot.MessageWalks X86.Pilot.MessageModel X86.Pilot.MessageSteps
open X86.Pilot.MessageSteps2 X86.Pilot.MessageSteps3 X86.Pilot.MessageSteps5 X86.Pilot.MessageSteps6
open X86.Pilot.MessageSteps7 X86.Pilot.MessageSteps8 X86.Pilot.MessageSteps9

@[expose] public section

section
variable [XHostV]

/-- **A pair's head**: its rows and the spilled sum, then their product at 864. -/
theorem gstepW {k : Nat} (hp : Placed code k) (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt
    MulUnreduced.Post)
    {m : MachineData} (hpre : Pre m) {i t b e g : Nat} (st : MachineState) (hG : G176 k m i t b e g st) :
    Eventually (wstep (Wt m)) (A265 k m i t b e g) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hpg := hG.pg
  have hsb := hpg.sb
  have he := hsb.e3
  have hV := hsb.vb
  have hodd := hpre.odd
  have hg2 := hpg.g2
  have hgw : 2 * g + 3 ≤ wd m := by omega
  obtain ⟨n1, n2, -⟩ := vb_nat hpre hV
  rw [Nat.mul_add_one] at n1 n2
  have hk : Kept m.dmem st.data.dmem := hV.tk.bs.cf.kept
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  have ln := hpre.lo.nw
  have hn := hpre.hi.nw
  have la := ro_apart hpre hpre.lo
  have ha := ro_apart hpre hpre.hi
  have lh := hpre.lh
  have lal := hpre.la
  have hal := hpre.ha
  unfold NoWrap at ln hn
  unfold Apart at la ha lh
  have eL : (loG m b g).toNat = (lowsP m).toNat + 128 * (wd m * b + 2 * g + 1) := toNat_add_ofNat _ _ (by omega)
  have eH : (hiG m b g).toNat = (highsP m).toNat + 128 * (wd m * b + 2 * g + 1) := toNat_add_ofNat _ _ (by omega)
  obtain ⟨hmL, hnL⟩ := part_ok hpre.lo.map hpre.lo.nw hk (b := loG m b g) (n := 256) (by rw [eL]; omega)
    (by rw [eL]; omega)
  obtain ⟨hmH, hnH⟩ := part_ok hpre.hi.map hpre.hi.nw hk (b := hiG m b g) (n := 256) (by rw [eH]; omega)
    (by rw [eH]; omega)
  have a1 : Apart (G m) 2144 (loG m b g) 256 := by unfold Apart; rw [eL]; omega
  have a2 : Apart (G m) 2144 (hiG m b g) 256 := by unfold Apart; rw [eH]; omega
  have a3 : Apart (loG m b g) 256 (hiG m b g) 256 := by unfold Apart; rw [eL, eH]; omega
  let E := Env.ofMachine st.data [(G m, 2144), (loG m b g, 256), (hiG m b g, 256)] (fun w => swG m e b g w)
    (Host.addrOf (k + 265)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, ⟨hmL, hnL⟩, ⟨hmH, hnH⟩, trivial⟩ (by simp [E, a1, a2, a3])
  have hbx : (Sym.reg .rbx).eval E = BitVec.ofNat 64 (64 * (wd m * b) + 64 + 128 * g) := hpg.rbx
  have hal2 : ∀ (P : BitVec 64) (q : Reg64), (Sym.reg q).eval E = P →
      (Sym.bin .add .W64 (.reg q) (.bin .mul .W64 (.reg .rbx) (.lit 2))).eval E =
        P + BitVec.ofNat 64 (128 * (wd m * b + 2 * g + 1)) := fun P q hq => by
    rw [ev_add, ev_mul, hq, hbx, ev_lit, mulN]
    congr 2
    omega
  have hm : Match E (SG e) st.data := by
    have h0 : Match E (init [2144, 256, 256] [(.rsp, .ptr 0 160), (.rcx, .lit e)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hG.rsp.trans (eval_ptr rfl 160).symm, hG.rcx, trivial⟩ trivial trivial
        trivial
    have alo : loA.eval E = E.base 1 + BitVec.ofInt 64 0 := by
      rw [Env.base_eq (b := loG m b g) (n := 256) rfl, loA, hal2 _ .r15 hsb.r15]
      simp [loG]
    have ahi : hiA.eval E = E.base 2 + BitVec.ofInt 64 0 := by
      rw [Env.base_eq (b := hiG m b g) (n := 256) rfl, hiA, hal2 _ .r13 hsb.r13]
      simp [hiG]
    have h1 := ((((h0.withAlias alo).withAlias ahi).withAlign (r := 0) (k := 5)
      (by rw [Env.base_eq (b := G m) (n := 2144) rfl]; omega)).withAlign (r := 1) (k := 5)
      (by rw [Env.base_eq (b := loG m b g) (n := 256) rfl, eL]; omega)).withAlign (r := 2) (k := 5)
      (by rw [Env.base_eq (b := hiG m b g) (n := 256) rfl, eH]; omega)
    have hv : ∀ q < 8, st.data.zmms.get512 (ymmR q) = (accV q).eval E := fun q hq => hG.regs q hq
    have h2 := match_vregs hv (List.range 8) (fun q h => List.mem_range.mp h) _ h1
    rw [SG]
    exact h2
  have hok := gw_ok e he
  unfold gwOk at hok
  rcases hw : wG e with _ | lv
  · rw [hw] at hok
    simp at hok
  rw [hw] at hok
  have hw' : run code jumps [] 176 (SG e) = some lv := hw
  have hret : ∀ lf ∈ lv, lf.stop.RetOk E k := fun lf hlf => by
    have hP := List.all_eq_true.mp hok lf hlf
    rcases lf with ⟨cs, S, stop⟩
    cases stop
    case call l j =>
      have hj : j = 265 := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, reduceCtorEq, false_and, false_or,
          Stop.call.injEq] at hP
        exact hP.1.2
      subst hj
      rfl
    all_goals trivial
  have h12 : (Sym.reg .r12).eval E = BitVec.ofNat 64 (2 * g + 2) := hpg.r12
  have hdi : (Sym.reg .rdi).eval E = BitVec.ofNat 64 (wd m) := hG.rdi.trans (toN _)
  have hwl : wd m < 2 ^ 64 := (widthW m).isLt
  refine walk_casesW hp hw' hwf hret (fun lf hlf => mem_of_allOf (allWithin_box hw' (wG_w e he) (r := 0) (lo := 0) (hi
      := 2144) rfl (by decide) (covF hpre)) hlf) hG.pc hm fun lf hlf st1 ⟨hm1, hc, hpc1⟩ => ?_
  have hP := List.all_eq_true.mp hok lf hlf
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hP
  rcases hP with ⟨-, hz | hz⟩ | ⟨hs, hgk⟩
  · have hx : (Sym.bin .add .W64 (.reg .r12) (.lit 18446744073709551615)).eval E = BitVec.ofNat 64 (2 * g + 1) := by
      rw [ev_add, h12, ev_lit, addN, m1_ev g]
    have := nult_ge hx hdi (by omega) hwl (CondsOk.of_mem hc hz)
    omega
  · have := nult_ge h12 hdi (by omega) hwl (CondsOk.of_mem hc hz)
    omega
  rw [hs] at hpc1
  unfold gOk at hgk
  ok_split hgk with hdi1 hsi1 hdx1 hsp1 hbp1 hk5 hrows hspill hww hrg
  have hreg : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk5 q hq))
  have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
  have hsb1 := sbs_keep hpre hsb hf1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (hm1.regs .rbp _ (beq_iff_eq.mp hbp1)) hm1.df (hm1.kept hwf) ((hreg .r15 (by simp)).trans hsb.r15)
    ((hreg .r13 (by simp)).trans hsb.r13)
  have hw : ∀ o, o + 8 ≤ 2144 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym lf.S.mem 0 o 8).eval E :=
    fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 2144) (by rw [hrg]; rfl) rfl ho
  have hsp : rspOf st1.data = G m + BitVec.ofNat 64 152 := (hm1.regs .rsp _ hsp1).trans (eval_ptr rfl 152)
  have hrow : ∀ r < 2, ∀ l < 8, ∀ hh < 2, word st1.data.dmem (G m + BitVec.ofNat 64 (448 + 128 * r + 16 * l + 8 * hh)) =
      rowW m e b (2 * g + 1 + r) l hh := fun r hr l hl hh hh2 => by
    have hx := List.all_eq_true.mp hrows (2 * l + hh) (List.mem_range.mpr (by omega))
    simp only [Bool.and_eq_true, beq_iff_eq] at hx
    rw [← rowS_ev hpre hsb hgw (vars := fun w => swG m e b g w) (ret := (Host.addrOf (k + 265)).toBitVec) hr hl hh2]
    obtain rfl | rfl : r = 0 ∨ r = 1 := by omega
    · rw [show 448 + 128 * 0 + 16 * l + 8 * hh = 448 + 8 * (2 * l + hh) by omega, hw _ (by omega), hx.1,
        show 8 * (2 * l + hh) = 128 * 0 + 16 * l + 8 * hh by omega]
      rfl
    · rw [show 448 + 128 * 1 + 16 * l + 8 * hh = 576 + 8 * (2 * l + hh) by omega, hw _ (by omega), hx.2,
        show 128 + 8 * (2 * l + hh) = 128 * 1 + 16 * l + 8 * hh by omega]
      rfl
  refine mulcallW hmul hpre hsb1.vb.tk.bs hsp (os := 448) (orh := 576) ((hm1.regs .rsi _ hsi1).trans (eval_ptr rfl 448))
    ((hm1.regs .rdx _ hdx1).trans (eval_ptr rfl 576)) ((hm1.regs .rdi _ hdi1).trans (eval_ptr rfl 864)) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hpc1
    fun st2 hpc2 hsp2 hprod hf2 hsv2 hcs => ?_
  have hc2 : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st2.data.regs.get64 q = st.data.regs.get64 q := fun q hq => by
    have hq' : q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with h | h | h | h | h <;> simp [h]
    exact (hcs q hq').trans (hreg q hq)
  refine ⟨hpc2, ⟨sbs_keep hpre hsb1 hf2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (hcs .rbp (by simp)) hsv2.2.2 hsv2.2.1 ((hc2 .r15 (by simp)).trans hsb.r15) ((hc2 .r13 (by simp)).trans hsb.r13),
      hpg.g2, hpg.all, ?_, ?_, (hc2 .r12 (by simp)).trans hpg.r12, (hc2 .r14 (by simp)).trans hpg.r14,
      (hc2 .rbx (by simp)).trans hpg.rbx⟩, hsp2, fun q hq j hj => ?_, fun w hw' => ?_⟩
  · rw [word_keepL (by omega) hf2 (by decide) (by decide), word_keepL (by omega) hf1 (by decide) (by decide)]
    exact hpg.w256
  · rw [word_keepL (by omega) hf2 (by decide) (by decide), word_keepL (by omega) hf1 (by decide) (by decide)]
    exact hpg.w376
  · obtain ⟨s0, s1, s2, s3⟩ := spill_le q hq
    have hx := List.all_eq_true.mp (List.all_eq_true.mp hspill q (List.mem_range.mpr hq)) j (List.mem_range.mpr hj)
    have hav : avoidL [spillO q + 8 * j] [(864, 1120)] = true := by
      simp only [avoidL, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]
      omega
    rw [word_keepL (by omega) hf2 hav (by omega), hw _ (by omega), beq_iff_eq.mp hx]
    rfl
  · have h := hprod (eOfW w) (by unfold eOfW; omega) (w / 4 % 2) (by omega) (w % 2) (by omega)
    rw [show 864 + (64 * (eOfW w / 2) + 32 * (w / 4 % 2) + 16 * (eOfW w % 2) + 8 * (w % 2)) = 864 + 8 * w by
      unfold eOfW; omega] at h
    rw [h]
    have hA : ∀ hh < 2, MulUnreduced.aW st1.data (eOfW w) hh = rowW m e b (2 * g + 1) (eOfW w) hh := fun hh hh2 => by
      unfold MulUnreduced.aW
      rw [show MulUnreduced.selfOf st1.data = G m + BitVec.ofNat 64 448 from
          (hm1.regs .rsi _ hsi1).trans (eval_ptr rfl 448), BitVec.add_assoc, ← BitVec.ofNat_add,
        show 448 + (16 * eOfW w + 8 * hh) = 448 + 128 * 0 + 16 * eOfW w + 8 * hh by omega,
        hrow 0 (by decide) _ (by unfold eOfW; omega) hh hh2]
    have hB : ∀ hh < 2, MulUnreduced.bW st1.data (eOfW w) hh = rowW m e b (2 * g + 2) (eOfW w) hh := fun hh hh2 => by
      unfold MulUnreduced.bW
      rw [show MulUnreduced.rhsOf st1.data = G m + BitVec.ofNat 64 576 from
          (hm1.regs .rdx _ hdx1).trans (eval_ptr rfl 576), BitVec.add_assoc, ← BitVec.ofNat_add,
        show 576 + (16 * eOfW w + 8 * hh) = 448 + 128 * 1 + 16 * eOfW w + 8 * hh by omega,
        hrow 1 (by decide) _ (by unfold eOfW; omega) hh hh2]
    rw [hA 0 (by decide), hA 1 (by decide), hB 0 (by decide), hB 1 (by decide)]
    rfl

end

end

end X86.Pilot.MessageSteps10

namespace X86.Pilot.MessageSteps11

open X86.Sym X86.Code.F.New_call_9c1f59df X86.Pilot.MessageWalks X86.Pilot.MessageModel X86.Pilot.MessageSteps
open X86.Pilot.MessageSteps2 X86.Pilot.MessageSteps3 X86.Pilot.MessageSteps5 X86.Pilot.MessageSteps6
open X86.Pilot.MessageSteps7 X86.Pilot.MessageSteps8 X86.Pilot.MessageSteps9

@[expose] public section

section
variable [XHostV]

/-- **Past a pair's product**: the next pair's head, or after the last pair `reduce` of the sum. -/
theorem astepW {k : Nat} (hp : Placed code k) (hred : SpecW (Labels.label redL) AccReduce.Pre AccReduce.Wt
    AccReduce.Post)
    {m : MachineData} (hpre : Pre m) {i t b e g : Nat} (st : MachineState) (hA : A265 k m i t b e g st) :
    Eventually (wstep (Wt m)) (fun st' => G176 k m i t b e (g + 1) st' ∨ R349 k m i t b e st') st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hpg := hA.pg
  have hsb := hpg.sb
  have he := hsb.e3
  have hV := hsb.vb
  have hg2 := hpg.g2
  obtain ⟨hmG, hnG⟩ := mapG hpre hV.tk.bs.cf.kept
  obtain ⟨hwf, -, -, eL, eH⟩ := rr_wf hpre hV (fun _ => 0) (Host.addrOf (k + 349)).toBitVec
  let E := Env.ofMachine st.data (RR m b) (fun _ => 0) (Host.addrOf (k + 349)).toBitVec
  have la := hpre.la
  have ha := hpre.ha
  have hm : Match E (SAp e) st.data := by
    have h0 : Match E (init [2144, 128, 128] [(.rsp, .ptr 0 160)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 160).symm, trivial⟩ trivial trivial trivial
    have alo := alias_ld (r0 := 0) (r := 1) (vars := fun _ => 0) (ret := (Host.addrOf (k + 349)).toBitVec)
      (R := RR m b) (o := 224) rfl hmG (by decide) rfl
      (hsb.vw (224, lowsP m + BitVec.ofNat 64 (128 * (wd m * b))) (by simp [vbW]))
    have ahi := alias_ld (r0 := 0) (r := 2) (vars := fun _ => 0) (ret := (Host.addrOf (k + 349)).toBitVec)
      (R := RR m b) (o := 232) rfl hmG (by decide) rfl
      (hsb.vw (232, highsP m + BitVec.ofNat 64 (128 * (wd m * b))) (by simp [vbW]))
    have h1 := ((((h0.withAlias alo).withAlias ahi).withAlign (r := 0) (k := 5)
      (by rw [Env.base_eq (b := G m) (n := 2144) rfl]; omega)).withAlign (r := 1) (k := 5)
      (by rw [Env.base_eq (b := lo0 m b) (n := 128) rfl, eL]; omega)).withAlign (r := 2) (k := 5)
      (by rw [Env.base_eq (b := hi0 m b) (n := 128) rfl, eH]; omega)
    refine h1.withKnownWords fun w hw => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨rfl, G m, 2144, rfl, (frame_part hmG hnG (Kept.refl _) (o := 376) (n := 8) (by decide) (by decide)).1,
        hpg.w376⟩
    · exact ⟨rfl, G m, 2144, rfl, (frame_part hmG hnG (Kept.refl _) (o := 256) (n := 8) (by decide) (by decide)).1,
        hpg.w256⟩
  have hld : ∀ o, o + 8 ≤ 2144 → (Sym.load 0 o 8).eval E = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have hxS : ∀ q < 8, ∀ j < 4, (xS q j).eval E = swG m e b (g + 1) (4 * q + j) := fun q hq j hj => by
    obtain ⟨-, s1, s2, -⟩ := spill_le q hq
    rw [xS, ev_xor, hld (spillO q + 8 * j) (by omega), hld (864 + 32 * q + 8 * j) (by omega),
      hA.spill q hq j hj,
      show 864 + 32 * q + 8 * j = 864 + 8 * (4 * q + j) by omega, hA.prod _ (by omega)]
    rfl
  have hok := aw_ok e he
  unfold awOk at hok
  rcases hw : wA e with _ | lv
  · rw [hw] at hok
    simp at hok
  rw [hw] at hok
  have hw' : run code jumps [176] 265 (SAp e) = some lv := hw
  have hret : ∀ lf ∈ lv, lf.stop.RetOk E k := fun lf hlf => by
    have hP := List.all_eq_true.mp hok lf hlf
    rcases lf with ⟨cs, S, stop⟩
    cases stop
    case call l j =>
      have hj : j = 349 := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, reduceCtorEq, false_and, false_or, or_false,
          Stop.call.injEq] at hP
        exact hP.1.1.2
      subst hj
      rfl
    all_goals trivial
  have hwl : wd m / 2 - g < 2 ^ 64 := by have := (widthW m).isLt; unfold wd at *; omega
  have hcA : cA.eval E = !decide (wd m / 2 - g - 1 = 0) := by
    have hx : (Sym.bin .sub .W64 (.reg .r14) (.lit 1)).eval E = BitVec.ofNat 64 (wd m / 2 - g - 1) := by
      rw [ev_sub, show (Sym.reg .r14).eval E = _ from hpg.r14, ev_lit, sub1 (by omega) hwl]
    show (!(SBool.cmp .eq .W64 (.bin .sub .W64 (.reg .r14) (.lit 1)) (.lit 0)).eval E) = _
    rw [eq0_ev hx (by omega)]
  have hdi : (Sym.load 0 192 8).eval E = widthW m := (hld 192 (by decide)).trans (hV.wk (192, widthW m) (by simp [wkW]))
  refine walk_casesW hp hw' hwf hret (fun lf hlf => mem_of_allOf (allWithin_box hw' (wA_w e he) (r := 0) (lo := 0) (hi
      := 2144) rfl (by decide) (covF hpre)) hlf) hA.pc hm fun lf hlf st1 ⟨hm1, hc, hpc1⟩ => ?_
  have hP := List.all_eq_true.mp hok lf hlf
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at hP
  rcases hP with (⟨-, hz⟩ | ⟨⟨hs, hr⟩, hz⟩) | ⟨⟨hs, hh⟩, hz⟩
  · -- `width = 0`, which an odd width is not
    have h := CondsOk.of_mem hc hz
    have hx : (Sym.bin .and .W64 (.load 0 192 8) (.load 0 192 8)).eval E = BitVec.ofNat 64 (wd m) := by
      show BinOp.apply .and .W64 _ _ = _
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
      exact hdi.trans (toN _)
    rw [show zWA = SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 192 8) (.load 0 192 8)) (.lit 0) from rfl,
      eq0_ev hx (widthW m).isLt] at h
    have := hpre.odd
    simp only [decide_eq_true_eq] at h
    omega
  · -- the last pair: `reduce`
    rw [hs] at hpc1
    have hlast : g + 1 = wd m / 2 := by
      have := CondsOk.of_mem hc hz
      rw [hcA] at this
      simp only [Bool.not_eq_false', decide_eq_true_eq] at this
      omega
    refine X86.Eventually.monoW (redcallW hred hpre hsb hwf hm1 hr hpc1 fun w hw => ?_) fun _ h => .inr h
    show (xS (w / 4) (w % 4)).eval E = _
    rw [hxS _ (by omega) _ (by omega), show 4 * (w / 4) + w % 4 = w by omega, hpg.all, ← hlast]
    rfl
  · -- the next pair's head
    rw [hs] at hpc1
    have hmore : g + 1 < wd m / 2 := by
      have := CondsOk.of_mem hc hz
      rw [hcA] at this
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
      omega
    unfold aHeadOk at hh
    ok_split hh with hbx hcx hdi1 h12 h14 hk2 hsp hbp hv hmem hrg
    have hd : st1.data.dmem = st.data.dmem := Match.dmem_eq hm1 hwf hmem
    have hreg : ∀ q ∈ [Reg64.r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
      hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk2 q hq))
    have hsb1 : SBs m i t b e st1.data := by
      refine sbs_keep (lim := []) hpre hsb (fun p _ => by rw [hd]) rfl rfl rfl rfl rfl rfl
        (hm1.regs .rbp _ (beq_iff_eq.mp hbp)) hm1.df (hm1.kept hwf) ((hreg .r15 (by simp)).trans hsb.r15)
        ((hreg .r13 (by simp)).trans hsb.r13)
    refine .done _ (.inl ⟨hpc1, ⟨hsb1, hmore, hpg.all, by rw [hd]; exact hpg.w256, by rw [hd]; exact hpg.w376,
      ?_, ?_, ?_⟩, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 160), hm1.regs .rcx _ hcx,
      (hm1.regs .rdi _ hdi1).trans hdi, fun q hq => ?_⟩)
    · rw [hm1.regs .r12 _ h12, ev_add, ev_lit, show (Sym.reg .r12).eval E = _ from hpg.r12, addN,
        show 2 + (2 * g + 2) = 2 * (g + 1) + 2 by omega]
    · rw [hm1.regs .r14 _ h14, ev_sub, show (Sym.reg .r14).eval E = _ from hpg.r14, ev_lit, sub1 (by omega) hwl,
        Nat.sub_sub]
    · rw [hm1.regs .rbx _ hbx, ev_sub, show (Sym.reg .rbx).eval E = _ from hpg.rbx, ev_lit, add128,
        show 64 * (wd m * b) + 64 + 128 * g + 128 = 64 * (wd m * b) + 64 + 128 * (g + 1) by omega]
    · rw [hm1.vregs _ _ (beq_iff_eq.mp (List.all_eq_true.mp hv q (List.mem_range.mpr hq)))]
      show ((Sym.eval E (xS q 3) ++ Sym.eval E (xS q 2)) ++
        (Sym.eval E (xS q 1) ++ Sym.eval E (xS q 0))).zeroExtend 512 = _
      rw [hxS q hq 0 (by decide), hxS q hq 1 (by decide), hxS q hq 2 (by decide), hxS q hq 3 (by decide)]
      rfl

end

end

end X86.Pilot.MessageSteps11

namespace X86.Pilot.MessageSteps12

open X86.Sym X86.Code.F.New_call_9c1f59df X86.Pilot.MessageWalks X86.Pilot.MessageModel X86.Pilot.MessageSteps
open X86.Pilot.MessageSteps2 X86.Pilot.MessageSteps3 X86.Pilot.MessageSteps5 X86.Pilot.MessageSteps6
open X86.Pilot.MessageSteps7 X86.Pilot.MessageSteps9

@[expose] public section

section
variable [XHostV]

/-- **Back from `reduce`**: `sum.reduce() + linear` times `eq`'s values, unreduced, at 864. -/
theorem dstepW {k : Nat} (hp : Placed code k) (hmul : SpecW (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Wt
    MulUnreduced.Post)
    {m : MachineData} (hpre : Pre m) {i t b e : Nat} (st : MachineState) (hR : R349 k m i t b e st) :
    Eventually (wstep (Wt m)) (D366 k m i t b e) st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hpr := hR.pr
  have hsb := hpr.sb
  obtain ⟨hwf, hm⟩ := envF hpre hsb.vb.tk.bs.cf.kept hR.rsp (Host.addrOf (k + 366)).toBitVec
  obtain ⟨hmG, hnG⟩ := mapG hpre hsb.vb.tk.bs.cf.kept
  have hld : ∀ o, o + 8 ≤ 2144 → (Sym.load 0 o 8).eval (Env.ofMachine st.data [(G m, 2144)] (fun _ => 0)
      (Host.addrOf (k + 366)).toBitVec) = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  ok_split wD_0 with hdi hsi hdx hsp hbp hk5 hx16 hww hrg
  refine walk_thenW hp wD hwf (by walk_ret)
    (allWithin_box wD wD_w (r := 0) (lo := 0) (hi := 2144) rfl (by decide) (covF hpre)) hR.pc hm ⟨fun st1 ⟨hm1, _,
        hpc1⟩ => ?_, trivial⟩
  have hreg : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15], st1.data.regs.get64 q = st.data.regs.get64 q :=
    fun q hq => hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk5 q hq))
  have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
  have hsb1 := sbs_keep hpre hsb hf1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (hm1.regs .rbp _ (beq_iff_eq.mp hbp)) hm1.df (hm1.kept hwf) ((hreg .r15 (by simp)).trans hsb.r15)
    ((hreg .r13 (by simp)).trans hsb.r13)
  have hw : ∀ o, o + 8 ≤ 2144 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wD.S0.mem 0 o 8).eval
      (Env.ofMachine st.data [(G m, 2144)] (fun _ => 0) (Host.addrOf (k + 366)).toBitVec) :=
    fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 2144) (by rw [hrg]; rfl) rfl ho
  have hsp1 : rspOf st1.data = G m + BitVec.ofNat 64 152 := (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 152)
  have hxw : ∀ el < 8, ∀ h < 2, word st1.data.dmem (G m + BitVec.ofNat 64 (448 + 16 * el + 8 * h)) =
      xW m e b el h := fun el hel h hh => by
    have hx := beq_iff_eq.mp (List.all_eq_true.mp hx16 (2 * el + h) (List.mem_range.mpr (by omega)))
    rw [show 448 + 16 * el + 8 * h = 448 + 8 * (2 * el + h) by omega, hw _ (by omega), hx, ev_xor,
      hld (704 + 8 * (2 * el + h)) (by omega), hld (576 + 8 * (2 * el + h)) (by omega),
      show 704 + 8 * (2 * el + h) = 704 + 16 * el + 8 * h by omega,
      show 576 + 8 * (2 * el + h) = 576 + 16 * el + 8 * h by omega, hR.lin el hel h hh, hR.red el hel h hh, xW,
      BitVec.xor_comm]
  refine mulcallW hmul hpre hsb1.vb.tk.bs hsp1 (os := 448) (orh := 1216) ((hm1.regs .rsi _ hsi).trans (eval_ptr rfl
      448))
    ((hm1.regs .rdx _ hdx).trans (eval_ptr rfl 1216)) ((hm1.regs .rdi _ hdi).trans hR.r14) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hpc1 fun st2 hpc2 hsp2 hprod hf2 hsv2 hcs => ?_
  have hc2 : ∀ q ∈ [Reg64.rbx, .r12, .r13, .r15], st2.data.regs.get64 q = st.data.regs.get64 q := fun q hq => by
    have hq' : q ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with h | h | h | h <;> simp [h]
    have hq'' : q ∈ [Reg64.rbx, .r12, .r13, .r14, .r15] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq ⊢
      rcases hq with h | h | h | h <;> simp [h]
    exact (hcs q hq').trans (hreg q hq'')
  refine ⟨hpc2, ⟨sbs_keep hpre hsb1 hf2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (hcs .rbp (by simp)) hsv2.2.2 hsv2.2.1 ((hc2 .r15 (by simp)).trans hsb.r15) ((hc2 .r13 (by simp)).trans hsb.r13),
      (hc2 .rbx (by simp)).trans hpr.rbx, (hc2 .r12 (by simp)).trans hpr.r12, ?_⟩, hsp2, fun w hw' => ?_⟩
  · rw [word_keepL (by omega) hf2 (by decide) (by decide), word_keepL (by omega) hf1 (by decide) (by decide)]
    exact hpr.w832
  · have h := hprod (eOfW w) (by unfold eOfW; omega) (w / 4 % 2) (by omega) (w % 2) (by omega)
    rw [show 864 + (64 * (eOfW w / 2) + 32 * (w / 4 % 2) + 16 * (eOfW w % 2) + 8 * (w % 2)) = 864 + 8 * w by
      unfold eOfW; omega] at h
    rw [h]
    have hA : ∀ hh < 2, MulUnreduced.aW st1.data (eOfW w) hh = xW m e b (eOfW w) hh := fun hh hh2 => by
      unfold MulUnreduced.aW
      rw [show MulUnreduced.selfOf st1.data = G m + BitVec.ofNat 64 448 from
          (hm1.regs .rsi _ hsi).trans (eval_ptr rfl 448), BitVec.add_assoc, ← BitVec.ofNat_add,
        show 448 + (16 * eOfW w + 8 * hh) = 448 + 16 * eOfW w + 8 * hh by omega,
        hxw _ (by unfold eOfW; omega) hh hh2]
    have hB : ∀ hh < 2, MulUnreduced.bW st1.data (eOfW w) hh = eqW m b (eOfW w) hh := fun hh hh2 => by
      unfold MulUnreduced.bW
      rw [show MulUnreduced.rhsOf st1.data = G m + BitVec.ofNat 64 1216 from
          (hm1.regs .rdx _ hdx).trans (eval_ptr rfl 1216), BitVec.add_assoc, ← BitVec.ofNat_add,
        show 1216 + (16 * eOfW w + 8 * hh) = 1216 + 16 * eOfW w + 8 * hh by omega,
        hsb1.eq _ (by unfold eOfW; omega) hh hh2]
    rw [hA 0 (by decide), hA 1 (by decide), hB 0 (by decide), hB 1 (by decide)]
    rfl

end

end

end X86.Pilot.MessageSteps12

namespace X86.Pilot.MessageSteps13

open X86.Sym X86.Code.F.New_call_9c1f59df X86.Pilot.MessageWalks X86.Pilot.MessageModel X86.Pilot.MessageSteps
open X86.Pilot.MessageSteps2 X86.Pilot.MessageSteps3 X86.Pilot.MessageSteps5 X86.Pilot.MessageSteps6
open X86.Pilot.MessageSteps7

@[expose] public section

section
variable [XHostV]

/-- **Back from the second product**: the term into accumulator `e`; the next sum, the next vector or past the task's
vectors. -/
theorem fstepW {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i t b e : Nat} (st : MachineState)
    (hD : D366 k m i t b e st) :
    Eventually (wstep (Wt m)) (fun st' => E147 k m i t b (e + 1) st' ∨ B90 k m i t (b + 1) st' ∨ S402 k m i t st')
      st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hpr := hD.pr
  have hsb := hpr.sb
  have he := hsb.e3
  have hV := hsb.vb
  have hb1 := hV.b1
  obtain ⟨hmG, hnG⟩ := mapG hpre hV.tk.bs.cf.kept
  let E := Env.ofMachine st.data [(G m, 2144)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hmG, hnG⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E (SFe e) st.data := by
    have h0 : Match E (init [2144] [(.rsp, .ptr 0 160), (.rbx, .lit (256 * e)), (.r12, .lit (e + 1))]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hD.rsp.trans (eval_ptr rfl 160).symm, hpr.rbx, hpr.r12, trivial⟩ trivial
        trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2144) rfl]; omega)).withKnownWords
      fun w hw => ?_
    simp only [List.mem_singleton] at hw
    subst hw
    exact ⟨rfl, G m, 2144, rfl, (frame_part hmG hnG (Kept.refl _) (o := 832) (n := 8) (by decide) (by decide)).1,
      hpr.w832⟩
  have hld : ∀ o, o + 8 ≤ 2144 → (Sym.load 0 o 8).eval E = word st.data.dmem (G m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq (r := 0) rfl hmG ho
  have hdi : (Sym.load 0 192 8).eval E = widthW m := (hld 192 (by decide)).trans (hV.wk (192, widthW m) (by simp [wkW]))
  have hok := fw_ok e he
  unfold fwOk at hok
  rcases hw : wF e with _ | lv
  · rw [hw] at hok
    simp at hok
  rw [hw] at hok
  have hw' : run code jumps [147, 90, 402] 366 (SFe e) = some lv := hw
  have hret : ∀ lf ∈ lv, lf.stop.RetOk E k := fun lf hlf => by
    have hP := List.all_eq_true.mp hok lf hlf
    rcases lf with ⟨cs, S, stop⟩
    cases stop
    case call l j =>
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, reduceCtorEq, and_false, false_and, or_self] at hP
    all_goals trivial
  -- what both kinds of leaves share: the term into accumulator `e`
  have hcommon : ∀ (S : SState) (st1 : MachineState) (lim : List (Nat × Nat)), Match E S st1.data →
      writesWithin S (lim.map fun q => (0, q.1, q.2)) = true → S.regions = [2144] → accOk e S = true →
      (∀ q ∈ lim, q.2 ≤ 1344 ∨ (q.1 = 1344 + 256 * e ∧ q.2 = 1600 + 256 * e)) →
      ∀ n' : Nat → Nat, n' e = b - bS m t + 1 → (∀ e' < 3, e' ≠ e → n' e' = b - bS m t + if e' < e then 1 else 0) →
      SameOutside st.data.dmem st1.data.dmem (FrL m lim) ∧
        AccAt m t n' st1.data.dmem := by
    intro S st1 lim hm1 hww hrg hacc hdis n' hn' hoth
    have hf1 := frL_walk hm1 hwf hww (m := m) rfl (by simp)
    rw [map_pairs] at hf1
    have hf1' : SameOutside st.data.dmem st1.data.dmem (FrL m lim) := hf1
    refine ⟨hf1', acc_next hsb.acc he hb1 (by simp) hn' hoth (fun e' he' hne o ho => ?_)
      (fun w hw => ?_) hD.prod⟩
    · refine hf1'.word fun j hj ⟨q, hq, h1, h2⟩ => ?_
      have := hdis q hq
      rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)] at h1 h2
      omega
    · rw [hm1.word hwf (r := 0) (o := 1344 + 256 * e + 8 * w) (sz := 2144) (by rw [hrg]; rfl) rfl (by omega),
        beq_iff_eq.mp (List.all_eq_true.mp hacc w (List.mem_range.mpr hw)), ev_xor, hld _ (by omega),
        hld (1344 + 256 * e + 8 * w) (by omega)]
  refine walk_casesW hp hw' hwf hret (fun lf hlf => mem_of_allOf (allWithin_box hw' (wF_w e he) (r := 0) (lo := 0) (hi
      := 2144) rfl (by decide) (covF hpre)) hlf) hD.pc hm fun lf hlf st1 ⟨hm1, hc, hpc1⟩ => ?_
  have hP := List.all_eq_true.mp hok lf hlf
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, decide_eq_true_eq] at hP
  have h368 : (Sym.load 0 368 8).eval E = BitVec.ofNat 64 (b + 1) :=
    (hld 368 (by decide)).trans (hsb.vw (368, BitVec.ofNat 64 (b + 1)) (by simp [vbW]))
  have h360 : (Sym.load 0 360 8).eval E = BitVec.ofNat 64 (bE m t) :=
    (hld 360 (by decide)).trans (hV.tw (360, BitVec.ofNat 64 (bE m t)) (by simp [tkW]))
  have hbE : bE m t < 2 ^ 64 := by
    have := (vecW m).isLt
    exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) this
  have hb2 := hV.b2
  rcases hP with ⟨⟨he2, hs⟩, hh⟩ | ⟨⟨rfl, hh⟩, hx⟩
  · -- the next sum
    rw [hs] at hpc1
    unfold fNext at hh
    ok_split hh with hbx hcx hdi1 hrk hsp hbp h256 hacc hww hrg
    have hreg : ∀ q ∈ [Reg64.r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
      hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hrk q hq))
    obtain ⟨hf0, hacc'⟩ := hcommon lf.S st1 [(256, 264), (1344 + 256 * e, 1600 + 256 * e)] hm1 hww hrg hacc
      (by
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact .inl (by decide)
        · exact .inr ⟨rfl, rfl⟩)
      (fun e' => b - bS m t + if e' < e + 1 then 1 else 0) (by simp) (fun e' he' hne => by
        have : (e' < e + 1) ↔ (e' < e) := by omega
        simp only [this])
    have hf : SameOutside st.data.dmem st1.data.dmem (FrL m [(256, 264), (1344, 2112)]) := hf0.mono fun p hp =>
      frL_sub (fun q hq => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact ⟨(256, 264), by simp, Nat.le_refl _, Nat.le_refl _⟩
        · exact ⟨(1344, 2112), by simp, by simp, by simp; omega⟩) hp
    have hk := hm1.kept hwf
    refine .done _ (.inl ⟨hpc1, ⟨vb_keep hpre hV hf (by decide) (by decide) (hm1.regs .rbp _ (beq_iff_eq.mp hbp))
        hm1.df hk, by omega, words_keepL (by omega) hsb.vw hf
        (by rw [show (vbW m b).map Prod.fst = [368, 224, 232] from rfl]; decide) (by simp [vbW]),
        eq_keep (by omega) hsb.eq hf (by decide), ends_keep (by omega) hsb.ends hf (by decide),
        (hreg .r15 (by simp)).trans hsb.r15, (hreg .r13 (by simp)).trans hsb.r13, hacc'⟩,
      (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 160), hm1.regs .rcx _ hcx, (hm1.regs .rdi _ hdi1).trans hdi, ?_⟩)
    rw [hm1.word hwf (r := 0) (o := 256) (sz := 2144) (by rw [hrg]; rfl) rfl (by decide), h256]
    rfl
  · -- past the third sum
    unfold fEnd at hh
    ok_split hh with hdi1 hcx hrk hsp hbp h240 h256 hacc hww hrg
    have hreg : ∀ q ∈ [Reg64.r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
      hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hrk q hq))
    obtain ⟨hf, hacc'⟩ := hcommon lf.S st1 [(240, 248), (256, 264), (1856, 2112)] hm1 hww hrg hacc
      (by
        intro q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl
        · exact .inl (by decide)
        · exact .inl (by decide)
        · exact .inr ⟨rfl, rfl⟩)
      (fun _ => b + 1 - bS m t) (by show b + 1 - bS m t = b - bS m t + 1; omega) (fun e' he' hne => by
        simp only [show e' < 2 by omega, ↓reduceIte]
        omega)
    have hk := hm1.kept hwf
    have hK1 := tkb_keep hpre hV.tk hf (by decide) (by decide) (hm1.regs .rbp _ (beq_iff_eq.mp hbp)) hm1.df hk
    have htw := words_keepL (by omega) hV.tw hf
      (by rw [show (tkW m t).map Prod.fst = [208, 336, 360] from rfl]; decide) (by simp [tkW])
    rcases hx with ⟨hs, hz⟩ | ⟨hs, hz⟩
    · -- the next vector
      rw [hs] at hpc1
      have hlt : b + 1 < bE m t := by
        have h := CondsOk.of_mem hc hz
        exact ult_lt h368 h360 (by omega) hbE h
      refine .done _ (.inr (.inl ⟨hpc1, ⟨hK1, by omega, hlt, htw, words_keepL (by omega) hV.wk hf
          (by rw [show (wkW m).map Prod.fst = [192, 344, 248, 352, 216] from rfl]; decide) (by simp [wkW]),
          fun p hp => ?_⟩, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 160),
        (hm1.regs .rcx _ hcx).trans h368, (hm1.regs .rdi _ hdi1).trans hdi, hacc'⟩))
      simp only [w240, List.mem_singleton] at hp
      subst hp
      rw [hm1.word hwf (r := 0) (o := 240) (sz := 2144) (by rw [hrg]; rfl) rfl (by decide), h240, ev_add,
        hld 344 (by decide), hld 240 (by decide), hV.wk (344, BitVec.ofNat 64 (64 * wd m)) (by simp [wkW]),
        hV.r240 _ (List.mem_singleton_self _), addN]
      congr 1
      rw [Nat.mul_add_one]
      omega
    · -- past the task's vectors
      rw [hs] at hpc1
      have hge : bE m t ≤ b + 1 := by
        have h := CondsOk.of_mem hc hz
        simp only [cF, SBool.eval, CmpOp.apply, low_W64, h368, h360, BitVec.ult, ofN_lt hbE,
          ofN_lt (show b + 1 < 2 ^ 64 by omega), decide_eq_false_iff_not, Nat.not_lt] at h
        exact h
      have hbe : bE m t = b + 1 := by omega
      refine .done _ (.inr (.inr ⟨hpc1, hK1, (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 160), htw, ?_⟩))
      rw [hbe]
      exact hacc'

end

end

end X86.Pilot.MessageSteps13
