module

public import X86.Pilot.MessageSteps9

/-!
# The pool task of `constraints::message_joined`: from a pair's head to its product

The walk of pair `g` of sum `e` (one of a decided family): its row tests pass (`2 g + 2 < width`), its rows go to 448
and 576, the sum in the registers to the spill slots, then `mul_unreduced` (`gstep`).
-/

namespace X86.Pilot.MessageSteps10

open X86.Sym X86.Code.F.New_call_14 X86.Pilot.MessageWalks X86.Pilot.MessageModel X86.Pilot.MessageSteps
open X86.Pilot.MessageSteps2 X86.Pilot.MessageSteps3 X86.Pilot.MessageSteps5 X86.Pilot.MessageSteps6
open X86.Pilot.MessageSteps7 X86.Pilot.MessageSteps8 X86.Pilot.MessageSteps9

@[expose] public section

/-- Pair `g`'s two rows in `lows` and in `highs`. -/
def loG (m : MachineData) (b g : Nat) : BitVec 64 := lowsP m + BitVec.ofNat 64 (128 * (wd m * b + 2 * g + 1))
def hiG (m : MachineData) (b g : Nat) : BitVec 64 := highsP m + BitVec.ofNat 64 (128 * (wd m * b + 2 * g + 1))

theorem m1_ev (g : Nat) :
    BitVec.ofNat 64 (2 * g + 2 + 18446744073709551615) = BitVec.ofNat 64 (2 * g + 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

section
variable [Host]

/-- **A pair's head**: its rows and the spilled sum, then their product at 864. -/
theorem gstep {k : Nat} (hp : Placed code k) (hmul : Spec (Labels.label mulL) MulUnreduced.Pre MulUnreduced.Post)
    {m : MachineData} (hpre : Pre m) {i t b e g : Nat} (st : MachineState) (hG : G176 k m i t b e g st) :
    Eventually (step1 Host.exe) (A265 k m i t b e g) st := by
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
  refine walk_cases hp hw' hwf hret hG.pc hm fun lf hlf st1 ⟨hm1, hc, hpc1⟩ => ?_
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
  refine mulcall hmul hpre hsb1.vb.tk.bs hsp (os := 448) (orh := 576) ((hm1.regs .rsi _ hsi1).trans (eval_ptr rfl 448))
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
