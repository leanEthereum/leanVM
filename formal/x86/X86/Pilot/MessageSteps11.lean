module

public import X86.Pilot.MessageSteps10

/-!
# The pool task of `constraints::message_joined`: past a pair's product

The walk back from pair `g`'s product (one of a decided family): the spilled sum plus the product is the first
`g + 1` pairs' sum (`xS_ev`); the next pair's head with it in the registers, or after the last pair its `reduce`
(`astep`).
-/

namespace X86.Pilot.MessageSteps11

open X86.Sym X86.Code.F.New_call_14 X86.Pilot.MessageWalks X86.Pilot.MessageModel X86.Pilot.MessageSteps
open X86.Pilot.MessageSteps2 X86.Pilot.MessageSteps3 X86.Pilot.MessageSteps5 X86.Pilot.MessageSteps6
open X86.Pilot.MessageSteps7 X86.Pilot.MessageSteps8 X86.Pilot.MessageSteps9

@[expose] public section

theorem ev_sub [Labels] (E : Env) (a b : Sym) : (Sym.bin .sub .W64 a b).eval E = a.eval E - b.eval E := by
  show BinOp.apply .sub .W64 _ _ = _
  simp only [BinOp.apply, low_W64, ext_W64]

theorem sub1 {n : Nat} (h : 1 ≤ n) (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n - BitVec.ofNat 64 1 = BitVec.ofNat 64 (n - 1) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem add128 (x : Nat) : BitVec.ofNat 64 x - BitVec.ofNat 64 18446744073709551488 = BitVec.ofNat 64 (x + 128) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

section
variable [Host]

/-- **Past a pair's product**: the next pair's head, or after the last pair `reduce` of the sum. -/
theorem astep {k : Nat} (hp : Placed code k) (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post)
    {m : MachineData} (hpre : Pre m) {i t b e g : Nat} (st : MachineState) (hA : A265 k m i t b e g st) :
    Eventually (step1 Host.exe) (fun st' => G176 k m i t b e (g + 1) st' ∨ R349 k m i t b e st') st := by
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
  refine walk_cases hp hw' hwf hret hA.pc hm fun lf hlf st1 ⟨hm1, hc, hpc1⟩ => ?_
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
    refine X86.Eventually.mono (redcall hred hpre hsb hwf hm1 hr hpc1 fun w hw => ?_) fun _ h => .inr h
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
