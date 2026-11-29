module

public import X86.Pilot.MessageSteps7

/-!
# The pool task of `constraints::message_joined`: a sum's head

The walk of sum `e` (one of a decided family): with no pairs (`width / 2 = 0`, or `ends[e]` false for `e < 2`) it
reduces the zero sum (`redcall`); otherwise it starts the pairs with the sum zero in the registers (`estep`).
-/

namespace X86.Pilot.MessageSteps8

open X86.Sym X86.Code.F.New_call_14 X86.Pilot.MessageWalks X86.Pilot.MessageModel X86.Pilot.MessageSteps
open X86.Pilot.MessageSteps2 X86.Pilot.MessageSteps3 X86.Pilot.MessageSteps5 X86.Pilot.MessageSteps6
open X86.Pilot.MessageSteps7

@[expose] public section

theorem eq0_ev [Labels] {E : Env} {x : Sym} {a : Nat} (hx : x.eval E = BitVec.ofNat 64 a) (ha : a < 2 ^ 64) :
    (SBool.cmp .eq .W64 x (.lit 0)).eval E = decide (a = 0) := by
  simp only [SBool.eval, CmpOp.apply, low_W64, hx, ev_lit]
  by_cases h : a = 0
  · subst h
    simp
  · have hne : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 0 := fun e => h (by
      have := congrArg BitVec.toNat e
      rwa [ofN_lt ha, ofN_lt (by decide)] at this)
    simp [h, hne]

theorem zE_ev [Labels] {E : Env} {e : Nat} {v : BitVec 64} (hx : (Sym.load 0 (190 + e) 1).eval E = v)
    (hv : v.toNat < 256) : (zE e).eval E = decide (v = 0) := by
  simp only [zE, SBool.eval, CmpOp.apply, hx, ev_lit, X86.Sym.low]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Width.bits] at this ⊢
    have h0 : (0 : BitVec 64).toNat = 0 := rfl
    omega
  · rintro rfl
    rfl

theorem wordN1_lt {d : DataMem} {a : BitVec 64} (hm : Mapped d a 1) : (wordN d a 1).toNat < 256 := by
  have h := loadInt_of_get? d a 1 (fun _ => (d.get? (a + BitVec.ofNat 64 0)).getD 0) fun i hi => by
    obtain rfl : i = 0 := by omega
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hm 0 (by decide))
    rw [hb]
    rfl
  unfold wordN
  rw [h, show List.range 1 = [0] from rfl]
  have l0 := ((d.get? (a + BitVec.ofNat 64 0)).getD 0).toNat_lt
  simp only [List.map_cons, List.map_nil, ofBytes_natCast, Option.getD_some, BitVec.ofInt_natCast, Nat.ofBytes,
    List.foldr_cons, List.foldr_nil, BitVec.toNat_ofNat]
  omega

section
variable [Host]

/-- **A sum's head**: `reduce` of the zero sum when it has no pairs, else the first pair's head. -/
theorem estep {k : Nat} (hp : Placed code k) (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post)
    {m : MachineData} (hpre : Pre m) {i t b e : Nat} (st : MachineState) (hE : E147 k m i t b e st) :
    Eventually (step1 Host.exe) (fun st' => R349 k m i t b e st' ∨ G176 k m i t b e 0 st') st := by
  obtain ⟨hga, g1, g2, g3, g4, g5⟩ := gp hpre
  have hsb := hE.sb
  have he := hsb.e3
  have hV := hsb.vb
  obtain ⟨hmG, hnG⟩ := mapG hpre hV.tk.bs.cf.kept
  obtain ⟨hwf, -, -, eL, eH⟩ := rr_wf hpre hV (fun _ => 0) (Host.addrOf (k + 349)).toBitVec
  let E := Env.ofMachine st.data (RR m b) (fun _ => 0) (Host.addrOf (k + 349)).toBitVec
  have la := hpre.la
  have ha := hpre.ha
  have hm : Match E (SEh e) st.data := by
    have h0 : Match E (init [2144, 128, 128] [(.rsp, .ptr 0 160), (.rcx, .lit e)]) st.data :=
      match_ofMachine ⟨rfl, rfl, rfl, trivial⟩ ⟨hE.rsp.trans (eval_ptr rfl 160).symm, hE.rcx, trivial⟩ trivial trivial
        trivial
    have h1 := ((((h0.withAlias (x := .load 0 224 8) (r := 1) (o := 0)
      (alias_ld (r0 := 0) (r := 1) rfl hmG (by decide) rfl
        (hsb.vw (224, lowsP m + BitVec.ofNat 64 (128 * (wd m * b))) (by simp [vbW])))).withAlias
      (x := .load 0 232 8) (r := 2) (o := 0) (alias_ld (r0 := 0) (r := 2) rfl hmG (by decide) rfl
        (hsb.vw (232, highsP m + BitVec.ofNat 64 (128 * (wd m * b))) (by simp [vbW])))).withAlign (r := 0) (k := 5)
      (by rw [Env.base_eq (b := G m) (n := 2144) rfl]; omega)).withAlign (r := 1) (k := 5)
      (by rw [Env.base_eq (b := lo0 m b) (n := 128) rfl, eL]; omega)).withAlign (r := 2) (k := 5)
      (by rw [Env.base_eq (b := hi0 m b) (n := 128) rfl, eH]; omega)
    refine h1.withKnownWords fun w hw => ?_
    simp only [List.mem_singleton] at hw
    subst hw
    exact ⟨rfl, G m, 2144, rfl, (frame_part hmG hnG (Kept.refl _) (o := 256) (n := 8) (by decide) (by decide)).1,
      hE.w256⟩
  have hok := eh_ok e he
  unfold ehOk at hok
  rcases hw : wEh e with _ | lv
  · rw [hw] at hok
    simp at hok
  rw [hw] at hok
  have hw' : run code jumps [176] 147 (SEh e) = some lv := hw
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
  have h248 : (Sym.load 0 248 8).eval E = BitVec.ofNat 64 (wd m / 2) :=
    (load_eq (r := 0) (off := 248) rfl hmG (by decide)).trans (hV.wk (248, BitVec.ofNat 64 (wd m / 2)) (by simp [wkW]))
  have hwl : wd m / 2 < 2 ^ 64 := by have := (widthW m).isLt; unfold wd; omega
  have hzH : zH.eval E = decide (wd m / 2 = 0) := eq0_ev h248 hwl
  have hzE : e < 2 → (zE e).eval E = decide (endsB m e = 0) := fun he2 => by
    have hb := frame_part hmG hnG (Kept.refl _) (o := 190 + e) (n := 1) (by omega) (by decide)
    refine zE_ev ((load_eqN (r := 0) rfl hmG (by omega)).trans (hsb.ends e he2)) ?_
    rw [← hsb.ends e he2]
    exact wordN1_lt hb.1
  refine walk_cases hp hw' hwf hret hE.pc hm fun lf hlf st1 ⟨hm1, hc, hpc1⟩ => ?_
  have hP := List.all_eq_true.mp hok lf hlf
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, decide_eq_true_eq] at hP
  rcases hP with (⟨-, hz⟩ | ⟨⟨hs, hr⟩, hzz⟩) | ⟨⟨⟨hs, hh⟩, hz⟩, he2⟩
  · -- `width = 0`, which an odd width is not
    have h := CondsOk.of_mem hc hz
    have hx : (Sym.bin .and .W64 (.reg .rdi) (.reg .rdi)).eval E = BitVec.ofNat 64 (wd m) := by
      show BinOp.apply .and .W64 _ _ = _
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
      exact hE.rdi.trans (toN _)
    rw [show zW = SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rdi) (.reg .rdi)) (.lit 0) from rfl,
      eq0_ev hx (widthW m).isLt] at h
    have := hpre.odd
    simp only [decide_eq_true_eq] at h
    omega
  · -- no pairs: `reduce` of zero
    rw [hs] at hpc1
    have hg0 : gN m e = 0 := by
      unfold gN
      split
      · rename_i h
        rcases hzz with hz | ⟨he2, hz⟩
        · have := CondsOk.of_mem hc hz
          rw [hzH] at this
          simpa using this
        · have := CondsOk.of_mem hc hz
          rw [hzE he2] at this
          simp only [decide_eq_true_eq] at this
          rcases h with h | h
          · omega
          · exact absurd this h
      · rfl
    exact X86.Eventually.mono (redcall hred hpre hsb hwf hm1 hr hpc1 fun w hw => by rw [hg0]; rfl) fun _ h => .inl h
  · -- the first pair's head
    rw [hs] at hpc1
    unfold headOk at hh
    ok_split hh with hbx hcx h12 h14 hk3 hsp hbp hv h376 hww hrg
    have hreg : ∀ q ∈ [Reg64.rdi, .r13, .r15], st1.data.regs.get64 q = st.data.regs.get64 q := fun q hq =>
      hm1.regs q _ (beq_iff_eq.mp (List.all_eq_true.mp hk3 q hq))
    have hwz : wd m / 2 ≠ 0 := by
      have := CondsOk.of_mem hc hz
      rw [hzH] at this
      simpa using this
    have hall : gN m e = wd m / 2 := by
      have hc2 : e = 2 ∨ endsB m e ≠ 0 := by
        by_cases h2 : e = 2
        · exact .inl h2
        right
        rcases he2 with h | hz'
        · exact absurd h h2
        have := CondsOk.of_mem hc hz'
        rw [hzE (by omega)] at this
        simpa using this
      unfold gN
      split
      · rfl
      · contradiction
    have hf1 := frL_walk hm1 hwf hww (m := m) rfl rfl
    have hw : ∀ o, o + 8 ≤ 2144 → word st1.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym lf.S.mem 0 o 8).eval E :=
      fun o ho => hm1.word hwf (r := 0) (o := o) (sz := 2144) (by rw [hrg]; rfl) rfl ho
    refine .done _ (.inr ⟨hpc1, ⟨sbs_keep hpre hsb hf1 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)
        (hm1.regs .rbp _ (beq_iff_eq.mp hbp)) hm1.df (hm1.kept hwf) ((hreg .r15 (by simp)).trans hsb.r15)
        ((hreg .r13 (by simp)).trans hsb.r13), by omega, hall,
        by rw [word_keepL (by omega) hf1 (by decide) (by decide)]; exact hE.w256,
        by rw [hw 376 (by decide), h376]; rfl, by rw [hm1.regs .r12 _ h12]; rfl,
        by rw [hm1.regs .r14 _ h14, h248, Nat.sub_zero],
        by rw [hm1.regs .rbx _ hbx, Nat.mul_zero, Nat.add_zero]
           exact (load_eq (r := 0) (off := 240) rfl hmG (by decide)).trans
             (hV.r240 _ (List.mem_singleton_self _))⟩,
      (hm1.regs .rsp _ hsp).trans (eval_ptr rfl 160), hm1.regs .rcx _ hcx, (hreg .rdi (by simp)).trans hE.rdi,
      fun q hq => ?_⟩)
    rw [hm1.vregs _ _ (beq_iff_eq.mp (List.all_eq_true.mp hv q (List.mem_range.mpr hq)))]
    rfl

end

end

end X86.Pilot.MessageSteps8
