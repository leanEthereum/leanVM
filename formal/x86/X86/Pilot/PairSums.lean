module

public import X86.Pilot.PairSteps10

/-!
# `keccak_gkr::table::Summand::pair`: the sums

`Acc8::sum` of each accumulator: the binary XORs an accumulator's four registers and the two 128-bit lanes, then
reduces (`coefS`); that is `outV`, the XOR over the eight elements of each half (`coef_eval`, by `accOff_reg`'s
layout). From the copy (`AM`) to the sums' head (`cstep`), the first value (`sum0`), the second and the output
(`sum1`, to `EXb`).
-/

namespace X86.Pilot.PairSums

open X86.Sym X86.Code.F.Pair X86.Pilot.PairWalks X86.Pilot.PairWalksB X86.Pilot.PairModel X86.Pilot.PairInv
open X86.Pilot.PairSteps X86.Pilot.PairSteps2
open X86.Pilot.XmulXAt (redX redX_eval)
open X86.Pilot.VecLanes (lanes4_lane)
open X86.Pilot.LayerMulAdd (xor128)

@[expose] public section

/-! ## The lanes' sums -/

theorem lane_gen [Labels] (E : Env) {m : MachineData} {k c i : Nat}
    (hL : ∀ e < 8, E.load 0 (1760 + 256 * k + accOff e c i) 8 = accAt m 200 k e c i) :
    (yP k c (2 + i)).eval E ^^^ (yP k c i).eval E = xs 8 (fun e => accAt m 200 k e c i) := by
  have f : ∀ e < 8, ∀ o, o = 1760 + 256 * k + accOff e c i → E.load 0 o 8 = accAt m 200 k e c i :=
    fun e he o ho => by rw [ho]; exact hL e he
  simp only [yP, Sym.eval, BinOp.apply, low_W64, ext_W64]
  rw [f 0 (by decide) (1760 + 256 * k + 32 * c + 8 * i) (by unfold accOff; omega),
    f 2 (by decide) (1760 + 256 * k + 32 * c + 8 * i + 64) (by unfold accOff; omega),
    f 4 (by decide) (1760 + 256 * k + 32 * c + 8 * i + 128) (by unfold accOff; omega),
    f 6 (by decide) (1760 + 256 * k + 32 * c + 8 * i + 192) (by unfold accOff; omega),
    f 1 (by decide) (1760 + 256 * k + 32 * c + 8 * (2 + i)) (by unfold accOff; omega),
    f 3 (by decide) (1760 + 256 * k + 32 * c + 8 * (2 + i) + 64) (by unfold accOff; omega),
    f 5 (by decide) (1760 + 256 * k + 32 * c + 8 * (2 + i) + 128) (by unfold accOff; omega),
    f 7 (by decide) (1760 + 256 * k + 32 * c + 8 * (2 + i) + 192) (by unfold accOff; omega)]
  simp only [xs]
  ac_rfl

theorem lane_sum [Labels] (E : Env) {m : MachineData} {k c i : Nat} (hi : i < 2)
    (hL : ∀ e < 8, E.load 0 (1760 + 256 * k + accOff e c i) 8 = accAt m 200 k e c i) :
    (Sym.vlane (vP k c) i).eval E = xs 8 (fun e => accAt m 200 k e c i) := by
  rw [← lane_gen E hL]
  show ((vP k c).eval E).extractLsb' (64 * i) 64 = _
  rw [vP, xor128 E _ _ hi, lanes4_lane E _ _ _ _ (by omega), lanes4_lane E _ _ _ _ (by omega)]
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals rfl

/-- **A value's coefficient**: the binary's reduction of the lanes' sums is `Acc8::sum`'s. -/
theorem coef_eval [Labels] (E : Env) {m : MachineData} {k c : Nat}
    (hL : ∀ e < 8, ∀ q < 2, E.load 0 (1760 + 256 * k + accOff e c q) 8 = accAt m 200 k e c q) :
    (coefS k c).eval E = outV m k c := by
  rw [coefS, redX_eval, lane_sum E (by decide) (fun e he => hL e he 0 (by decide)),
    lane_sum E (by decide) (fun e he => hL e he 1 (by decide))]
  rfl

section
variable [Host]

/-! ## The sums' walks -/

/-- **To the sums' head.** -/
theorem cstep {kk : Nat} (hp : Placed code kk) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hM : AM kk m st) : Eventually (step1 Host.exe) (AS kk m 0) st := by
  obtain ⟨hga, -, -, -, -⟩ := gp hpre
  obtain ⟨hwf, -⟩ := envO hpre hM.fix.kept 0
  have hm : Match (Env.ofMachine st.data [(G m, 2304)] (fun _ => 0) 0) SC st.data := by
    have h0 : Match (Env.ofMachine st.data [(G m, 2304)] (fun _ => 0) 0)
        (init [2304] [(.rsp, .ptr 0 64), (.rbx, .ptr 0 1760)]) st.data :=
      match_ofMachine ⟨rfl, trivial⟩ ⟨hM.rsp.trans (eval_ptr rfl 64).symm, hM.rbx.trans (eval_ptr rfl 1760).symm,
        trivial⟩ trivial trivial trivial
    exact h0.withAlign (r := 0) (k := 5) (by rw [Env.base_eq (b := G m) (n := 2304) rfl]; omega)
  ok_split wC_ok with ax cx si bx sp kr hmem
  refine walk_then hp wC hwf (by walk_ret) hM.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_, trivial⟩
  have hd : st'.data.dmem = st.data.dmem := Match.dmem_eq hm' hwf hmem
  have hkr : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
    hm'.regs .rbp _ (beq_iff_eq.mp (List.all_eq_true.mp kr .rbp (by simp)))
  refine ⟨hpc', by decide, fix_keep hpre hM.fix (X := fun _ => False) (fun p _ => by rw [hd]) (fun _ h => h.elim) hkr
    hm'.df (by rw [hd]; exact Kept.refl _), (hm'.regs .rsp _ sp).trans (eval_ptr rfl 64),
    (hm'.regs .rbx _ bx).trans (eval_ptr rfl 1760), (hm'.regs .rcx _ cx).trans (eval_ptr rfl 192),
    (hm'.regs .rax _ ax).trans (eval_ptr rfl 208), ?_, by rw [hd]; exact hM.acc,
    fun k' hk' => absurd hk' (Nat.not_lt_zero _)⟩
  rw [hm'.regs .rsi _ si]
  exact merge1 _

theorem wfS {m : MachineData} (hpre : Pre m) {st : MachineState} (hk : Kept m.dmem st.data.dmem) (ret : BitVec 64) :
    (Env.ofMachine st.data [(G m, 2304), (outP m, 32)] (fun _ => 0) ret).WF := by
  obtain ⟨hmG, hnG⟩ := mapG hpre hk
  have hmO := hpre.oMap.of_kept hk
  have oK := hpre.oK
  have o0 := hpre.oNw
  unfold Apart at oK
  unfold NoWrap at o0 hnG
  env_wf

/-- The value's coefficients from the accumulators in memory. -/
theorem coefM {kk : Nat} {m : MachineData} (hpre : Pre m) {k : Nat} {st : MachineState} (hA : AS kk m k st)
    (ret : BitVec 64) {c : Nat} (hc : c < 2) :
    (coefS k c).eval (Env.ofMachine st.data [(G m, 2304), (outP m, 32)] (fun _ => 0) ret) = outV m k c := by
  have hk := hA.k2
  obtain ⟨hmG, -⟩ := mapG hpre hA.fix.kept
  refine coef_eval _ fun e he q hq => ?_
  have := accOff_lt he hc hq
  rw [load_eq (r := 0) rfl hmG (by omega)]
  exact hA.acc k hk e he c hc q hq

omit [Host] in
/-- The sums' test of the flag in RSI. -/
theorem sflag_eval [Labels] (E : Env) : SBool.eval E (.not (.cmp .eq .W8 (.bin .and .W8 (.un .trunc .W32 (.reg .rsi))
    (.lit 1)) (.lit 0))) = (!decide (((Sym.reg .rsi).eval E).toNat % 2 = 0)) := by
  show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply .trunc .W32 ((Sym.reg .rsi).eval E)) (BitVec.ofNat 64 1))
    (BitVec.ofNat 64 0)) = _
  rw [tst32]

/-- **The first value.** -/
theorem sum0 {kk : Nat} (hp : Placed code kk) {m : MachineData} (hpre : Pre m) (st : MachineState)
    (hA : AS kk m 0 st) : Eventually (step1 Host.exe) (AS kk m 1) st := by
  obtain ⟨hga, -, -, -, -⟩ := gp hpre
  obtain ⟨hmG, -⟩ := mapG hpre hA.fix.kept
  have hwf := wfS hpre hA.fix.kept 0
  let E := Env.ofMachine st.data [(G m, 2304), (outP m, 32)] (fun _ => 0) 0
  have hm : Match E (SS 0) st.data := by
    have h0 : Match E (init [2304, 32] [(.rsp, .ptr 0 64), (.rbx, .ptr 0 (1760 + 256 * 0)), (.rcx,
        .ptr 0 (192 + 16 * 0)),
        (.rax, .ptr 0 208)]) st.data :=
      match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨hA.rsp.trans (eval_ptr rfl 64).symm, hA.rbx.trans (eval_ptr rfl 1760).symm,
        hA.rcx.trans (eval_ptr rfl 192).symm, hA.rax.trans (eval_ptr rfl 208).symm, trivial⟩ trivial trivial trivial
    refine (h0.withAlign (r := 0) (k := 5) ?_).withAlias ?_
    · rw [Env.base_eq (b := G m) (n := 2304) rfl]; omega
    · show E.load 0 80 8 = E.base 1 + BitVec.ofInt 64 0
      rw [load_eq (r := 0) rfl hmG (by decide), hA.fix.aOut, Env.base_eq (b := outP m) (n := 32) rfl,
        show BitVec.ofInt 64 0 = BitVec.ofNat 64 0 from rfl, BitVec.add_zero]
  have hfl := hA.flag
  have hfe := sflag_eval E
  refine walk_then hp wSb0 hwf (by walk_ret) hA.pc hm ⟨fun st' ⟨hm', _, hpc'⟩ => .done _ ?_,
    fun _ ⟨_, hc, _⟩ => ?_, trivial⟩
  · have hok := wSb0_ok
    unfold sOk at hok
    ok_split hok with s192 s200 si cx bx sp kr ax ww rg
    have hf := frR hm' hwf ww (r := 0) (b := G m) (sz := 2304) rfl (by decide)
    have hkr : st'.data.regs.get64 .rbp = st.data.regs.get64 .rbp :=
      hm'.regs .rbp _ (beq_iff_eq.mp (List.all_eq_true.mp kr .rbp (by simp)))
    have hw : ∀ o, o + 8 ≤ 2304 → word st'.data.dmem (G m + BitVec.ofNat 64 o) = (loadSym wSb0.S0.mem 0 o 8).eval E :=
      fun o ho => hm'.word hwf (r := 0) (sz := 2304) (by rw [rg]; rfl) rfl ho
    refine ⟨hpc', by decide, fix_walk hpre hA.fix hf (by decide) hkr hm'.df (hm'.kept hwf),
      (hm'.regs .rsp _ sp).trans (eval_ptr rfl 64), (hm'.regs .rbx _ bx).trans (eval_ptr rfl 2016),
      (hm'.regs .rcx _ cx).trans (eval_ptr rfl 208), (hm'.regs .rax _ ax).trans (eval_ptr rfl 208), ?_,
      fun k hk e he c hc q hq => ?_, fun k' hk' c hc => ?_⟩
    · rw [hm'.regs .rsi _ si]
      rfl
    · have := accOff_lt he hc hq
      rw [keepL hpre hf (o := 1760 + 256 * k + accOff e c q) (by omega) (by simp; omega)]
      exact hA.acc k hk e he c hc q hq
    · obtain rfl : k' = 0 := by omega
      obtain rfl | rfl : c = 0 ∨ c = 1 := by omega
      · rw [show 192 + 16 * 0 + 8 * 0 = 192 + 16 * 0 from rfl, hw _ (by decide), s192]
        exact coefM hpre hA 0 (by decide)
      · rw [show 192 + 16 * 0 + 8 * 1 = 200 + 16 * 0 from rfl, hw _ (by decide), s200]
        exact coefM hpre hA 0 (by decide)
  · have h : SBool.eval E (.not (.cmp .eq .W8 (.bin .and .W8 (.un .trunc .W32 (.reg .rsi)) (.lit 1)) (.lit 0))) =
        false := hc.1
    rw [hfe] at h
    simp only [Bool.not_eq_false', decide_eq_true_eq] at h
    simp only [↓reduceIte] at hfl
    exact absurd (show (st.data.regs.get64 .rsi).toNat % 2 = 0 from h) (by omega)

omit [Host] in
/-- What the output's write keeps: the frame's bytes but 208 to 224, and the output's. -/
theorem fr2 [Labels] {m : MachineData} {st : MachineState} {d : MachineData} {S : SState} {ret : BitVec 64}
    (hm : Match (Env.ofMachine st.data [(G m, 2304), (outP m, 32)] (fun _ => 0) ret) S d)
    (hwf : (Env.ofMachine st.data [(G m, 2304), (outP m, 32)] (fun _ => 0) ret).WF)
    (hw : writesWithin S [(0, 208, 224), (1, 0, 32)] = true) :
    SameOutside st.data.dmem d.dmem (fun q => ((G m).toNat + 208 ≤ q.toNat ∧ q.toNat < (G m).toNat + 224) ∨
      ((outP m).toNat ≤ q.toNat ∧ q.toNat < (outP m).toNat + 32)) :=
  (hm.sameOutside_within hwf hw).mono fun q ⟨p, hp, b', sz', hbq, h1, h2⟩ => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · simp only [Env.ofMachine_regions, List.getElem?_cons_zero] at hbq
      cases hbq
      exact .inl ⟨h1, h2⟩
    · simp only [Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero] at hbq
      cases hbq
      exact .inr ⟨by omega, h2⟩

end

end

end X86.Pilot.PairSums
