module

public import X86.Pilot.LayoutBuildKiPre
public import X86.Pilot.LayoutBuildTailIn

/-!
# `cpu::layout::build`: the inputs' dispatch (`InFillOk`)

`wT2` from 249 to `dispatch(nrows, New_call_19, &(rows, nrows, prog, exec, I))` (the closure at frame offset 264, `I`
at 88), what the dispatch entry knows (`kiD`), `dispatch`'s contract over `kiF`, and on the join each row's lanes,
`V.inp` by `KIn.inp`.
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.LayoutBuildTWalks
open X86.Cfg
open X86.Code.F.Layout_build (code jumps)
open X86.End (stackWin dispatchLabel)

@[expose] public section

section
variable [AllocModel] [XHost]

/-- A footprint byte is as at the entry. -/
theorem kiKeep {D : Nat} {V : Vals} {m : MachineData} (hk : KIn D V m) {d : DataMem} (kp : Keep D m d)
    {p : BitVec 64} (hp : kiRo m p) : d.get? p = m.dmem.get? p := by
  obtain ⟨hs, hw, hb⟩ := hk.ro p hp
  refine kp.fr p fun hx => ?_
  rcases hx with hx | hx | hx
  · exact hw (inMono hx (by omega))
  · exact hb hx
  · rw [hx] at hs
    exact absurd hs (by decide)

/-- **The inputs' dispatch** (249 to 262), `dispatch`'s and `New_call_19`'s contracts, `KIn` from `TP`. -/
theorem inFillOk {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k)
    (hd : DispatchKit.DispatchSpec D)
    (h19 : Spec (Labels.label X86.Code.F.New_call_19.sym) KeccakInputsTask.Pre KeccakInputsTask.Post)
    (htp : ∀ m, TP m → KIn D V m) : InFillOk D TP V k := by
  intro m G Q Wp P cap I st h hA
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hk := htp m h.tp
  have hT := hA.tk
  have hk0 := hT.kk.cf.kept
  have hb200 : 200 * nrows m < 2 ^ 64 := by have := h.ck.inSz; omega
  have hwf : (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 262)).toBitVec).WF :=
    Env.wf_of ⟨⟨b0m.of_kept hk0, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hA.rsp.trans (fB hN).symm
  have hm : Match (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 262)).toBitVec)
      LayoutBuildTWalks.ST st.data := by
    match_with using [LayoutBuildTWalks.ST] [hrsp] []
  ok_split wT2_ok with a_k a_dx a_si a_di a_sp a_12 a_272 a_280 a_288 a_296 a_304 a_96 a_ww a_rg
  walk_open hp wT2 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  have hrg : wT2.S0.regions[0]? = some 760 := by rw [a_rg]; rfl
  have hk01 := hm1.kept hwf
  have hk1 : Kept m.dmem st1.data.dmem := hk0.trans hk01
  have hsp1 : rspOf st1.data = B0 m := (hm1.regs .rsp _ a_sp).trans (ptr0 rfl)
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 752) := by
    have h' := hm1.sameOutside_range hwf a_ww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
      (b0n.mono (by decide)) (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have cfx : CallFrame m (F m) (ws m ++ (LV m G Q Wp P cap ++ [(40, 8#64), (192, BitVec.ofNat 64 (nrows m))]))
      st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hT.kk.cf.words p) (hT.fw p), hT.kk.cf.df, hT.kk.cf.kept⟩
  have cf1 := cfW cfx hm1 hwf a_ww rfl (by simp [wordsAvoid, sh, ws, LV, L14w, LOw, LSw, LPw]) (by decide)
  have fw0 : ∀ o v, (o, v) ∈ LV m G Q Wp P cap → o + 16 ≤ 760 →
      (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 262)).toBitVec).load 0 (o + 8) 8 = v := by
    intro o v hov ho
    rw [load_eq (r := 0) rfl (b0m.of_kept hk0) (by omega), ← f_b0]
    exact hT.fw _ (List.mem_append_left _ hov)
  have wd : ∀ o, o + 16 ≤ 760 → word st1.data.dmem (F m + BitVec.ofNat 64 o) =
      (loadSym wT2.S0.mem 0 (o + 8) 8).eval
        (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 262)).toBitVec) :=
    fun o ho => fword hm1 hwf rfl hrg ho
  have w88 : word st1.data.dmem (F m + BitVec.ofNat 64 88) = I := by rw [wd 88 (by decide), a_96]; exact hA.rcx
  have hL1 : WordsAt st1.data.dmem (F m)
      (LV m G Q Wp P cap ++ [(40, 8#64), (192, BitVec.ofNat 64 (nrows m)), (88, I)]) := fun p hp => by
    rcases List.mem_append.mp hp with hp | hp
    · exact cf1.words p (List.mem_append_right _ (List.mem_append_left _ hp))
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact cf1.words _ (List.mem_append_right _ (List.mem_append_right _ (by simp)))
      · exact cf1.words _ (List.mem_append_right _ (List.mem_append_right _ (by simp)))
      · exact w88
  have hT1 := TK.step h hT ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ hk01 hf1 hL1
  have iO := hT1.kk.own (I, 200 * nrows m) (by simp)
  -- What the dispatch entry knows.
  have hdx : DispatchKit.dataOf st1.data = F m + BitVec.ofNat 64 264 :=
    (hm1.regs .rdx _ a_dx).trans ((eval_ptr rfl 272).trans (f_b0 m 264).symm)
  have cw : ∀ o, o + 8 ≤ 40 → word st1.data.dmem (DispatchKit.dataOf st1.data + BitVec.ofNat 64 o) =
      word st1.data.dmem (F m + BitVec.ofNat 64 (264 + o)) := fun o _ => by rw [hdx, addr_add]
  have c0 : word st1.data.dmem (DispatchKit.dataOf st1.data) = rowsP m 5 := by
    have := cw 0 (by decide)
    rw [BitVec.add_zero] at this
    rw [this, wd 264 (by decide), a_272]
    exact hA.r12
  have hf := hN.f
  have r0 := hN.r0
  have top := hN.top
  have cM : Mapped m.dmem (F m + BitVec.ofNat 64 264) 40 := by rw [f_b0]; exact b0m.shift (by decide)
  have cN : NoWrap (F m + BitVec.ofNat 64 264) 40 := by
    unfold NoWrap
    rw [toNat_add_ofNat _ _ (by rw [hf]; omega), hf]
    omega
  have pn : NoWrap (progP m) 24 := h.hNw (progP m, 24) (by simp [hdrs])
  have en : NoWrap (execP m) 24 := (h.hNw (execP m, 248) (by simp [hdrs])).mono (by decide : 24 ≤ 248)
  have pe : Apart (progP m) 24 (execP m) 24 := by
    have := h.hAp
    simp only [hdrs, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.Pairwise.nil, and_true] at this
    exact this.2.1.1.mono (Nat.le_refl _) (by decide : 24 ≤ 248)
  have hD : KiD D V m st1.data I := by
    refine ⟨c0, ?_, ?_, ?_, ?_, ?_, hb200, by rw [hdx]; exact cM.of_kept hk1, by rw [hdx]; exact cN,
      fun p hp => by rw [hdx] at hp; exact mapAt cM hp, fun p hp => kiKeep hk hT1.kk.kp hp, ?_, ?_,
      fun p hp => iO.none hp, pn, en, pe, hk, ?_⟩
    · rw [cw 8 (by decide), wd 272 (by decide), a_280]; exact hA.r15
    · rw [cw 16 (by decide), wd 280 (by decide), a_288]; exact fw0 16 _ (by simp [LV, L14w]) (by decide)
    · rw [cw 24 (by decide), wd 288 (by decide), a_296]; exact fw0 64 _ (by simp [LV, L14w]) (by decide)
    · rw [cw 32 (by decide), wd 296 (by decide), a_304]; exact hA.rcx
    · unfold DispatchKit.nOf
      rw [show reg st1.data .rdi = reg st.data .r15 from hm1.regs .rdi _ a_di, hA.r15, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    · by_cases hn : 200 * nrows m = 0
      · rw [hn]; intro i hi; omega
      · exact (iO.2 hn).2.2.1
    · by_cases hn : 200 * nrows m = 0
      · rw [hn]; unfold NoWrap; have := I.isLt; omega
      · exact (iO.2 hn).2.2.2.1
    · unfold DispatchKit.callOf
      rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ a_si]
      have hz := hk.lab
      have e : (Sym.un .trunc .W32 (.label X86.Code.F.New_call_19.sym)).eval
          (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 262)).toBitVec) =
            (Labels.label X86.Code.F.New_call_19.sym).toBitVec := by
        apply BitVec.eq_of_toNat_eq
        show (UnOp.apply .trunc .W32 (Labels.label X86.Code.F.New_call_19.sym).toBitVec).toNat = _
        simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
        omega
      rw [e]
      rfl
  -- `dispatch`'s precondition.
  obtain ⟨wStk, wAl, wIn, wWin, wFr⟩ := dwin h hsp1 hk1 (S := 584) (by decide)
  have hout : ∀ s e p, DispatchKit.Family.out (kiF m I) st1.data s e p → s < e →
      InRange I (200 * nrows m) p ∧ 200 * s ≤ (p - I).toNat ∧ (p - I).toNat < 200 * e := fun s e p ho hs => by
    obtain ⟨he, hp⟩ := ho
    rw [hD.nn] at he
    have := outIdx hp (by omega)
    exact ⟨ki_sub hD (Nat.le_of_lt hs) he hp, this.1, by omega⟩
  have outNone : ∀ s e p, DispatchKit.Family.out (kiF m I) st1.data s e p → m.dmem.get? p = none :=
    fun s e p ho => by
      by_cases hse : s < e
      · exact iO.none (hout s e p ho hse).1
      · obtain ⟨-, hp⟩ := ho
        unfold InRange at hp
        omega
  have hPre : DispatchKit.Pre D (kiF m I) st1.data := by
    refine ⟨wStk, wAl, hm1.df.trans (hT.kk.cf.df.trans h.df), fun p hp hx => ?_, fun s e p hs he ho => ?_,
      fun s1 e1 s2 e2 p h1 hle h2 he ho1 ho2 => ?_, kiTasks h19 hD⟩
    · obtain ⟨hW, hmp, hlt⟩ := wIn p hp
      rcases hx with (hc | hro) | ho
      · rw [hdx] at hc
        have := (inRange_iff cN).mp hc
        rw [toNat_add_ofNat _ _ (by rw [hf]; omega)] at this
        omega
      · exact (hk.ro p hro).2.1 hW
      · rw [outNone _ _ p ho] at hmp
        exact absurd hmp (by decide)
    · have hI := (hout s e p ho hs).1
      refine ⟨⟨by rw [hD.nn]; exact Nat.le_refl _, ?_⟩, fun hx => ?_⟩
      · rw [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero, hD.nn]
        exact hI
      · have h0 := iO.none hI
        rcases hx with hc | hro
        · have := hD.cEnt p hc
          rw [h0] at this
          exact absurd this (by decide)
        · have := (hk.ro p hro).1
          rw [h0] at this
          exact absurd this (by decide)
    · obtain ⟨-, a1, a2⟩ := hout s1 e1 p ho1 h1
      obtain ⟨-, b1, b2⟩ := hout s2 e2 p ho2 h2
      omega
  have offs : ∀ p ∈ ws m ++ (LV m G Q Wp P cap ++ [(40, 8#64), (192, BitVec.ofNat 64 (nrows m)), (88, I)]),
      16 ≤ p.1 ∧ p.1 ≤ 744 := by
    intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · exact wsx_off p (List.mem_append_left _ hp)
    · rcases List.mem_append.mp hp with hp | hp
      · exact lv_off p hp
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> simp
  have cf1' : CallFrame m (F m)
      (ws m ++ (LV m G Q Wp P cap ++ [(40, 8#64), (192, BitVec.ofNat 64 (nrows m)), (88, I)])) st1.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (fun hp' => cf1.words p (List.mem_append_left _ hp')) (hL1 p), cf1.df,
      cf1.kept⟩
  refine DispatchKit.dispatch_step hd (kiF m I) cf1' hpc1 hPre (fun p hp j hj hx => ?_)
    fun st2 hpc2 hsp2 hpost hcf2 hcs => ?_
  · obtain ⟨hs, -, -⟩ := frameByteR h (offs p hp) hj
    rcases hx with ho | hw
    · rw [outNone _ _ _ ho] at hs
      exact absurd hs (by decide)
    · exact wFr p.1 j (offs p hp).1 (offs p hp).2 hj hw
  -- Back at 262.
  obtain ⟨hj, hfr2, hsv2⟩ := hpost
  have hT2 := TK.write h hT1 ⟨fun p hp => hcf2.words p (List.mem_append_left _ hp), hcf2.df, hcf2.kept⟩
    (fun p hp => hcf2.words p (List.mem_append_right _ hp)) hsv2.2.1 hfr2 (b := I) (nb := 200 * nrows m) (by simp)
    fun a ha => by
      rcases ha with ho | hw
      · by_cases hn0 : DispatchKit.nOf st1.data = 0
        · obtain ⟨-, hp'⟩ := ho
          rw [hn0] at hp'
          unfold InRange at hp'
          omega
        · exact .inl (hout 0 _ _ ho (by omega)).1
      · exact .inr ⟨wWin a hw, (wIn a (inMono hw (by show D + 584 ≤ D + 584 + 8; omega))).2.1⟩
  have c12 : ∀ q ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], reg st2.data q = reg st.data q := fun q hq =>
    (hcs q (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> rfl)).trans (keepR' hm1 a_k hq)
  refine .done _ ⟨hpc2, hsp2.trans (by rw [hsp1]; exact fB hN),
    (hcs .r12 rfl).trans ((hm1.regs .r12 _ a_12).trans (fw0 16 _ (by simp [LV, L14w]) (by decide))),
    (c12 .r13 (by simp)).trans hA.r13, (c12 .r14 (by simp)).trans hA.r14, (c12 .r15 (by simp)).trans hA.r15,
    (c12 .rbx (by simp)).trans hA.rbx, hT2, fun x hx l hl => ?_⟩
  rw [kiJoin hD hj x hx l hl]
  exact (hk.inp x hx l hl).symm

end

end

end X86.Pilot.LayoutBuild
