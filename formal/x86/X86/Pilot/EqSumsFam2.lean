module

public import X86.Pilot.EqSumsFam

/-!
# `multilinear::eq_sums`' dispatch: the task's precondition

`ro_mk`: an input range is `NC39Model.Ro` at the task's entry (its bytes as at the call, apart from the task's
stack, the outputs and the registry). `pre39`: `NC39Model.Pre` at every range's entry.
-/

namespace X86.Pilot.EqSums

open X86 X86.Sym X86.Model X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
open X86.Pilot.EqTableSerial (El TblAt)
open X86.End (stackWin)

@[expose] public section

section
variable [XHost] [AllocModel] {D : Nat} {m0 d m1 : MachineData} {lo hi a : BitVec 64} {s e : Nat}

omit [XHost] in
/-- A range's slots inside the slots' block. -/
theorem out_sub (hA : AtD D m0 lo hi a d) (he : e ≤ bk m0) {p : BitVec 64} (h : InRange (sa a s) (24 * (e - s)) p) :
    InRange a (24 * bk m0) p := by
  have hn := hA.ab.blk.fresh.1
  unfold NoWrap at hn
  rcases Nat.lt_or_ge s e with hs | hs
  · have e1 : (sa a s).toNat = a.toNat + 24 * s := toNat_add_ofNat _ _ (by omega)
    rw [inRange_iff (by rw [e1]; omega), e1] at h
    rw [inRange_iff (by omega)]
    omega
  · unfold InRange at h; rw [show e - s = 0 by omega] at h; omega

/-- **An input range at the task's entry.** -/
theorem ro_mk (hpre : Pre D m0) (hA : AtD D m0 lo hi a d) (hti : TaskInA (famE m0 lo hi a) d s e m1)
    (hS : Same39 m0 lo hi a s e m1) (hs : s < e) (he : e ≤ bk m0) {x : BitVec 64} {n : Nat} (hn : 0 < n)
    (hro : ∀ p, InRange x n p → roE m0 lo hi p) (hm : Mapped d.dmem x n) (hnw : NoWrap x n)
    (hg : Apart x n base size) : NC39Model.Ro m1 x n := by
  have hO : NC39Model.outE m1 (NC39Model.sOf m1) = sa a s := by unfold NC39Model.outE sa; rw [hS.qoutP, hS.qsOf]; rfl
  have hE : 24 * (NC39Model.eOf m1 - NC39Model.sOf m1) = 24 * (e - s) := by rw [hS.qeOf, hS.qsOf]
  refine ⟨mapped_of_agree hm hnw fun p hp => hti.toIn.shared p (.inl (hro p hp)), hnw,
    apart_of_notIn hn (by omega) fun p hp hk => hti.toIn.apart p (by
      unfold InRange NC39Model.T at hk
      show (p - (rspOf m1 - BitVec.ofNat 64 (stack + 400))).toNat < stack + 400 + 8
      exact Nat.lt_of_lt_of_le hk (by omega)) (.inl (hro p hp)), ?_, hg⟩
  rw [hO, hE]
  exact apart_of_notIn hn (by omega) fun p hp ho => atd_ro_out hpre hA (hro p hp) (out_sub hA he ho)

/-- **The task's precondition at every range's entry.** -/
theorem pre39 (hpre : Pre D m0) (hA : AtD D m0 lo hi a d) (hti : TaskInA (famE m0 lo hi a) d s e m1) (hs : s < e)
    (he : e ≤ bk m0) : NC39Model.Pre m1 := by
  have hS := same39 hpre hA hti hs he
  have hst := hti.toIn.stack
  have hstk := hpre.stk
  have hk := hA.fm.cf.kept
  have hF0 := frameM hstk (Kept.refl m0.dmem)
  have hab := hA.ab
  have ht := hA.tabs
  have e8 : stack + 400 + 8 = stack + 408 := by omega
  have hpos : ∀ j, 0 < 16 * 2 ^ j := fun j => by have := Nat.two_pow_pos j; omega
  have hn58 := hpre.n58
  have hbk := bk_le m0
  have hc0 := hpre.c0
  have roF : ∀ o n, 56 ≤ o → o + n ≤ 280 → 0 < n → NC39Model.Ro m1 (B m0 + n64 o) n := fun o n h1 h2 hn => by
    obtain ⟨r, mm, nw, g⟩ := atd_frame_ro hpre hA h1 h2 hn
    exact ro_mk hpre hA hti hS hs he hn r mm nw g
  have fp0 : ∀ o n, o + n ≤ 336 → 0 < n → Mapped m0.dmem (B m0 + n64 o) n ∧ NoWrap (B m0 + n64 o) n :=
    fun o n h hn => frame_part hF0.1 hF0.2 (Kept.refl _) h hn
  have roH : NC39Model.Ro m1 (cP m0) (16 * cN m0) :=
    ro_mk hpre hA hti hS hs he (by omega) (fun p hp => .inr (.inl hp)) (hpre.hM.of_kept hk) hpre.hN hpre.hG
  have roC : ∀ t < cN m0, NC39Model.Ro m1 (colP m0 t) (8 * colL m0 t) := fun t ht' =>
    ro_mk hpre hA hti hS hs he (by have := hpre.cpos t ht'; omega) (fun p hp => .inr (.inr (.inl ⟨t, ht', hp⟩)))
      ((hpre.cM t ht').of_kept hk) (hpre.cNw t ht') (hpre.cG t ht')
  have roLo : NC39Model.Ro m1 lo (16 * 2 ^ lb m0) :=
    ro_mk hpre hA hti hS hs he (hpos _) (fun p hp => .inr (.inr (.inr (.inl hp)))) ht.lB.fresh.2.2.1 ht.lB.fresh.1
      ht.lB.fresh.2.2.2
  have roHi : NC39Model.Ro m1 hi (16 * 2 ^ nh m0) :=
    ro_mk hpre hA hti hS hs he (hpos _) (fun p hp => .inr (.inr (.inr (.inr (.inl hp))))) ht.hB.fresh.2.2.1
      ht.hB.fresh.1 ht.hB.fresh.2.2.2
  have roT : NC39Model.Ro m1 FieldMul.tableAddr 16 :=
    ro_mk hpre hA hti hS hs he (by decide) (fun p hp => .inr (.inr (.inr (.inr (.inr hp))))) (hpre.tm.map.of_kept hk)
      hpre.tm.nw hpre.tm.g
  have hcol : ∀ t < cN m0, NC39Model.cpt m1 t = colP m0 t ∧ NC39Model.clt m1 t = colL m0 t := fun t ht' => by
    have hag : ∀ o, o + 8 ≤ 16 * cN m0 →
        word m1.dmem (cP m0 + BitVec.ofNat 64 o) = word m0.dmem (cP m0 + BitVec.ofNat 64 o) := fun o ho =>
      (word_of_agree hpre.hN ho fun p hp => hti.toIn.shared p (.inl (.inr (.inl hp)))).trans
        (atd_hword hpre hA ho)
    unfold NC39Model.cpt NC39Model.clt
    rw [hS.qcolP]
    exact ⟨hag (16 * t) (by omega), by rw [hag (16 * t + 8) (by omega)]; rfl⟩
  have hcolL : NC39Model.colL m1 = cN m0 := by unfold NC39Model.colL; rw [hS.qcolLW]; rfl
  have hhiL : NC39Model.hiL m1 = 2 ^ nh m0 := by
    unfold NC39Model.hiL
    rw [hS.qhiLW, n64, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by unfold nh lb; omega))
  have hO : NC39Model.outE m1 (NC39Model.sOf m1) = sa a s := by unfold NC39Model.outE sa; rw [hS.qoutP, hS.qsOf]; rfl
  have hE : 24 * (NC39Model.eOf m1 - NC39Model.sOf m1) = 24 * (e - s) := by rw [hS.qeOf, hS.qsOf]
  have anw := hab.blk.fresh.1
  unfold NoWrap at anw
  have oN : NoWrap (sa a s) (24 * (e - s)) := by
    unfold NoWrap sa n64
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have oSub : ∀ p, InRange (sa a s) (24 * (e - s)) p → (famE m0 lo hi a).out d s e p := fun p hp => ⟨he, hp⟩
  have oM : Mapped d.dmem (sa a s) (24 * (e - s)) := by
    unfold sa n64
    exact hab.blk.fresh.2.2.1.shift (by omega)
  have hW := hpre.hW
  have hBF := frameG hstk
  obtain ⟨hsp0, hW0, hB0, hr80⟩ := geo hstk
  have hBn := hF0.2
  unfold NoWrap at hBn
  have fa : ∀ o1 n1 o2 n2, o1 + n1 ≤ 336 → o2 + n2 ≤ 336 → 0 < n1 → 0 < n2 → o1 + n1 ≤ o2 ∨ o2 + n2 ≤ o1 →
      Apart (B m0 + n64 o1) n1 (B m0 + n64 o2) n2 := fun o1 n1 o2 n2 h1 h2 p1 p2 h => frame_apart hF0.2 h1 h2 p1 p2 h
  have wa : ∀ {x : BitVec 64} {n : Nat}, Apart x n (W (fr D) m0) (stack + fr D + 8) → ∀ o k, o + k ≤ 336 → 0 < k →
      Apart x n (B m0 + n64 o) k := fun {x n} hx o k h hk => win_apart hstk hx
        (by rw [n64, frame_nat hF0.2 (by omega)]; omega_only [hsp0, hW0, hB0, fr_eq D])
        (by rw [n64, frame_nat hF0.2 (by omega)]; omega_only [hB0, h, hsp0, fr_eq D])
  have fh : ∀ o k, o + k ≤ 336 → 0 < k → Apart (B m0 + n64 o) k hi (16 * 2 ^ nh m0) := fun o k h hk =>
    (AllocZeroed.fresh_apart ht.hB.fresh (hpos _) (fp0 o k h hk).1 hk (fp0 o k h hk).2).symm
  have hoM : Mapped m1.dmem (NC39Model.outE m1 (NC39Model.sOf m1)) (24 * (NC39Model.eOf m1 - NC39Model.sOf m1)) := by
    rw [hO, hE]
    exact mapped_of_agree oM oN fun p hp => hti.toIn.shared p (.inr (oSub p hp))
  have hoN : NoWrap (NC39Model.outE m1 (NC39Model.sOf m1)) (24 * (NC39Model.eOf m1 - NC39Model.sOf m1)) := by
    rw [hO, hE]; exact oN
  have hchi : Apart (NC39Model.colP m1) (16 * NC39Model.colL m1) (NC39Model.hiP m1) (16 * NC39Model.hiL m1) := by
    rw [hS.qcolP, hcolL, hS.qhiP, hhiL]
    exact (AllocZeroed.fresh_apart ht.hB.fresh (hpos _) hpre.hM (by omega) hpre.hN).symm
  have hloh : Apart (NC39Model.loP m1) (16 * NC39Model.loL m1) (NC39Model.hP m1) 24 := by
    rw [hS.qloP, hS.qloL, hS.qhP]
    exact AllocZeroed.fresh_apart ht.lB.fresh (hpos _) (fp0 192 24 (by decide) (by decide)).1 (by decide)
      (fp0 192 24 (by decide) (by decide)).2
  have hbk0 : NC39Model.bkW m1 ≠ 0 := by
    rw [hS.qbkW]
    unfold n64
    intro h0
    have := congrArg BitVec.toNat h0
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bk m0 < 2 ^ 64)] at this
    change bk m0 = 0 at this
    have := bk_pos m0
    omega
  refine ⟨hst.1, hti.toIn.align, by rw [← e8]; exact hst.2.2, by rw [← e8]; exact stack_nw hst,
    by rw [← e8]; exact hti.regApart, hti.toIn.df, hoM, hoN, ?_, ?_,
    by rw [hS.qclOf]; exact roF 104 40 (by decide) (by decide) (by decide),
    by rw [hS.qpP]; exact roF 80 16 (by decide) (by decide) (by decide),
    by rw [hS.qntP]; exact roF 72 8 (by decide) (by decide) (by decide),
    by rw [hS.qbkP]; exact roF 96 8 (by decide) (by decide) (by decide),
    by rw [hS.qfc]; exact roF 240 40 (by decide) (by decide) (by decide),
    by rw [hS.qrowsP]; exact roF 64 8 (by decide) (by decide) (by decide),
    by rw [hS.qhP]; exact roF 192 24 (by decide) (by decide) (by decide),
    by rw [hS.qlbP]; exact roF 56 1 (by decide) (by decide) (by decide),
    by rw [hS.qcP]; exact roF 224 16 (by decide) (by decide) (by decide),
    by rw [hS.qlP]; exact roF 160 24 (by decide) (by decide) (by decide),
    by rw [hS.qcolP, hcolL]; exact roH, fun t ht' => ?_, by rw [hS.qloP, hS.qloL]; exact roLo,
    by rw [hS.qhiP, hhiL]; exact roHi, roT, hpre.tm.al,
    by rw [hS.qntP, hS.qbkP]; exact fa 72 8 96 8 (by decide) (by decide) (by decide) (by decide) (by decide),
    by rw [hS.qrowsP, hS.qhP]; exact fa 64 8 192 24 (by decide) (by decide) (by decide) (by decide) (by decide),
    by rw [hS.qrowsP, hS.qfc]; exact fa 64 8 240 40 (by decide) (by decide) (by decide) (by decide) (by decide),
    by rw [hS.qhP, hS.qfc]; exact fa 192 24 240 40 (by decide) (by decide) (by decide) (by decide) (by decide),
    by rw [hS.qlbP, hS.qcP]; exact fa 56 1 224 16 (by decide) (by decide) (by decide) (by decide) (by decide),
    by rw [hS.qcolP, hcolL, hS.qlP]; exact wa hW 160 24 (by decide) (by decide),
    by rw [hS.qcolP, hcolL, hS.qhP]; exact wa hW 192 24 (by decide) (by decide),
    hchi,
    by rw [hS.qlP, hS.qhP]; exact fa 160 24 192 24 (by decide) (by decide) (by decide) (by decide) (by decide),
    by rw [hS.qlP, hS.qhiP, hhiL]; exact fh 160 24 (by decide) (by decide),
    by rw [hS.qhP, hS.qhiP, hhiL]; exact fh 192 24 (by decide) (by decide), fun t ht' => ?_,
    hloh,
    by rw [hS.qloP, hS.qloL, hS.qhiP, hhiL]; exact ht.lh, fun t ht' => ?_, fun t ht' => ?_,
    hbk0,
    by unfold NC39Model.nA; rw [hS.qnW]; exact hpre.c16⟩
  · rw [hO, hE]
    exact apart_of_notIn (by omega) (by omega) fun p hp hk => hti.toIn.apart p (by
      unfold InRange NC39Model.T at hk
      show (p - (rspOf m1 - BitVec.ofNat 64 (stack + 400))).toNat < stack + 400 + 8
      exact Nat.lt_of_lt_of_le hk (by omega)) (.inr (oSub p hp))
  · rw [hO, hE]
    have ag := hab.blk.fresh.2.2.2
    unfold Apart at ag ⊢
    unfold sa n64
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  · rw [hcolL] at ht'
    obtain ⟨h1, h2⟩ := hcol t ht'
    rw [h1, h2]
    exact roC t ht'
  · rw [hcolL] at ht'
    obtain ⟨h1, h2⟩ := hcol t ht'
    rw [h1, h2, hS.qloP, hS.qloL]
    exact AllocZeroed.fresh_apart ht.lB.fresh (hpos _) (hpre.cM t ht') (by have := hpre.cpos t ht'; omega)
      (hpre.cNw t ht')
  · rw [hcolL] at ht'
    obtain ⟨h1, h2⟩ := hcol t ht'
    rw [h1, h2, hS.qhP]
    exact wa (hpre.cW t ht') 192 24 (by decide) (by decide)
  · rw [hcolL] at ht'
    obtain ⟨h1, h2⟩ := hcol t ht'
    rw [h1, h2, hS.qhiP, hhiL]
    exact (AllocZeroed.fresh_apart ht.hB.fresh (hpos _) (hpre.cM t ht') (by have := hpre.cpos t ht'; omega)
      (hpre.cNw t ht')).symm

end

end

end X86.Pilot.EqSums
