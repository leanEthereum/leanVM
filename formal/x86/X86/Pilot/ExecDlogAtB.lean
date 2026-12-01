module

public import X86.Pilot.ExecDlogAtDlog

/-!
# `cpu::execute::dlog_at`: from `k_word_at`'s return

`after_dlog`: `dlog`'s contract against the entry. `tailB`: `k_word_at`'s `Err` written into the result and
returned, or its word passed to `dlog` and on to `tailC`.
-/

namespace X86.Pilot.ExecDlogAt

open X86.Sym X86.Code.F.Execute_dlog_at_8e8a41e6 X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

def dlogL : Label := "_RNvMs_NtNtCs6aX68PUoJQI_19stable_lean_vm_core3cpu5hintsNtB4_4GPow4dlog"

section
variable [XHostV] [AllocModel]

theorem wd_eq {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = R 112 m) : Dlog.WD d = W 400 m :=
  BitVec.eq_of_toNat_eq ((wd_nat hpre hsp).trans (geo hpre.sp hpre.wNw).2.1.symm)

/-- `dlog`'s changes, against the entry. -/
theorem chg_of {m d : MachineData} (hpre : Pre m) (hsp : rspOf d = R 112 m)
    (hdi : reg d .rdi = R 112 m + BitVec.ofNat 64 8) (hsi : reg d .rsi = gOf m) {q : BitVec 64}
    (h : Dlog.Chg d q) : (Y m d.dmem q ∨ InRange (gOf m + BitVec.ofNat 64 88) 8 q) := by
  rcases h with h | h | h | h | h
  · unfold Dlog.retP at h
    rw [hdi] at h
    exact .inl (.inl (inWin' hpre.sp hpre.wNw (o := 8) (n := 32) (by decide) (by decide) h))
  · unfold Dlog.selfOf at h
    rw [hsi] at h
    exact .inr h
  · rw [wd_eq hpre hsp] at h
    exact .inl (.inl (Nat.lt_of_lt_of_le h (Nat.add_le_add_left (by decide) _)))
  · exact .inl (.inr (.inr (.inl h)))
  · exact .inl (.inr (.inr (.inr h)))

/-- **After `dlog`**: `G` over `Chg`, `GPost` and `Box2`, against the entry. -/
theorem after_dlog {m d d' : MachineData} (hpre : Pre m) (hsp : rspOf d = R 112 m)
    (hdi : reg d .rdi = R 112 m + BitVec.ofNat 64 8) (hsi : reg d .rsi = gOf m) (hg : G m (Y m m.dmem) d.dmem)
    (hb : Box2 m d.dmem) (hq : Dlog.Post d d') :
    G m (Chg m) d'.dmem ∧ GPost m d'.dmem ∧ Box2 m d'.dmem := by
  obtain ⟨-, hne, hbaby, hold, hnew, hgl, -, -⟩ := hq
  have hself : Dlog.selfOf d = gOf m := hsi
  rw [hself] at hne hbaby hold hnew
  have hgm : Mapped m.dmem (gOf m) 96 := hpre.gMap
  have hbd : Dlog.boxOf d.dmem (gOf m) = Dlog.boxOf m.dmem (gOf m) := box_keep hpre hgm hg.so
  have hG : G m (Chg m) d'.dmem := by
    refine ⟨(hg.so.trans hgl.so).mono fun q h => ?_, hg.kp.trans hgl.kp,
      fun q hq => (hgl.lv q (hg.kp q hq)).trans (hg.lv q hq)⟩
    rcases h with h | h
    · exact .inl h
    · rcases chg_of hpre hsp hdi hsi h with (h | h | h | h) | h
      · exact .inl (.inl h)
      · exact .inl (.inr (.inl h))
      · exact .inl (.inr (.inr (.inl h)))
      · exact .inl (.inr (.inr (.inr (none_of_kept hg.kp h))))
      · exact .inr h
  refine ⟨hG, ⟨fun _ => hbaby, fun h => (hold (hbd ▸ h)).trans hbd, fun h0 _ => ?_⟩, fun _ => ?_⟩
  · obtain ⟨n1, n2⟩ := hnew (hbd.trans h0)
    exact ⟨fun i hi => none_of_kept hg.kp (n1 i hi), fun i hi => none_of_kept hg.kp (n2 i hi)⟩
  · by_cases h0 : Dlog.boxOf d.dmem (gOf m) = 0
    · obtain ⟨n1, n2⟩ := hnew h0
      have hk : Kept m.dmem d.dmem := hg.kp
      have hnz := hbaby.nz
      have hW := away_of_new n1 hbaby.nw (hpre.wMap.of_kept hk) (by decide) (by omega)
      have hO := away_of_new n1 hbaby.nw (hpre.oMap.of_kept hk) (by decide) (by decide)
      have hGg := away_of_new n1 hbaby.nw (hpre.gMap.of_kept hk) (by decide) (by decide)
      have tW := away_of_new n2 hbaby.tnw (hpre.wMap.of_kept hk) (by omega) (by omega)
      have tO := away_of_new n2 hbaby.tnw (hpre.oMap.of_kept hk) (by omega) (by decide)
      have tG := away_of_new n2 hbaby.tnw (hpre.gMap.of_kept hk) (by omega) (by decide)
      exact ⟨hbaby, ⟨hW, tW⟩, ⟨hO, tO⟩, ⟨hGg, tG⟩⟩
    · obtain ⟨hb0, hA, hO, hGg⟩ := hb h0
      have e := hold h0
      obtain ⟨hb', hA', hO', hG', -, -⟩ := babyKeep hpre.wNw hpre.oNw hpre.gNw hb0 hA hO hGg
        (hgl.so.mono fun q h => chg_of hpre hsp hdi hsi h) hgl.lv
      rw [e]
      exact ⟨hb', hA', hO', hG'⟩

/-- `nbits`, the stack argument, at `dlog`'s call. -/
theorem nb_eq {m d : MachineData} (hpre : Pre m) (hg : G m (Y m m.dmem) d.dmem) :
    wordN d.dmem (R 112 m + BitVec.ofNat 64 120) 4 = wordN m.dmem (rspOf m + BitVec.ofNat 64 8) 4 := by
  obtain ⟨hR, hW, ht⟩ := geo hpre.sp hpre.wNw
  have sp := hpre.sp
  have e1 : R 112 m + BitVec.ofNat 64 120 = rspOf m + BitVec.ofNat 64 8 := by
    rw [← r_add 112 m, BitVec.add_assoc, ← BitVec.ofNat_add]
  obtain ⟨hm4, hn4⟩ := frame_ok hpre (Kept.refl _) (o := 120) (n := 4) (by decide) (by decide)
  have hO := frame_apart hpre hpre.oW.symm (o := 120) (n := 4) (by decide) (by decide)
  have hG := frame_apart hpre hpre.wG (o := 120) (n := 4) (by decide) (by decide)
  have e : ∀ i < 4, (R 112 m + BitVec.ofNat 64 120 + BitVec.ofNat 64 i).toNat = (rspOf m).toNat + 8 + i := by
    intro i hi
    have a1 : (R 112 m + BitVec.ofNat 64 120).toNat = (R 112 m).toNat + 120 :=
      toNat_add_ofNat _ _ (by rw [hR]; omega_only [sp, ht])
    rw [toNat_add_ofNat _ _ (by rw [a1, hR]; omega_only [sp, ht, hi]), a1, hR]
    omega_only [sp]
  rw [← e1]
  refine hg.so.wordN fun i hi h => ?_
  rcases h with h | h | h | h
  · rw [inRange_iff (x := W 400 m) (n := stack + 400) (by rw [hW]; omega_only [sp, ht]), hW, e i hi] at h
    omega_only [h, sp]
  · exact not_inRange_of_apart hO hn4 hpre.oNw hi h
  · exact not_inRange_of_apart hG hn4 base_nw hi h
  · have := hm4 i hi
    rw [h] at this
    exact absurd this (by decide)

/-- **Back from `k_word_at`**: its `Err` written into the result, or `dlog` on its word. -/
theorem tailB {k : Nat} (hp : Placed code k) (hdlog : Spec (Labels.label dlogL) Dlog.Pre Dlog.Post)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post) {m : MachineData} (hpre : Pre m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 19)) (hsp : rspOf st.data = R 112 m + BitVec.ofNat 64 8)
    (hbx : reg st.data .rbx = outOf m) (h12 : reg st.data .r12 = gOf m) (hcf : CallFrame m (R 112 m) (ws m) st.data)
    (hg : G m (Y m m.dmem) st.data.dmem)
    (hr6 : 2 ^ 28 ≤ cD m → reg st.data .rax = 1 ∧ BoxD m.dmem st.data.dmem (reg st.data .rdx) 6)
    (hr2 : cD m < 2 ^ 28 → hiD m ≠ 0 → reg st.data .rax = 1 ∧ BoxD m.dmem st.data.dmem (reg st.data .rdx) 2)
    (hr0 : cD m < 2 ^ 28 → hiD m = 0 → reg st.data .rax = 0 ∧ reg st.data .rdx = loD m) :
    Eventually stepX (Ret m) st := by
  obtain ⟨hR, hW, ht⟩ := geo hpre.sp hpre.wNw
  have sp := hpre.sp
  obtain ⟨hFm, hFn⟩ := frame_ok hpre hg.kp (o := 0) (n := 144) (by decide) (by decide)
  rw [BitVec.add_zero] at hFm hFn
  have hOm : Mapped st.data.dmem (outOf m) 32 := hpre.oMap.of_kept hg.kp
  have hFO : Apart (R 112 m) 144 (outOf m) 32 := by
    have := frame_apart hpre hpre.oW.symm (o := 0) (n := 144) (by decide) (by decide)
    rwa [BitVec.add_zero] at this
  have hFG : Apart (R 112 m) 144 base size := by
    have := frame_apart hpre hpre.wG (o := 0) (n := 144) (by decide) (by decide)
    rwa [BitVec.add_zero] at this
  have hFg : Apart (R 112 m) 144 (gOf m) 96 := by
    have := frame_apart hpre hpre.gW.symm (o := 0) (n := 144) (by decide) (by decide)
    rwa [BitVec.add_zero] at this
  let E := Env.ofMachine st.data [(R 112 m, 144), (outOf m, 32)] (fun _ => 0) (Host.addrOf (k + 31)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, ⟨hOm, hpre.oNw⟩, trivial⟩
    (.cons (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hFO)
      (.cons (fun _ hx => absurd hx List.not_mem_nil) .nil))
  have hm : Match E SB st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hsp.trans (eval_ptr rfl 8).symm, hbx.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  have hgp0 : GPost m m.dmem := ⟨fun h => (hpre.box h).1, fun _ => rfl, fun h0 h => absurd h0 h⟩
  obtain ⟨hgp, hb2⟩ := gkeep hpre hpre.gMap hgp0 hpre.box hg.so hg.lv
  ok_split wB_ok0 with hdi0 hsi0 hdx0 hcx0 hsp0 hbx0 hbp0 hww0 hr0'
  ok_split wB_ok1 with hsp1 hpop1 hax1 h01 h81 hww1 hr1
  obtain ⟨hpops, hkeep⟩ := exit_regs hcf
  refine walk_then hp wB hwf (by walk_ret) hpc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ ?_, trivial⟩
  · have hne1 : reg st.data .rax ≠ 1 := fun h1 => by
      have h : (SBool.not (SBool.cmp .eq .W64 (.reg .rax) (.lit 1))).eval E = true := hc1.1
      rw [errC (v := 1) (by decide) h1] at h
      exact absurd h (by decide)
    have hc : cD m < 2 ^ 28 := Nat.lt_of_not_le fun h => hne1 (hr6 h).1
    have hhi : hiD m = 0 := Classical.byContradiction fun h => hne1 (hr2 hc h).1
    obtain ⟨-, hdx⟩ := hr0 hc hhi
    have hsp1' : rspOf st1.data = R 112 m := (hm1.regs .rsp _ hsp0).trans (ptr0 rfl)
    have hdi1 : reg st1.data .rdi = R 112 m + BitVec.ofNat 64 8 := (hm1.regs .rdi _ hdi0).trans (eval_ptr rfl 8)
    have hsi1 : reg st1.data .rsi = gOf m := (hm1.regs .rsi _ hsi0).trans h12
    have hdx1 : reg st1.data .rdx = loD m := (hm1.regs .rdx _ hdx0).trans hdx
    have hcx1 : reg st1.data .rcx = E.load 0 120 4 := hm1.regs .rcx _ hcx0
    have hbx1 : reg st1.data .rbx = outOf m := (hm1.regs .rbx _ hbx0).trans (ptr0 rfl)
    have hbp1 : reg st1.data .rbp = R 112 m + BitVec.ofNat 64 8 := (hm1.regs .rbp _ hbp0).trans (eval_ptr rfl 8)
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 112 m) 8) := by
      have h := hm1.sameOutside_range hwf hww0 (r := 0) (sz := 144) (lo := 0) (hi := 8) rfl (hFn.mono (by omega))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hY1 : SameOutside st.data.dmem st1.data.dmem (Y m st.data.dmem) := hf1.mono fun q h =>
      .inl (inWin' hpre.sp hpre.wNw (o := 0) (n := 8) (by decide) (by decide) (by rwa [BitVec.add_zero]))
    have hl1 : ∀ q, (st.data.dmem.get? q).isSome → live st1.data.dmem q = live st.data.dmem q := fun q _ =>
      live_eq hf1 (fun _ hi h => not_inRange_of_apart (hFG.symm.mono (Nat.le_refl _) (by omega)) base_nw
        (hFn.mono (by omega)) hi h) q
    have hg1 : G m (Y m m.dmem) st1.data.dmem := hg.step hY1 (fun q h => by
      rcases h with h | h | h | h
      · exact .inl (.inl h)
      · exact .inl (.inr (.inl h))
      · exact .inl (.inr (.inr (.inl h)))
      · exact .inr h) (fun q h => .inr (.inr (.inr h))) hk1 hl1
    obtain ⟨-, hb21⟩ := gkeep hpre (hpre.gMap.of_kept hg.kp) hgp hb2 hY1 hl1
    have hcf1 : CallFrame m (R 112 m) (ws m) st1.data :=
      hcf.walk hm1 hwf hww0 (r := 0) (sz := 144) rfl rfl fun q hq hne => by
        simp only [List.mem_singleton] at hq
        subst hq
        exact absurd rfl hne
    have hP := dpre_of hpre hsp1' hdi1 hsi1 hg1.so hg1.kp (hm1.df.trans hcf.df) hb21
    refine call_leaf hpc1 hdlog hP fun st2 hpc2 hsp2 hq => ?_
    have hq' := hq
    obtain ⟨hres, -, -, -, -, hgl, hcs, hdf2⟩ := hq
    obtain ⟨hg2, hgp2, hb22⟩ := after_dlog hpre hsp1' hdi1 hsi1 hg1 hb21 hq'
    have hnb : Dlog.nbOf st1.data = nbD m := by
      unfold Dlog.nbOf Dlog.trunc32 nbD
      rw [hcx1, load_eqN (r := 0) rfl hFm (by decide), nb_eq hpre hg]
      have hb := Dlog.wordN4_bound (d := m.dmem) (a := rspOf m + BitVec.ofNat 64 8) (by
        have := (frame_ok hpre (Kept.refl _) (o := 120) (n := 4) (by decide) (by decide)).1
        rwa [← r_add 112 m, BitVec.add_assoc, ← BitVec.ofNat_add])
      simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
      omega_only [hb]
    have hx : Dlog.xOf st1.data = loD m := hdx1
    rw [hx, hnb] at hres
    unfold Dlog.retP at hres
    rw [hdi1] at hres
    have hBm1 : Mapped st1.data.dmem (R 112 m) 144 := hFm.of_kept hk1
    have g8 : NoWrap (gOf m + BitVec.ofNat 64 88) 8 := hpre.gNw.shift (by omega) (by omega)
    have hcf2 : CallFrame m (R 112 m) (ws m) st2.data := hcf1.call ⟨hcs, hgl.kp, hdf2⟩ hgl.so fun p hp j hj hx => by
      obtain ⟨o1, o2⟩ := ws_off hp
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      have e : (R 112 m + BitVec.ofNat 64 (p.1 + j)).toNat = (rspOf m).toNat - 112 + (p.1 + j) := by
        rw [toNat_add_ofNat _ _ (by rw [hR]; omega_only [sp, ht, o2, hj]), hR]
      rcases hx with h | h | h | h | h
      · unfold Dlog.retP at h
        rw [hdi1] at h
        have e8 : (R 112 m + BitVec.ofNat 64 8).toNat = (rspOf m).toNat - 104 := by
          rw [toNat_add_ofNat _ _ (by rw [hR]; omega_only [sp, ht]), hR]
          omega_only [sp]
        rw [inRange_iff (x := R 112 m + BitVec.ofNat 64 8) (n := 32) (by rw [e8]; omega_only [sp, ht]), e8, e] at h
        omega_only [h, o1, sp]
      · unfold Dlog.selfOf at h
        rw [hsi1] at h
        exact not_inRange_of_apart (i := p.1 + j) (hFg.part hFn hpre.gNw (o := 88) (m := 8) (by omega) (by omega)
          (by omega)) hFn g8 (by omega) h
      · rw [wd_eq hpre hsp1', inRange_iff (x := W 400 m) (n := stack + 288) (by rw [hW]; omega_only [sp, ht]),
          hW, e] at h
        omega_only [h, o1, sp]
      · exact not_inRange_of_apart (i := p.1 + j) hFG hFn base_nw (by omega) h
      · have := hBm1 (p.1 + j) (by omega)
        rw [h] at this
        exact absurd this (by decide)
    exact tailC hp hfault hpre hc hhi hpc2 (hsp2.trans (by rw [hsp1'])) ((hcs .rbx rfl).trans hbx1)
      ((hcs .rbp rfl).trans hbp1) hcf2 hres hg2 hgp2 hb22
  · have hax : reg st.data .rax = 1 := by
      refine Classical.byContradiction fun hn => ?_
      have hc : cD m < 2 ^ 28 := Nat.lt_of_not_le fun h => hn (hr6 h).1
      have hhi : hiD m = 0 := Classical.byContradiction fun h => hn (hr2 hc h).1
      have h : (SBool.not (SBool.cmp .eq .W64 (.reg .rax) (.lit 1))).eval E = false := hc1.1
      rw [errC (v := 0) (by decide) (hr0 hc hhi).1] at h
      exact absurd h (by decide)
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (outOf m) 32) := by
      have h := hm1.sameOutside_range hwf hww1 (r := 1) (sz := 32) (lo := 0) (hi := 32) rfl hpre.oNw (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hl1 := live_out hpre hf1
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hw0 : word st1.data.dmem (outOf m) = 1 := by
      have h := hm1.word hwf (r := 1) (o := 0) (by rw [hr1]; rfl) rfl (by decide)
      rw [BitVec.add_zero, h01] at h
      exact h
    have hw8 : word st1.data.dmem (outOf m + BitVec.ofNat 64 8) = reg st.data .rdx := by
      rw [hm1.word hwf (r := 1) (o := 8) (by rw [hr1]; rfl) rfl (by decide), h81]
      rfl
    have keep : ∀ t, BoxD m.dmem st.data.dmem (reg st.data .rdx) t →
        BoxD m.dmem st1.data.dmem (word st1.data.dmem (outOf m + BitVec.ofNat 64 8)) t := fun t hb => by
      rw [hw8]
      refine hb.keep hf1 (fun i hi h => notIn_fresh hb.2.2.1 hpre.oMap hi h) hk1 (hl1 _ ?_)
      have := hb.2.2.1.2.2.1 0 (by decide)
      rwa [BitVec.add_zero] at this
    have hres : ResD m st1.data.dmem := by
      by_cases hc : cD m < 2 ^ 28
      · by_cases hh : hiD m = 0
        · exact absurd ((hr0 hc hh).1.symm.trans hax) (by decide)
        · exact ⟨fun h => absurd h (by omega), fun _ _ => ⟨hw0, keep 2 (hr2 hc hh).2⟩, fun _ h => absurd h hh,
            fun _ h => absurd h hh⟩
      · exact ⟨fun h => ⟨hw0, keep 6 (hr6 h).2⟩, fun h => absurd h hc, fun h => absurd h hc,
          fun h => absurd h hc⟩
    exact ⟨exit_ret (r := 0) rfl hFm (o := 112) (by decide) (hcf.word_at (by simp [ws])) hpc1,
      exit_rsp hm1 rfl hsp1 (k := 120) (by rw [← r_add 112 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      hres, (gkeep hpre (hpre.gMap.of_kept hg.kp) hgp hb2 (hf1.mono fun q h => .inr (.inl h)) hl1).1,
      (hg.so.trans hf1).mono (fun q h => h.elim (fun h => .inl h) fun h => .inl (.inr (.inl h))),
      fun q hq => (hl1 q (hg.kp q hq)).trans (hg.lv q hq), exit_saved hm1 rfl hFm hpop1 hpops hkeep,
      hcf.kept.trans hk1, hm1.df.trans hcf.df⟩

end

end

end X86.Pilot.ExecDlogAt
