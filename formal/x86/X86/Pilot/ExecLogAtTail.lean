module

public import X86.Pilot.ExecLogAtB

/-!
# `cpu::execute::log_at`: from `k_word_at`'s return

`tailB`: `k_word_at`'s `Err` written into the result and returned, or its word passed to `log_below` and on to
`tailC`.
-/

namespace X86.Pilot.ExecLogAt

open X86.Sym X86.Code.F.Execute_log_at_8d4fe02a X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.GPowX
open X86.Pilot.ExecDlogAt (cD loD hiD BoxD G)

@[expose] public section

section
variable [XHostV] [AllocModel]

theorem inFrame {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o < 136) :
    InRange (R 112 m) 136 (R 112 m + BitVec.ofNat 64 o) := by
  obtain ⟨hR, -, ht⟩ := geo hpre.sp hpre.wNw
  have sp := hpre.sp
  rw [inRange_iff (x := R 112 m) (n := 136) (by rw [hR]; omega_only [sp, ht]), frame_off hpre ho, hR]
  omega_only [sp, ho]

omit [XHostV] [AllocModel] in
/-- Bytes kept as a `SameOutside`. -/
theorem so_of {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    SameOutside d d' fun q => ¬InRange a n q := fun q hq => by
  obtain ⟨e, hlt⟩ := Dlog.inRange_at (Classical.byContradiction hq)
  rw [e]
  exact h _ hlt

/-- **Back from `k_word_at`**: its `Err` written into the result, or `log_below` on its word. -/
theorem tailB {k : Nat} (hp : Placed code k) (hlb : Spec (Labels.label lbL) LogBelow.Pre LogBelow.Post)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post) {m : MachineData} (hpre : Pre m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 18)) (hsp : rspOf st.data = R 112 m + BitVec.ofNat 64 8)
    (hbx : reg st.data .rbx = outOf m) (h12 : reg st.data .r12 = gOf m) (hbp : reg st.data .rbp = reg m .rbp)
    (hcf : CallFrame m (R 112 m) (ws m) st.data) (hg : G m (Y m m.dmem) st.data.dmem)
    (hr6 : 2 ^ 28 ≤ cD m → reg st.data .rax = 1 ∧ BoxD m.dmem st.data.dmem (reg st.data .rdx) 6)
    (hr2 : cD m < 2 ^ 28 → hiD m ≠ 0 → reg st.data .rax = 1 ∧ BoxD m.dmem st.data.dmem (reg st.data .rdx) 2)
    (hr0 : cD m < 2 ^ 28 → hiD m = 0 → reg st.data .rax = 0 ∧ reg st.data .rdx = loD m ∧
      SameOutside m.dmem st.data.dmem (InRange (W 536 m) (stack + 536))) :
    Eventually stepX (Ret m) st := by
  obtain ⟨hR, hW, ht⟩ := geo hpre.sp hpre.wNw
  have sp := hpre.sp
  obtain ⟨hFn, -, hFG⟩ := places hpre
  have hFm : Mapped st.data.dmem (R 112 m) 136 := by
    have := (frame_ok hpre hcf.kept (o := 0) (n := 136) (by decide) (by decide)).1
    rwa [BitVec.add_zero] at this
  have hOm : Mapped st.data.dmem (outOf m) 16 := hpre.oMap.of_kept hcf.kept
  let E := Env.ofMachine st.data [(R 112 m, 136), (outOf m, 16)] (fun _ => 0) (Host.addrOf (k + 28)).toBitVec
  have hwf : E.WF := env_wf hpre hFm hOm rfl
  have hm : Match E SB st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hsp.trans (eval_ptr rfl 8).symm, hbx.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  ok_split wB_ok0 with hdi0 hsi0 hdx0 hsp0 hbx0 hbp0 hww0 hr0'
  ok_split wB_ok1 with hsp1 hpop1 hax1 h01 h81 hww1 hr1
  obtain ⟨hpops, hkeep⟩ := exit_regs hcf.words hbp
  refine walk_then hp wB hwf (by walk_ret) hpc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ ?_, trivial⟩
  · have hne1 : reg st.data .rax ≠ 1 := fun h1 => by
      have h : (SBool.not (SBool.cmp .eq .W64 (.reg .rax) (.lit 1))).eval E = true := hc1.1
      rw [ExecDlogAt.errC (v := 1) (by decide) h1] at h
      exact absurd h (by decide)
    have hc : cD m < 2 ^ 28 := Nat.lt_of_not_le fun h => hne1 (hr6 h).1
    have hhi : hiD m = 0 := Classical.byContradiction fun h => hne1 (hr2 hc h).1
    obtain ⟨-, hdx, hso⟩ := hr0 hc hhi
    have hsp1' : rspOf st1.data = R 112 m := (hm1.regs .rsp _ hsp0).trans (ptr0 rfl)
    have hdi1 : reg st1.data .rdi = gOf m := (hm1.regs .rdi _ hdi0).trans h12
    have hsi1 : reg st1.data .rsi = loD m := (hm1.regs .rsi _ hsi0).trans hdx
    have hdx1 : reg st1.data .rdx = BitVec.ofNat 64 (2 ^ 28) := (hm1.regs .rdx _ hdx0).trans rfl
    have hbx1 : reg st1.data .rbx = outOf m := (hm1.regs .rbx _ hbx0).trans (ptr0 rfl)
    have hbp1 : reg st1.data .rbp = reg m .rbp := (hm1.regs .rbp _ hbp0).trans hbp
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 112 m) 8) := by
      have h := hm1.sameOutside_range hwf hww0 (r := 0) (sz := 136) (lo := 0) (hi := 8) rfl (hFn.mono (by decide))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hso1 : SameOutside m.dmem st1.data.dmem (InRange (W 536 m) (stack + 536)) :=
      (hso.trans hf1).mono fun q h => h.elim id fun h =>
        inWin' hpre (o := 0) (n := 8) (by decide) (by rwa [BitVec.add_zero])
    have hk1m : Kept m.dmem st1.data.dmem := hcf.kept.trans hk1
    have hw1 : WordsAt st1.data.dmem (R 112 m) (ws m) := hcf.words.keep hf1 fun p hp i hi hx =>
      ws_not48 hpre hp hi (Nat.lt_of_lt_of_le hx (by decide))
    have hP : LogBelow.Pre st1.data := lbPre hpre hsp1' hdi1 hdx1 (hm1.df.trans hcf.df) hso1 hk1m
    refine call_leaf hpc1 hlb hP fun st2 hpc2 hsp2 hq => ?_
    have hq' := hq
    obtain ⟨-, -, -, hcs, hdf2⟩ := hq
    have hcall : Call m st1.data st2.data := ⟨hdi1, hsi1, hdx1, hsp1', hso1, hk1m, hP, hq'⟩
    have hFaw : Away m.dmem (gOf m) (R 112 m) 136 :=
      away_sub hpre.aw (by rw [hW, hR]; omega_only [sp]) (by rw [hW, hR]; omega_only [sp])
    obtain ⟨hFm2, hFk⟩ := lb_keep hpre hsp1' hdi1 hso1 hk1m hP hq' hFaw hFn (hFm.of_kept hk1)
    have hF88 : Apart (R 112 m) 136 (gOf m + BitVec.ofNat 64 88) 8 := by
      have h := frame_apart hpre hpre.sW.symm (o := 0) (n := 136) (by decide) (by decide)
      rw [BitVec.add_zero] at h
      exact h.part hFn hpre.sNw (o := 88) (m := 8) (by omega_only []) (by omega_only []) (by omega_only [])
    have hS := so_of (hFk (by unfold Apart; rw [hR, hW]; omega_only [sp]) hFG hF88)
    have hw2 : WordsAt st2.data.dmem (R 112 m) (ws m) := hw1.keep hS fun p hp i hi hx => hx (by
      obtain ⟨-, o2⟩ := ws_off hp
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inFrame hpre (by omega_only [o2, hi]))
    have hOm2 := (lb_keep hpre hsp1' hdi1 hso1 hk1m hP hq' hpre.ao hpre.oNw (hOm.of_kept hk1)).1
    have hWm2 : Mapped st2.data.dmem (W 536 m) (stack + 432) := by
      have wn : NoWrap (W 536 m) (stack + 432) := hpre.wNw.mono (by omega_only [])
      have e2 : (W 536 m).toNat + (stack + 432) ≤ (W 536 m).toNat + (stack + 560) := by omega_only []
      exact (lb_keep hpre hsp1' hdi1 hso1 hk1m hP hq' (away_sub hpre.aw (Nat.le_refl _) e2) wn
        (mapped_sub (hpre.wMap.of_kept hk1m) hpre.wNw (Nat.le_refl _) e2)).1
    exact Eventually.mono (tailC hp hfault hpre hcall hpc2 (hsp2.trans (by rw [hsp1'])) ((hcs .rbx rfl).trans hbx1)
      ((hcs .rbp rfl).trans hbp1) hw2 (hdf2.trans (hm1.df.trans hcf.df)) hFm2 hOm2 hWm2)
      fun st' ⟨hpc', hsp', hfin, hcs', hdf'⟩ => ⟨hpc', hsp', fun h => absurd hc (Nat.not_lt.mpr h),
        fun _ h => absurd hhi h, fun h => absurd ⟨hc, hhi⟩ h, fun _ _ => ⟨st1.data, st2.data, hcall, hfin⟩, hcs',
        hdf'⟩
  · have hax : reg st.data .rax = 1 := by
      refine Classical.byContradiction fun hn => ?_
      have hc : cD m < 2 ^ 28 := Nat.lt_of_not_le fun h => hn (hr6 h).1
      have hhi : hiD m = 0 := Classical.byContradiction fun h => hn (hr2 hc h).1
      have h : (SBool.not (SBool.cmp .eq .W64 (.reg .rax) (.lit 1))).eval E = false := hc1.1
      rw [ExecDlogAt.errC (v := 0) (by decide) (hr0 hc hhi).1] at h
      exact absurd h (by decide)
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (outOf m) 16) := by
      have h := hm1.sameOutside_range hwf hww1 (r := 1) (sz := 16) (lo := 0) (hi := 16) rfl hpre.oNw (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hl1 : ∀ q, live st1.data.dmem q = live st.data.dmem q :=
      live_eq hf1 fun _ hi h => not_inRange_of_apart hpre.oG.symm base_nw hpre.oNw hi h
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hw0 : wordN st1.data.dmem (outOf m) 4 = 1 := by
      have h := (hm1.loadSym hwf (r := 1) (o := 0) (n := 4) rfl (by decide) (by decide)).1
      rw [h01, BitVec.add_zero] at h
      exact wordN_eq h
    have hw8 : word st1.data.dmem (outOf m + BitVec.ofNat 64 8) = reg st.data .rdx := by
      rw [hm1.word hwf (r := 1) (o := 8) (by rw [hr1]; rfl) rfl (by decide), h81]
      rfl
    have keep : ∀ t, BoxD m.dmem st.data.dmem (reg st.data .rdx) t →
        BoxD m.dmem st1.data.dmem (word st1.data.dmem (outOf m + BitVec.ofNat 64 8)) t := fun t hb => by
      rw [hw8]
      exact ExecDlogAt.BoxD.keep hb hf1 (fun i hi h => ExecDlogAt.notIn_fresh hb.2.2.1 hpre.oMap hi h) hk1 (hl1 _)
    exact ⟨exit_ret (r := 0) rfl hFm (o := 112) (by decide) (hcf.word_at (by simp [ws])) hpc1,
      exit_rsp hm1 rfl hsp1 (k := 120) (by rw [← r_add 112 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      fun h => ⟨hw0, keep 6 (hr6 h).2⟩, fun hc hh => ⟨hw0, keep 2 (hr2 hc hh).2⟩,
      fun _ => ⟨(hg.so.trans hf1).mono fun q h => h.elim id fun h => .inr (.inl h), hcf.kept.trans hk1,
        fun q hq => (hl1 q).trans (hg.lv q hq)⟩,
      fun hc hh => absurd ((hr0 hc hh).1.symm.trans hax) (by decide), exit_saved hm1 rfl hFm hpop1 hpops hkeep,
      hm1.df.trans hcf.df⟩

end

end

end X86.Pilot.ExecLogAt
