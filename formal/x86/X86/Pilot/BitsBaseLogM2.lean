module

public import X86.Pilot.BitsBaseLogM
public import X86.Pilot.ExecLogAt

/-!
# `cpu::execute::log_at` with its result slot mapped

`specM`: `ExecLogAt.spec` again, its postcondition with the result's 16 bytes data memory; on the paths that reach
`log_below`, `tailBM` (`ExecLogAt.tailB` there) and `tailCM`; elsewhere `ExecLogAt.Post`'s `Kept`.
-/

namespace X86.Pilot.ExecLogAt

open X86.Sym X86.Code.F.Execute_log_at_8d4fe02a X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.GPowX

open X86.Pilot.ExecDlogAt (cD loD hiD BoxD G)

@[expose] public section

/-- `log_at`'s postcondition, the result still data memory. -/
def PostM [XHostV] [AllocModel] (m m' : MachineData) : Prop := Post m m' ∧ Mapped m'.dmem (outOf m) 16

section
variable [XHostV] [AllocModel]

/-- **Back from `k_word_at`** with its word (`ExecLogAt.tailB`'s path to `log_below`), the result still data
memory. -/
theorem tailBM {k : Nat} (hp : Placed code k) (hlb : Spec (Labels.label lbL) LogBelow.Pre LogBelow.Post)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post) {m : MachineData} (hpre : Pre m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 18)) (hsp : rspOf st.data = R 112 m + BitVec.ofNat 64 8)
    (hbx : reg st.data .rbx = outOf m) (h12 : reg st.data .r12 = gOf m) (hbp : reg st.data .rbp = reg m .rbp)
    (hcf : CallFrame m (R 112 m) (ws m) st.data) (hc : cD m < 2 ^ 28) (hhi : hiD m = 0)
    (hax : reg st.data .rax = 0) (hdx : reg st.data .rdx = loD m)
    (hso : SameOutside m.dmem st.data.dmem (InRange (W 536 m) (stack + 536))) :
    Eventually stepX (fun st' => Ret m st' ∧ Mapped st'.data.dmem (outOf m) 16) st := by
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
  refine walk_then hp wB hwf (by walk_ret) hpc hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_,
    fun st1 ⟨_, hc1, _⟩ => .done _ ?_, trivial⟩
  · have hsp1' : rspOf st1.data = R 112 m := (hm1.regs .rsp _ hsp0).trans (ptr0 rfl)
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
    exact Eventually.mono (tailCM hp hfault hpre hcall hpc2 (hsp2.trans (by rw [hsp1'])) ((hcs .rbx rfl).trans hbx1)
      ((hcs .rbp rfl).trans hbp1) hw2 (hdf2.trans (hm1.df.trans hcf.df)) hFm2 hOm2 hWm2)
      fun st' ⟨hpc', hsp', hfin, hom, hcs', hdf'⟩ => ⟨⟨hpc', hsp', fun h => absurd hc (Nat.not_lt.mpr h),
        fun _ h => absurd hhi h, fun h => absurd ⟨hc, hhi⟩ h, fun _ _ => ⟨st1.data, st2.data, hcall, hfin⟩, hcs',
        hdf'⟩, hom⟩
  · have h : (SBool.not (SBool.cmp .eq .W64 (.reg .rax) (.lit 1))).eval E = false := hc1.1
    rw [ExecDlogAt.errC (v := 0) (by decide) hax] at h
    exact absurd h (by decide)

/-- **The contract** (`ExecLogAt.spec`), the result still data memory. -/
theorem specM {k : Nat} (hp : Placed code k) (hkw : Spec (Labels.label kwL) KWordAt.Pre KWordAt.Post)
    (hlb : Spec (Labels.label lbL) LogBelow.Pre LogBelow.Post)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post) : Spec (Host.addrOf k) Pre PostM := by
  intro m hpre
  obtain ⟨hR, hW, ht⟩ := geo hpre.sp hpre.wNw
  have sp := hpre.sp
  obtain ⟨hFn, -, hFG⟩ := places hpre
  have hFm : Mapped m.dmem (R 112 m) 136 := by
    have := (frame_ok hpre (Kept.refl _) (o := 0) (n := 136) (by decide) (by decide)).1
    rwa [BitVec.add_zero] at this
  let E := Env.ofMachine m [(R 112 m, 136)] (fun _ => 0) (Host.addrOf (k + 18)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match E SA m := match_ofMachine ⟨rfl, trivial⟩
    ⟨((eval_ptr rfl 112).trans (r_add 112 m)).symm, trivial⟩ trivial trivial trivial
  ok_split wA_ok with hdi hsi hdx hcx hbx h12 hsp hbp hpu hra hww hr
  refine walk_then hp wA hwf (by walk_ret) rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ => ?_, trivial⟩
  have hsp1 : rspOf st1.data = R 112 m := (hm1.regs .rsp _ hsp).trans (ptr0 rfl)
  have hdi1 : reg st1.data .rdi = reg m .rsi := hm1.regs .rdi _ hdi
  have hsi1 : reg st1.data .rsi = reg m .rdx := hm1.regs .rsi _ hsi
  have hdx1 : reg st1.data .rdx = UnOp.apply .trunc .W32 (reg m .r8) := hm1.regs .rdx _ hdx
  have hcx1 : reg st1.data .rcx = UnOp.apply .trunc .W32 (reg m .r9) := hm1.regs .rcx _ hcx
  have hbx1 : reg st1.data .rbx = outOf m := hm1.regs .rbx _ hbx
  have h121 : reg st1.data .r12 = gOf m := hm1.regs .r12 _ h12
  have hbp1 : reg st1.data .rbp = reg m .rbp := hm1.regs .rbp _ hbp
  have hk1 : Kept m.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside m.dmem st1.data.dmem (InRange (R 112 m) 112) := by
    have h := hm1.sameOutside_range hwf hww (r := 0) (sz := 136) (lo := 0) (hi := 112) rfl (hFn.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h
    exact h
  have hY1w : SameOutside m.dmem st1.data.dmem (InRange (W 536 m) (stack + 536)) := hf1.mono fun q h =>
    inWin' hpre (o := 0) (n := 112) (by decide) (by rwa [BitVec.add_zero])
  have hW1 : ∀ o, o + 8 ≤ 136 → word st1.data.dmem (R 112 m + BitVec.ofNat 64 o) =
      (loadSym wA.S0.mem 0 o 8).eval E := fun o ho => hm1.word hwf (r := 0) (by rw [hr]; rfl) rfl ho
  simp only [pushes, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hpu
  obtain ⟨p72, p80, p88, p96, p104⟩ := hpu
  have hcf1 : CallFrame m (R 112 m) (ws m) st1.data := by
    refine ⟨fun p hp => ?_, hm1.df, hk1⟩
    simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hW1 72 (by decide), p72]; rfl
    · rw [hW1 80 (by decide), p80]; rfl
    · rw [hW1 88 (by decide), p88]; rfl
    · rw [hW1 96 (by decide), p96]; rfl
    · rw [hW1 104 (by decide), p104]; rfl
    · rw [hW1 112 (by decide), hra]
      show E.load 0 112 8 = _
      rw [load_eq (r := 0) rfl hFm (by decide), r_add]
  have e192 := w192_nat' hpre hsp1
  have h1 : (W 536 m).toNat ≤ (W 192 st1.data).toNat := by rw [hW, e192]; omega_only [sp]
  have h2 : (W 192 st1.data).toNat + (stack + 200) ≤ (W 536 m).toNat + (stack + 560) := by
    rw [hW, e192]; omega_only [sp]
  obtain ⟨hwm, hwn⟩ := part_ok hpre.wMap hpre.wNw hk1 h1 h2
  have hwg : Apart (W 192 st1.data) (stack + 200) base size := (ExecDlogAt.apart_in hpre.wG.symm h1 h2).symm
  have hcK : KWordAt.cK st1.data = cD m := by
    unfold KWordAt.cK cD
    rw [hdx1, hcx1]
    simp only [UnOp.apply, ext, low, BitVec.toNat_setWidth, Width.bits]
    omega_only []
  have hP : KWordAt.Pre st1.data := ⟨⟨by rw [hsp1, hR]; omega_only [sp], hwm, hwn, hwg, hm1.df.trans hpre.df⟩,
    fun hc => (cellK_of hpre (hcK ▸ hc) hsp1 hdi1 hsi1 hdx1 hcx1 hk1 hY1w).2.1⟩
  refine call_leaf hpc1 hkw hP fun st2 hpc2 hsp2 hq => ?_
  obtain ⟨hok, hnk, hoom, hsv⟩ := hq
  have hsp2' : rspOf st2.data = R 112 m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1])
  have hbx2 : reg st2.data .rbx = outOf m := (hsv.1 .rbx rfl).trans hbx1
  have h122 : reg st2.data .r12 = gOf m := (hsv.1 .r12 rfl).trans h121
  have hbp2 : reg st2.data .rbp = reg m .rbp := (hsv.1 .rbp rfl).trans hbp1
  have hg1 : G m (Y m m.dmem) st1.data.dmem := ⟨hY1w.mono fun q h => .inl h, hk1, fun q _ =>
    live_eq hf1 (fun _ hi h => not_inRange_of_apart (hFG.symm.mono (Nat.le_refl _) (by decide)) base_nw
      (hFn.mono (by decide)) hi h) q⟩
  have hW192 : ∀ q, InRange (W 192 st1.data) (stack + 192) q → InRange (W 536 m) (stack + 536) q :=
    fun q h => w192_in hW e192 sp ht h
  have hwsW : ∀ p ∈ ws m, ∀ j < 8, ¬InRange (W 192 st1.data) (stack + 192) (R 112 m + BitVec.ofNat 64 p.1 +
      BitVec.ofNat 64 j) := fun p hp j hj h => by
    obtain ⟨o1, o2⟩ := ws_off hp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h
    have e := frame_off hpre (o := p.1 + j) (by omega_only [o2, hj])
    rw [inRange_iff (x := W 192 st1.data) (n := stack + 192) (by rw [e192]; omega_only [sp, ht]), e192, e] at h
    omega_only [h, o1, sp]
  have hbox : ∀ t, KWordAt.Boxed st1.data st2.data t →
      G m (Y m m.dmem) st2.data.dmem ∧ CallFrame m (R 112 m) (ws m) st2.data := fun t hb => by
    obtain ⟨-, -, hF, hA, -, hfr⟩ := hb
    have hfresh : ∀ q, (st1.data.dmem.get? q).isSome → q ≠ reg st2.data .rdx := fun q hq he => by
      have := hF.2.1 0 (by decide)
      rw [BitVec.add_zero, ← he] at this
      rw [this] at hq
      exact absurd hq (by decide)
    refine ⟨hg1.step hfr (fun q h => ?_) (fun q h => .inr (.inr (.inr h))) hsv.2.1 fun q hq => hA.2 q (hfresh q hq),
      hcf1.call hsv hfr fun p hp j hj hx => ?_⟩
    · rcases h with h | h | h
      · obtain ⟨e, hlt⟩ := Dlog.inRange_at h
        rw [e]
        exact .inr (hF.2.1 _ hlt)
      · exact .inl (.inr (.inr (.inl h)))
      · exact .inl (.inl (hW192 q h))
    · obtain ⟨o1, o2⟩ := ws_off hp
      rcases hx with hx | hx | hx
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
        exact RustAlloc.not_fresh hF ((hFm.of_kept hk1) _ (by omega_only [o2, hj])) hx
      · rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
        exact not_inRange_of_apart (i := p.1 + j) hFG hFn base_nw (by omega_only [o2, hj]) hx
      · exact hwsW p hp j hj hx
  by_cases hc : cD m < 2 ^ 28
  · obtain ⟨-, -, hlo, hhi'⟩ := cellK_of hpre hc hsp1 hdi1 hsi1 hdx1 hcx1 hk1 hY1w
    by_cases hh : hiD m = 0
    · obtain ⟨hax, hdx2, hfr⟩ := hok (hcK ▸ hc) (hhi' ▸ hh)
      exact Eventually.mono (tailBM hp hlb hfault hpre hpc2 hsp2' hbx2 h122 hbp2 (hcf1.call hsv hfr hwsW) hc hh hax
        (hdx2.trans hlo) ((hY1w.trans hfr).mono fun q h => h.elim id (hW192 q)))
        fun _ ⟨⟨h1, h2, hq⟩, hom⟩ => ⟨h1, h2, hq, hom⟩
    · obtain ⟨hax, hb, -⟩ := hnk (hcK ▸ hc) fun h => hh (hhi'.symm.trans h)
      obtain ⟨hg2, hcf2⟩ := hbox 2 hb
      exact Eventually.mono (tailB hp hlb hfault hpre hpc2 hsp2' hbx2 h122 hbp2 hcf2 hg2
        (fun h => absurd hc (Nat.not_lt.mpr h)) (fun _ _ => ⟨hax, ExecDlogAt.BoxD.of_box hk1 hb⟩)
        fun _ h => absurd h hh)
        fun _ ⟨h1, h2, hq⟩ => ⟨h1, h2, hq, hpre.oMap.of_kept (hq.2.2.1 fun h => hh h.2).2.1⟩
  · obtain ⟨hax, hb⟩ := hoom (by rw [hcK]; omega_only [hc])
    obtain ⟨hg2, hcf2⟩ := hbox 6 hb
    exact Eventually.mono (tailB hp hlb hfault hpre hpc2 hsp2' hbx2 h122 hbp2 hcf2 hg2
      (fun _ => ⟨hax, ExecDlogAt.BoxD.of_box hk1 hb⟩) (fun h => absurd h hc) fun h => absurd h hc)
      fun _ ⟨h1, h2, hq⟩ => ⟨h1, h2, hq, hpre.oMap.of_kept (hq.2.2.1 fun h => hc h.1).2.1⟩

end

end

end X86.Pilot.ExecLogAt
