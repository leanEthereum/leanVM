module

public import X86.Pilot.ExecLogAtC

/-!
# `cpu::execute::log_at`: from `log_below`'s return

`log_below`'s `Option<u32>` in EAX and EDX: `Some(k)` written into the result (`Ok`), `None` boxed by `fault` as
`Fault::NotAGPower` (tag 3) and passed on (`tailD`); `Fin` against `log_below`'s return.
-/

namespace X86.Pilot.ExecLogAt

open X86.Sym X86.Code.F.Execute_log_at_8d4fe02a X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.ExecDlogAt (BoxD)

@[expose] public section

/-- `log_below`'s tag against 1. -/
theorem errC32 [Labels] {E : Env} {v : Nat} (hv : v < 2) (h : E.regs .rax = BitVec.ofNat 64 v) :
    (SBool.not (SBool.cmp .eq .W32 (.reg .rax) (.lit 1))).eval E = decide (v ≠ 1) := by
  show (!(CmpOp.apply .eq .W32 (E.regs .rax) (BitVec.ofNat 64 1))) = _
  rw [h]
  rcases (show v = 0 ∨ v = 1 by omega) with rfl | rfl <;> decide

section
variable [XHostV] [AllocModel]

theorem frame_off {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o < 136) :
    (R 112 m + BitVec.ofNat 64 o).toNat = (rspOf m).toNat - 112 + o := by
  obtain ⟨hR, -, ht⟩ := geo hpre.sp hpre.wNw
  have sp := hpre.sp
  rw [toNat_add_ofNat _ _ (by rw [hR]; omega_only [sp, ht, ho]), hR]

/-- A caller's word misses the frame's first 48 bytes. -/
theorem ws_not48 {m : MachineData} (hpre : Pre m) {p : Nat × BitVec 64} (hp : p ∈ ws m) {i : Nat} (hi : i < 8) :
    ¬InRange (R 112 m) 48 (R 112 m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) := fun hx => by
  obtain ⟨hR, -, ht⟩ := geo hpre.sp hpre.wNw
  have sp := hpre.sp
  obtain ⟨o1, o2⟩ := ws_off hp
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
  have e := frame_off hpre (o := p.1 + i) (by omega_only [o2, hi])
  rw [inRange_iff (x := R 112 m) (n := 48) (by rw [hR]; omega_only [sp, ht]), e, hR] at hx
  omega_only [hx, o1, sp]

/-- **Back from `log_below`**: `Ok(k)` or `Fault::NotAGPower`, `Fin`. -/
theorem tailC {k : Nat} (hp : Placed code k)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post) {m : MachineData} (hpre : Pre m)
    {d : MachineData} {st : MachineState} (hcall : Call m d st.data) (hpc : st.pc = Host.addrOf (k + 28))
    (hsp : rspOf st.data = R 112 m + BitVec.ofNat 64 8) (hbx : reg st.data .rbx = outOf m)
    (hbp : reg st.data .rbp = reg m .rbp) (hw : WordsAt st.data.dmem (R 112 m) (ws m)) (hdf : st.data.df = m.df)
    (hFm : Mapped st.data.dmem (R 112 m) 136) (hOm : Mapped st.data.dmem (outOf m) 16)
    (hWm : Mapped st.data.dmem (W 536 m) (stack + 432)) :
    Eventually stepX (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      Fin m d st.data st'.data.dmem ∧ (∀ r, calleeSaved r = true → reg st'.data r = reg m r) ∧
      st'.data.df = m.df) st := by
  obtain ⟨hR, hW, ht⟩ := geo hpre.sp hpre.wNw
  have sp := hpre.sp
  obtain ⟨hFn, -, hFG⟩ := places hpre
  let E := Env.ofMachine st.data [(R 112 m, 136), (outOf m, 16)] (fun _ => 0) (Host.addrOf (k + 40)).toBitVec
  have hwf : E.WF := env_wf hpre hFm hOm rfl
  have hm : Match E SB st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hsp.trans (eval_ptr rfl 8).symm, hbx.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  obtain ⟨hax, hdxK, -, -, -⟩ := hcall.post
  ok_split wC_ok0 with hdi0 hsp0 hbx0 hbp0 htag0 hww0 hr0
  ok_split wC_ok1 with hsp1 hpop1 hax1 h01 h41 hww1 hr1
  obtain ⟨hpops, hkeep⟩ := exit_regs hw hbp
  refine walk_then hp wC hwf (by walk_ret) hpc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ ?_, trivial⟩
  · have hn : LogBelow.resM d = none := by
      rcases hr : LogBelow.resM d with _ | K
      · rfl
      · have h1 : E.regs .rax = BitVec.ofNat 64 1 := by
          show reg st.data .rax = _
          rw [hax, hr]
          rfl
        have h : (SBool.not (SBool.cmp .eq .W32 (.reg .rax) (.lit 1))).eval E = true := hc1.1
        rw [errC32 (v := 1) (by decide) h1] at h
        exact absurd h (by decide)
    have hsp1' : rspOf st1.data = R 112 m := (hm1.regs .rsp _ hsp0).trans (ptr0 rfl)
    have hdi1 : reg st1.data .rdi = R 112 m + BitVec.ofNat 64 16 := (hm1.regs .rdi _ hdi0).trans (eval_ptr rfl 16)
    have hbx1 : reg st1.data .rbx = outOf m := (hm1.regs .rbx _ hbx0).trans (ptr0 rfl)
    have hbp1 : reg st1.data .rbp = reg m .rbp := (hm1.regs .rbp _ hbp0).trans hbp
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 112 m) 48) := by
      have h := hm1.sameOutside_range hwf hww0 (r := 0) (sz := 136) (lo := 0) (hi := 48) rfl (hFn.mono (by decide))
        (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hFm1 : Mapped st1.data.dmem (R 112 m) 136 := hFm.of_kept hk1
    have hw1 : WordsAt st1.data.dmem (R 112 m) (ws m) := hw.keep hf1 fun p hp i hi => ws_not48 hpre hp hi
    have htag1 := (hm1.loadSym hwf (r := 0) (o := 16) (n := 4) rfl (by decide) (by decide)).1
    rw [htag0] at htag1
    have eW : (W 16 st1.data).toNat = (rspOf m).toNat - 112 - (stack + 16) := by
      unfold W
      rw [hsp1', toNat_below (x := R 112 m) (c := stack + 16) (by rw [hR]; omega_only [sp]), hR]
    have e16 := frame_off hpre (o := 16) (by decide)
    have h1 : (W 536 m).toNat ≤ (W 16 st1.data).toNat := by rw [hW, eW]; omega_only [sp]
    have h2 : (W 16 st1.data).toNat + (stack + 24) ≤ (W 536 m).toNat + (stack + 432) := by
      rw [hW, eW]; omega_only [sp]
    have hP : ExecFault.Pre st1.data := by
      obtain ⟨hwm, hwn⟩ := part_ok hWm (hpre.wNw.mono (by omega_only [])) hk1 h1 h2
      obtain ⟨-, hfn⟩ := frame_ok hpre (Kept.refl _) (o := 16) (n := 56) (by decide) (by decide)
      have hfm : Mapped st1.data.dmem (R 112 m + BitVec.ofNat 64 16) 56 :=
        mapped_sub hFm1 hFn (by rw [e16, hR]; omega_only [sp]) (by rw [e16, hR]; omega_only [sp])
      refine ⟨⟨by rw [hsp1', hR]; omega_only [sp], hwm, hwn,
        (ExecDlogAt.apart_in hpre.wG.symm h1 (by omega_only [h2])).symm, hm1.df.trans (hdf.trans hpre.df)⟩, ?_, ?_,
        ?_, ?_⟩
      · unfold ExecFault.fOf; rw [hdi1]; exact hfm
      · unfold ExecFault.fOf; rw [hdi1]; exact hfn
      · unfold ExecFault.fOf Apart; rw [hdi1, e16, eW]; omega_only [sp]
      · unfold ExecFault.fOf; rw [hdi1]; exact frame_apart hpre hpre.wG (o := 16) (n := 56) (by decide) (by decide)
    refine call_leaf hpc1 hfault hP fun st2 hpc2 hsp2 hq => ?_
    obtain ⟨hp0, h16, hF, hadd, hcp, hfr, hsv⟩ := hq
    have hk2 : Kept st1.data.dmem st2.data.dmem := hsv.2.1
    have hFm2 : Mapped st2.data.dmem (R 112 m) 136 := hFm1.of_kept hk2
    have hOm2 : Mapped st2.data.dmem (outOf m) 16 := (hOm.of_kept hk1).of_kept hk2
    have hw2 : WordsAt st2.data.dmem (R 112 m) (ws m) := hw1.keep hfr fun p hp j hj hx => by
      obtain ⟨o1, o2⟩ := ws_off hp
      have e := frame_off hpre (o := p.1 + j) (by omega_only [o2, hj])
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      rcases hx with hx | hx | hx
      · exact RustAlloc.not_fresh hF (hFm1 _ (by omega_only [o2, hj])) hx
      · exact not_inRange_of_apart (i := p.1 + j) hFG hFn base_nw (by omega_only [o2, hj]) hx
      · rw [inRange_iff (x := W 16 st1.data) (n := stack + 16) (by rw [eW]; omega_only [sp, ht]), e,
          eW] at hx
        omega_only [hx, o1, sp]
    refine Eventually.mono (tailD hp hpre hpc2 (hsp2.trans (by rw [hsp1'])) ((hsv.1 .rbx rfl).trans hbx1)
      ((hsv.1 .rbp rfl).trans hbp1) hw2 (hsv.2.2.trans (hm1.df.trans hdf)) hFm2 hOm2)
      fun st3 ⟨hpc3, hsp3, hw0, hw8, hf3, hk3, hcs3, hdf3⟩ => ⟨hpc3, hsp3, ⟨fun K hK => absurd (hn.symm.trans hK)
        (by simp), fun _ => ?_⟩, hcs3, hdf3⟩
    have hfresh : ∀ q, (st1.data.dmem.get? q).isSome → q ≠ reg st2.data .rax := fun q hq he => by
      have := hF.2.1 0 (by decide)
      rw [BitVec.add_zero, ← he] at this
      rw [this] at hq
      exact absurd hq (by decide)
    have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q :=
      live_eq hf1 fun _ hi h => not_inRange_of_apart (hFG.symm.mono (Nat.le_refl _) (by decide)) base_nw
        (hFn.mono (by decide)) hi h
    have hlv3 : ∀ q, live st3.data.dmem q = live st2.data.dmem q :=
      live_eq hf3 fun _ hi h => not_inRange_of_apart hpre.oG.symm base_nw hpre.oNw hi h
    have hc3 : ∀ i < 56, st2.data.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) =
        st1.data.dmem.get? (R 112 m + BitVec.ofNat 64 (16 + i)) := fun i hi => by
      rw [hcp i hi]
      unfold ExecFault.fOf
      rw [hdi1, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hbox2 : BoxD st.data.dmem st2.data.dmem (reg st2.data .rax) 3 := by
      refine ⟨hp0, h16, KWordAt.fresh_of hk1 hF, hadd.1, ?_⟩
      rw [KWordAt.wordN_copy (mapped_sub hFm1 hFn (by rw [e16, hR]; omega_only [sp])
        (by rw [e16, hR]; omega_only [sp])) hc3]
      exact wordN_eq htag1
    have hbm : (st2.data.dmem.get? (reg st2.data .rax)).isSome := by
      have := hbox2.2.2.1.2.2.1 0 (by decide)
      rwa [BitVec.add_zero] at this
    refine ⟨hw0, ?_, ?_, hk1.trans (hk2.trans hk3), fun q hq => ?_⟩
    · rw [hw8]
      exact ExecDlogAt.BoxD.keep hbox2 hf3 (fun i hi h => ExecDlogAt.notIn_fresh hbox2.2.2.1 hOm hi h) hk3
        ((hlv3 _).trans rfl)
    · refine ((hf1.trans hfr).trans hf3).mono fun q h => ?_
      rcases h with (h | h | h | h) | h
      · exact .inl (inWin' hpre (o := 0) (n := 48) (by decide) (by rwa [BitVec.add_zero]))
      · obtain ⟨e, hlt⟩ := Dlog.inRange_at h
        rw [e]
        exact .inr (.inr (.inr (ExecDlogAt.none_of_kept hk1 (hF.2.1 _ hlt))))
      · exact .inr (.inr (.inl h))
      · refine .inl ?_
        rw [inRange_iff (x := W 16 st1.data) (n := stack + 16) (by rw [eW]; omega_only [sp, ht]),
          eW] at h
        rw [inRange_iff (x := W 536 m) (n := stack + 536) (by rw [hW]; omega_only [sp, ht]), hW]
        omega_only [h, sp]
      · exact .inr (.inl h)
    · rw [hlv3, hadd.2 q (hfresh q (hk1 q hq)), hlv1]
  · rcases hr : LogBelow.resM d with _ | K
    · have h0 : E.regs .rax = BitVec.ofNat 64 0 := by
        show reg st.data .rax = _
        rw [hax, hr]
        rfl
      have h : (SBool.not (SBool.cmp .eq .W32 (.reg .rax) (.lit 1))).eval E = false := hc1.1
      rw [errC32 (v := 0) (by decide) h0] at h
      exact absurd h (by decide)
    have hK : K < 2 ^ 28 := by
      have h := resM_lt hr
      unfold LogBelow.bndL at h
      rw [hcall.rdx] at h
      exact h
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (outOf m) 8) := by
      have h := hm1.sameOutside_range hwf hww1 (r := 1) (sz := 16) (lo := 0) (hi := 8) rfl
        (hpre.oNw.mono (by decide)) (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hw0 : wordN st1.data.dmem (outOf m) 4 = 0 := by
      have h := (hm1.loadSym hwf (r := 1) (o := 0) (n := 4) rfl (by decide) (by decide)).1
      rw [h01, BitVec.add_zero] at h
      exact wordN_eq h
    have hw4 : wordN st1.data.dmem (outOf m + BitVec.ofNat 64 4) 4 = BitVec.ofNat 64 K := by
      have h := (hm1.loadSym hwf (r := 1) (o := 4) (n := 4) rfl (by decide) (by decide)).1
      rw [h41] at h
      rw [wordN_eq h]
      show UnOp.apply .trunc .W32 (reg st.data .rdx) = _
      rw [hdxK K hr, trunc32_small (by omega_only [hK])]
    exact ⟨exit_ret (r := 0) rfl hFm (o := 112) (by decide) (hw (112, word m.dmem (rspOf m)) (by simp [ws])) hpc1,
      exit_rsp hm1 rfl hsp1 (k := 120) (by rw [← r_add 112 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      ⟨fun K' hK' => by
        obtain rfl := Option.some.inj (hr.symm.trans hK')
        exact ⟨hw0, hw4, hf1⟩, fun h => absurd (hr.symm.trans h) (by simp)⟩,
      exit_saved hm1 rfl hFm hpop1 hpops hkeep, hm1.df.trans hdf⟩

end

end

end X86.Pilot.ExecLogAt
