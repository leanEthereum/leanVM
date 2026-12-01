module

public import X86.Pilot.BitsBaseF

/-!
# `cpu::execute::bits_base`: `run_at`'s bounds check

`tailT`: at directive 28, EAX the start `s` and EBP `len`: `Ok(s)` for `s + len ≤ MAX_CELLS`, else `fault` boxes
`Fault::OutOfMemory` (tag 6) and `tailF` passes it on.
-/

namespace X86.Pilot.BitsBase

open X86.Sym X86.Code.F.Execute_bits_base_be8da4c4 X86.Alloc X86.AllocModel X86.Pilot.MallocKit
open X86.Pilot.ExecDlogAt (BoxD)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- **The bounds check**: `Ok(s)` or `Fault::OutOfMemory`, against the machine at the check. -/
theorem tailT {k : Nat} (hp : Placed code k)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post) {m : MachineData} (hpre : Pre m)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 28)) (hsp : rspOf st.data = R 112 m + BitVec.ofNat 64 24)
    (hbx : reg st.data .rbx = outOf m) {s : Nat} (hs : s < 2 ^ 33) (hax : reg st.data .rax = BitVec.ofNat 64 s)
    (hbp : reg st.data .rbp = lenW m) (hw : WordsAt st.data.dmem (R 112 m) (ws m)) (hks : KS m st.data)
    (hdf : st.data.df = m.df) (hWm : Mapped st.data.dmem (W 648 m) (stack + 688))
    (hOm : Mapped st.data.dmem (outOf m) 16) :
    Eventually stepX (fun st' => st'.pc = retOf m ∧ rspOf st'.data = rspOf m + 8#64 ∧
      (s + lenOf m ≤ 2 ^ 28 → OkOut m st.data.dmem st'.data.dmem s) ∧
      (2 ^ 28 < s + lenOf m → OomOut m st.data.dmem st'.data.dmem) ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg m r) ∧ st'.data.df = m.df) st := by
  obtain ⟨hR, hW, ht⟩ := geo hpre.sp hpre.wNw
  have sp := hpre.sp
  obtain ⟨hFn, -, hFG⟩ := places hpre
  have hFm : Mapped st.data.dmem (R 112 m) 152 := by
    have := (frame_ok hpre.sp hpre.wNw hWm (o := 0) (n := 152) (by decide) (by decide)).1
    rwa [BitVec.add_zero] at this
  have hl := len_lt hpre
  let E := Env.ofMachine st.data [(R 112 m, 152), (outOf m, 16)] (fun _ => 0) (Host.addrOf (k + 36)).toBitVec
  have hwf : E.WF := env_wf hpre hFm hOm rfl
  have hm : Match E ST st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hsp.trans (eval_ptr rfl 24).symm, hbx.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  have hcnd : (SBool.cmp .ult .W64 (.bin .add .W64 (.reg .rax) (t32 .rbp)) (.lit 268435457)).eval E =
      decide (s + lenOf m < 268435457) := runC hs hax hbp hl
  ok_split wT_ok0 with hsp0 hpop0 h00 h40 hww0 hr0
  ok_split wT_ok1 with hdi1 hsp1 hbx1 hbp1 h61 hww1 hk31 hr1
  refine walk_then hp wT hwf (by walk_ret) hpc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => ?_, trivial⟩
  · have hc : s + lenOf m < 268435457 := by
      have h : (SBool.cmp .ult .W64 (.bin .add .W64 (.reg .rax) (t32 .rbp)) (.lit 268435457)).eval E = true := hc1.1
      rw [hcnd] at h
      exact of_decide_eq_true h
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (outOf m) 8) := by
      have h := hm1.sameOutside_range hwf hww0 (r := 1) (sz := 16) (lo := 0) (hi := 8) rfl
        (hpre.oNw.mono (by decide)) (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hw0 : wordN st1.data.dmem (outOf m) 4 = 0 := by
      have h := (hm1.loadSym hwf (r := 1) (o := 0) (n := 4) rfl (by decide) (by decide)).1
      rw [h00, BitVec.add_zero] at h
      exact ExecLogAt.wordN_eq h
    have hw4 : wordN st1.data.dmem (outOf m + BitVec.ofNat 64 4) 4 = BitVec.ofNat 64 s := by
      have h := (hm1.loadSym hwf (r := 1) (o := 4) (n := 4) rfl (by decide) (by decide)).1
      rw [h40] at h
      rw [ExecLogAt.wordN_eq h]
      show UnOp.apply .trunc .W32 (reg st.data .rax) = _
      rw [hax, ExecLogAt.trunc32_small (by omega_only [hc])]
    exact ⟨exit_ret (r := 0) rfl hFm (o := 112) (by decide) (hw (112, word m.dmem (rspOf m)) (by simp [ws])) hpc1,
      exit_rsp hm1 rfl hsp0 (k := 120) (by rw [← r_add 112 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      fun _ => ⟨hw0, hw4, hf1.mono fun _ h => .inr h, hm1.kept hwf⟩,
      fun h => absurd hc (by omega_only [h]), exit_saved hm1 rfl hFm hpop0 (pops_ok hw) hks, hm1.df.trans hdf⟩
  · have hc : 2 ^ 28 < s + lenOf m := by
      have h : (SBool.cmp .ult .W64 (.bin .add .W64 (.reg .rax) (t32 .rbp)) (.lit 268435457)).eval E = false := hc1.1
      rw [hcnd] at h
      have := of_decide_eq_false h
      omega_only [this]
    have hsp1' : rspOf st1.data = R 112 m + BitVec.ofNat 64 16 := (hm1.regs .rsp _ hsp1).trans (eval_ptr rfl 16)
    have hdi1' : reg st1.data .rdi = R 112 m + BitVec.ofNat 64 32 := (hm1.regs .rdi _ hdi1).trans (eval_ptr rfl 32)
    have hbx1' : reg st1.data .rbx = outOf m := (hm1.regs .rbx _ hbx1).trans (ptr0 rfl)
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 112 m + BitVec.ofNat 64 16) 20) := by
      have h := hm1.sameOutside_range hwf hww1 (r := 0) (sz := 152) (lo := 16) (hi := 36) rfl
        (hFn.mono (by decide)) (by decide)
      simp only [Nat.reduceSub] at h
      exact h
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hFm1 : Mapped st1.data.dmem (R 112 m) 152 := hFm.of_kept hk1
    have e16 := frame_off hpre.sp hpre.wNw (o := 16) (by decide)
    have e32 := frame_off hpre.sp hpre.wNw (o := 32) (by decide)
    have hw1 : WordsAt st1.data.dmem (R 112 m) (ws m) := hw.keep hf1 fun p hp i hi hx => by
      obtain ⟨o1, o2⟩ := ws_off hp
      have e := frame_off hpre.sp hpre.wNw (o := p.1 + i) (by omega_only [o2, hi])
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      rw [inRange_iff (x := R 112 m + BitVec.ofNat 64 16) (n := 20) (by rw [e16]; omega_only [sp, ht]), e, e16] at hx
      omega_only [hx, o1, sp]
    have htag1 := (hm1.loadSym hwf (r := 0) (o := 32) (n := 4) rfl (by decide) (by decide)).1
    rw [h61] at htag1
    have eW : (W 16 st1.data).toNat = (rspOf m).toNat - 112 - stack := by
      unfold W
      rw [hsp1', toNat_below (x := R 112 m + BitVec.ofNat 64 16) (c := stack + 16) (by rw [e16]; omega_only [sp]), e16]
      omega_only [sp]
    obtain ⟨hfm, hfn⟩ := frame_ok hpre.sp hpre.wNw (hWm.of_kept hk1) (o := 32) (n := 56) (by decide) (by decide)
    have hP : ExecFault.Pre st1.data := by
      have h1 : (W 648 m).toNat ≤ (W 16 st1.data).toNat := by rw [hW, eW]; omega_only [sp]
      have h2 : (W 16 st1.data).toNat + (stack + 24) ≤ (W 648 m).toNat + (stack + 688) := by
        rw [hW, eW]; omega_only [sp]
      obtain ⟨hwm, hwn⟩ := part_ok hWm hpre.wNw hk1 h1 h2
      refine ⟨⟨by rw [hsp1', e16]; omega_only [sp], hwm, hwn,
        (ExecDlogAt.apart_in hpre.wG.symm h1 (by omega_only [h2])).symm, hm1.df.trans (hdf.trans hpre.df)⟩, ?_, ?_,
        ?_, ?_⟩
      · unfold ExecFault.fOf; rw [hdi1']; exact hfm
      · unfold ExecFault.fOf; rw [hdi1']; exact hfn
      · unfold ExecFault.fOf Apart; rw [hdi1', e32, eW]; omega_only [sp]
      · unfold ExecFault.fOf; rw [hdi1']
        exact frame_apart hpre.sp hpre.wNw hpre.wG (o := 32) (n := 56) (by decide) (by decide)
    refine call_leaf hpc1 hfault hP fun st2 hpc2 hsp2 hq => ?_
    obtain ⟨hp0, h16, hF, hadd, hcp, hfr, hsv⟩ := hq
    have hk2 : Kept st1.data.dmem st2.data.dmem := hsv.2.1
    have hFm2 : Mapped st2.data.dmem (R 112 m) 152 := hFm1.of_kept hk2
    have hOm2 : Mapped st2.data.dmem (outOf m) 16 := (hOm.of_kept hk1).of_kept hk2
    have hw2 : WordsAt st2.data.dmem (R 112 m) (ws m) := hw1.keep hfr fun p hp j hj hx => by
      obtain ⟨o1, o2⟩ := ws_off hp
      have e := frame_off hpre.sp hpre.wNw (o := p.1 + j) (by omega_only [o2, hj])
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      rcases hx with hx | hx | hx
      · exact RustAlloc.not_fresh hF (hFm1 _ (by omega_only [o2, hj])) hx
      · exact not_inRange_of_apart (i := p.1 + j) hFG hFn base_nw (by omega_only [o2, hj]) hx
      · rw [inRange_iff (x := W 16 st1.data) (n := stack + 16) (by rw [eW]; omega_only [sp, ht]), e,
          eW] at hx
        omega_only [hx, o1, sp]
    have hks2 : KS m st2.data := (hks.walk hm1 hk31).call hsv.1
    refine Eventually.mono (tailF hp hpre hpc2 (hsp2.trans (by rw [hsp1', BitVec.add_assoc]; rfl))
      ((hsv.1 .rbx rfl).trans hbx1') hw2 hks2 (hsv.2.2.trans (hm1.df.trans hdf)) hFm2 hOm2)
      fun st3 ⟨hpc3, hsp3, hw0, hw8, hf3, hk3, hcs3, hdf3⟩ => ⟨hpc3, hsp3, fun h => absurd hc (by omega_only [h]),
        fun _ => ?_, hcs3, hdf3⟩
    have hfresh : ∀ q, (st1.data.dmem.get? q).isSome → q ≠ reg st2.data .rax := fun q hq he => by
      have := hF.2.1 0 (by decide)
      rw [BitVec.add_zero, ← he] at this
      rw [this] at hq
      exact absurd hq (by decide)
    have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q :=
      live_eq hf1 fun _ hi h => not_inRange_of_apart
        (frame_apart hpre.sp hpre.wNw hpre.wG (o := 16) (n := 20) (by decide) (by decide)).symm base_nw
        (frame_ok hpre.sp hpre.wNw hWm (o := 16) (n := 20) (by decide) (by decide)).2 hi h
    have hlv3 : ∀ q, live st3.data.dmem q = live st2.data.dmem q :=
      live_eq hf3 fun _ hi h => not_inRange_of_apart hpre.oG.symm base_nw hpre.oNw hi h
    have hc3 : ∀ i < 56, st2.data.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) =
        st1.data.dmem.get? (R 112 m + BitVec.ofNat 64 (32 + i)) := fun i hi => by
      rw [hcp i hi]
      unfold ExecFault.fOf
      rw [hdi1', BitVec.add_assoc, ← BitVec.ofNat_add]
    have hbox2 : BoxD st.data.dmem st2.data.dmem (reg st2.data .rax) 6 := by
      refine ⟨hp0, h16, KWordAt.fresh_of hk1 hF, hadd.1, ?_⟩
      rw [KWordAt.wordN_copy (mapped_sub hFm1 hFn (by rw [e32, hR]; omega_only [sp])
        (by rw [e32, hR]; omega_only [sp])) hc3]
      exact ExecLogAt.wordN_eq htag1
    refine ⟨hw0, ?_, ?_, hk1.trans (hk2.trans hk3), fun q hq => ?_⟩
    · rw [hw8]
      exact ExecDlogAt.BoxD.keep hbox2 hf3 (fun i hi h => ExecDlogAt.notIn_fresh hbox2.2.2.1 hOm hi h) hk3
        ((hlv3 _).trans rfl)
    · refine ((hf1.trans hfr).trans hf3).mono fun q h => ?_
      rcases h with (h | h | h | h) | h
      · exact .inl (inWb hpre.sp hpre.wNw (o := 16) (n := 20) (by decide) h)
      · obtain ⟨e, hlt⟩ := Dlog.inRange_at h
        rw [e]
        exact .inr (.inr (.inr (ExecDlogAt.none_of_kept hk1 (hF.2.1 _ hlt))))
      · exact .inr (.inr (.inl h))
      · refine .inl ?_
        unfold Wb
        rw [inRange_iff (x := W 16 st1.data) (n := stack + 16) (by rw [eW]; omega_only [sp, ht]),
          eW] at h
        rw [inRange_iff (x := W 648 m) (n := stack + 648) (by rw [hW]; omega_only [sp, ht]), hW]
        omega_only [h, sp]
      · exact .inr (.inl h)
    · rw [hlv3, hadd.2 q (hfresh q (hk1 q hq)), hlv1]

end

end

end X86.Pilot.BitsBase
