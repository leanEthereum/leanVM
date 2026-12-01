module

public import X86.Pilot.ExecDlogAtEnd

/-!
# `cpu::execute::dlog_at`: from `dlog`'s return

`dlog`'s `Option<u128>` in the frame at 8: `Some` copied into the result (`Ok`), `None` boxed by `fault` as
`Fault::NotAGPower` (tag 3) and passed on (`tailD`).
-/

namespace X86.Pilot.ExecDlogAt

open X86.Sym X86.Code.F.Execute_dlog_at_8e8a41e6 X86.Alloc X86.AllocModel X86.Pilot.MallocKit

@[expose] public section

section
variable [XHostV] [AllocModel]

omit [XHostV] in
theorem y_chg {m : MachineData} {d : DataMem} {q : BitVec 64} (h : Y m d q) : Chg m q ∨ d.get? q = none := by
  rcases h with h | h | h | h
  · exact .inl (.inl (.inl h))
  · exact .inl (.inl (.inr (.inl h)))
  · exact .inl (.inl (.inr (.inr (.inl h))))
  · exact .inr h

/-- The result's tag byte. -/
def someS : SBool := .cmp .eq .W8 (.bin .and .W8 (Sym.load 0 8 1) (.lit 1)) (.lit 0)

/-- **Back from `dlog`**: `Ok(a << 17 | j)` or `Fault::NotAGPower`. -/
theorem tailC {k : Nat} (hp : Placed code k)
    (hfault : Spec (Labels.label WordAt.faultL) ExecFault.Pre ExecFault.Post) {m : MachineData} (hpre : Pre m)
    (hc : cD m < 2 ^ 28) (hhi : hiD m = 0) {st : MachineState} (hpc : st.pc = Host.addrOf (k + 31))
    (hsp : rspOf st.data = R 112 m + BitVec.ofNat 64 8) (hbx : reg st.data .rbx = outOf m)
    (hbp : reg st.data .rbp = R 112 m + BitVec.ofNat 64 8) (hcf : CallFrame m (R 112 m) (ws m) st.data)
    (hres : Dlog.ResIs st.data.dmem (R 112 m + BitVec.ofNat 64 8) (Dlog.dlogM (loD m) (nbD m)))
    (hg : G m (Chg m) st.data.dmem) (hgp : GPost m st.data.dmem) (hb2 : Box2 m st.data.dmem) :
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
  let E := Env.ofMachine st.data [(R 112 m, 144), (outOf m, 32)] (fun _ => 0) (Host.addrOf (k + 46)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, ⟨hOm, hpre.oNw⟩, trivial⟩
    (.cons (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hFO)
      (.cons (fun _ hx => absurd hx List.not_mem_nil) .nil))
  have hm : Match E SC st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hsp.trans (eval_ptr rfl 8).symm, hbx.trans (ptr0 rfl).symm, hbp.trans (eval_ptr rfl 8).symm, trivial⟩
    trivial trivial trivial
  have h8m := (frame_ok hpre hg.kp (o := 8) (n := 8) (by decide) (by decide)).1
  have hbyte : ∀ v, v < 2 → word st.data.dmem (R 112 m + BitVec.ofNat 64 8) = BitVec.ofNat 64 v →
      someS.eval E = decide (v = 0) := fun v hv h =>
    someC hv ((load_eqN (r := 0) rfl hFm (by decide)).trans (wordN1 h8m hv h))
  ok_split wC_ok0 with hdi0 hsp0 hbx0 htag0 hww0 hr0
  ok_split wC_ok1 with hsp1 hpop1 hax1 h01 h161 h241 hww1 hr1
  obtain ⟨hpops, hkeep⟩ := exit_regs hcf
  refine walk_then hp wC hwf (by walk_ret) hpc hm ⟨fun st1 ⟨hm1, hc1, hpc1⟩ => ?_,
    fun st1 ⟨hm1, hc1, hpc1⟩ => .done _ ?_, trivial⟩
  · rcases hd : Dlog.dlogM (loD m) (nbD m) with _ | ⟨a, j⟩
    · have hsp1' : rspOf st1.data = R 112 m := (hm1.regs .rsp _ hsp0).trans (ptr0 rfl)
      have hdi1 : reg st1.data .rdi = R 112 m + BitVec.ofNat 64 8 := (hm1.regs .rdi _ hdi0).trans (eval_ptr rfl 8)
      have hbx1 : reg st1.data .rbx = outOf m := (hm1.regs .rbx _ hbx0).trans (ptr0 rfl)
      have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 112 m) 40) := by
        have h := hm1.sameOutside_range hwf hww0 (r := 0) (sz := 144) (lo := 0) (hi := 40) rfl (hFn.mono (by omega))
          (by decide)
        simp only [BitVec.add_zero, Nat.sub_zero] at h
        exact h
      have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
      have hk1m : Kept m.dmem st1.data.dmem := hg.kp.trans hk1
      have hBm1 : Mapped st1.data.dmem (R 112 m) 144 := hFm.of_kept hk1
      have hcf1 : CallFrame m (R 112 m) (ws m) st1.data :=
        hcf.walk hm1 hwf hww0 (r := 0) (sz := 144) rfl rfl fun q hq hne => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl <;> exact absurd rfl hne
      have htag1 := (hm1.loadSym hwf (r := 0) (o := 8) (n := 4) rfl (by decide) (by decide)).1
      rw [htag0] at htag1
      have eW : (W 16 st1.data).toNat = (rspOf m).toNat - 112 - (stack + 16) := by
        unfold W
        rw [hsp1', toNat_below (x := R 112 m) (c := stack + 16) (by rw [hR]; omega), hR]
      have e8 : (R 112 m + BitVec.ofNat 64 8).toNat = (rspOf m).toNat - 104 := by
        rw [toNat_add_ofNat _ _ (by rw [hR]; omega), hR]
        omega
      have h1 : (W 400 m).toNat ≤ (W 16 st1.data).toNat := by rw [hW, eW]; omega
      have h2 : (W 16 st1.data).toNat + (stack + 24) ≤ (W 400 m).toNat + (stack + 432) := by rw [hW, eW]; omega
      have hP : ExecFault.Pre st1.data := by
        obtain ⟨hwm, hwn⟩ := part_ok hpre.wMap hpre.wNw hk1m h1 h2
        obtain ⟨hfm, hfn⟩ := frame_ok hpre hk1m (o := 8) (n := 56) (by decide) (by decide)
        refine ⟨⟨by rw [hsp1', hR]; omega, hwm, hwn, (apart_in hpre.wG.symm h1 h2).symm,
          hm1.df.trans (hcf.df.trans hpre.df)⟩, ?_, ?_, ?_, ?_⟩
        · unfold ExecFault.fOf; rw [hdi1]; exact hfm
        · unfold ExecFault.fOf; rw [hdi1]; exact hfn
        · unfold ExecFault.fOf Apart; rw [hdi1, e8, eW]; omega
        · unfold ExecFault.fOf; rw [hdi1]; exact frame_apart hpre hpre.wG (o := 8) (n := 56) (by decide) (by decide)
      refine call_leaf hpc1 hfault hP fun st2 hpc2 hsp2 hq => ?_
      obtain ⟨hp0, h16, hF, hadd, hcp, hfr, hsv⟩ := hq
      have hcf2 : CallFrame m (R 112 m) (ws m) st2.data := hcf1.call hsv hfr fun p hp j hj hx => by
        obtain ⟨o1, o2⟩ := ws_off hp
        have e : (R 112 m + BitVec.ofNat 64 (p.1 + j)).toNat = (rspOf m).toNat - 112 + (p.1 + j) := by
          rw [toNat_add_ofNat _ _ (by rw [hR]; omega), hR]
        rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
        rcases hx with hx | hx | hx
        · exact RustAlloc.not_fresh hF (hBm1 _ (by omega)) hx
        · exact not_inRange_of_apart (i := p.1 + j) hFG hFn base_nw (by omega) hx
        · rw [inRange_iff (x := W 16 st1.data) (n := stack + 16) (by rw [eW]; omega), e, eW] at hx
          omega
      have hfresh : ∀ q, (st.data.dmem.get? q).isSome → q ≠ reg st2.data .rax := fun q hq he => by
        have := hF.2.1 0 (by decide)
        rw [BitVec.add_zero, ← he] at this
        have h' := hk1 q hq
        rw [this] at h'
        exact absurd h' (by decide)
      have hlv1 : ∀ q, live st1.data.dmem q = live st.data.dmem q :=
        live_eq hf1 fun _ hi h => not_inRange_of_apart (hFG.symm.mono (Nat.le_refl _) (by omega)) base_nw
          (hFn.mono (by omega)) hi h
      have hl2 : ∀ q, (st.data.dmem.get? q).isSome → live st2.data.dmem q = live st.data.dmem q := fun q hq =>
        (hadd.2 q (hfresh q hq)).trans (hlv1 q)
      have hY : SameOutside st.data.dmem st2.data.dmem (Y m st.data.dmem) := (hf1.trans hfr).mono fun q h => by
        rcases h with h | h | h | h
        · exact .inl (inWin' hpre.sp hpre.wNw (o := 0) (n := 40) (by decide) (by decide) (by rwa [BitVec.add_zero]))
        · obtain ⟨e, hlt⟩ := Dlog.inRange_at h
          rw [e]
          exact .inr (.inr (.inr (none_of_kept hk1 (hF.2.1 _ hlt))))
        · exact .inr (.inr (.inl h))
        · exact .inl (w16_aux hW eW hpre.sp ht h)
      have hk2 : Kept st.data.dmem st2.data.dmem := hk1.trans hsv.2.1
      have hg2 : G m (Chg m) st2.data.dmem :=
        hg.step hY (fun q h => y_chg h) (fun q h => .inl (.inr (.inr (.inr h)))) hk2 hl2
      have hc3 : ∀ i < 56, st2.data.dmem.get? (reg st2.data .rax + BitVec.ofNat 64 i) =
          st1.data.dmem.get? (R 112 m + BitVec.ofNat 64 (8 + i)) := fun i hi => by
        rw [hcp i hi]
        unfold ExecFault.fOf
        rw [hdi1, BitVec.add_assoc, ← BitVec.ofNat_add]
      have hbox : BoxD m.dmem st2.data.dmem (reg st2.data .rax) 3 := by
        refine ⟨hp0, h16, KWordAt.fresh_of hk1m hF, hadd.1, ?_⟩
        rw [KWordAt.wordN_copy (frame_ok hpre hk1m (o := 8) (n := 4) (by decide) (by decide)).1 hc3]
        unfold wordN
        rw [htag1]
        rfl
      exact tailD hp hpre hc hhi hd hpc2 (hsp2.trans (by rw [hsp1'])) ((hsv.1 .rbx rfl).trans hbx1) hcf2 hbox hg2 hg.kp
        hk2 hY hl2 hgp hb2
    · rw [hd] at hres
      obtain ⟨h0, -⟩ := hres
      have h : someS.eval E = true := hc1.1
      rw [hbyte 1 (by decide) h0] at h
      exact absurd h (by decide)
  · rcases hd : Dlog.dlogM (loD m) (nbD m) with _ | ⟨a, j⟩
    · rw [hd] at hres
      obtain ⟨h0, -⟩ := hres
      have h : someS.eval E = false := hc1.1
      rw [hbyte 0 (by decide) h0] at h
      exact absurd h (by decide)
    rw [hd] at hres
    obtain ⟨h1w, -, h16w, h24w⟩ := hres
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (outOf m) 32) := by
      have h := hm1.sameOutside_range hwf hww1 (r := 1) (sz := 32) (lo := 0) (hi := 32) rfl hpre.oNw (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h
      exact h
    have hl1 := live_out hpre hf1
    obtain ⟨hgp', -⟩ := gkeep hpre (hpre.gMap.of_kept hg.kp) hgp hb2 (hf1.mono fun q h => .inr (.inl h)) hl1
    have hw0 : word st1.data.dmem (outOf m) = 0 := by
      have h := hm1.word hwf (r := 1) (o := 0) (by rw [hr1]; rfl) rfl (by decide)
      rw [BitVec.add_zero, h01] at h
      exact h
    have hw16 : word st1.data.dmem (outOf m + BitVec.ofNat 64 16) = (BitVec.ofNat 64 a <<< 17) ||| j := by
      rw [hm1.word hwf (r := 1) (o := 16) (by rw [hr1]; rfl) rfl (by decide), h161]
      show E.load 0 24 8 = _
      rw [load_eq (r := 0) rfl hFm (by decide)]
      rw [← add_ofNat_add] at h16w
      exact h16w
    have hw24 : word st1.data.dmem (outOf m + BitVec.ofNat 64 24) = BitVec.ofNat 64 a >>> 47 := by
      rw [hm1.word hwf (r := 1) (o := 24) (by rw [hr1]; rfl) rfl (by decide), h241]
      show E.load 0 32 8 = _
      rw [load_eq (r := 0) rfl hFm (by decide)]
      rw [← add_ofNat_add] at h24w
      exact h24w
    have hres : ResD m st1.data.dmem := ⟨fun h => absurd h (by omega), fun _ h => absurd hhi h,
      fun _ _ a' j' h' => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hd.symm.trans h'))
        exact ⟨hw0, hw16, hw24⟩,
      fun _ _ h' => absurd (hd.symm.trans h') (by simp)⟩
    exact ⟨exit_ret (r := 0) rfl hFm (o := 112) (by decide) (hcf.word_at (by simp [ws])) hpc1,
      exit_rsp hm1 rfl hsp1 (k := 120) (by rw [← r_add 112 m, BitVec.add_assoc, ← BitVec.ofNat_add]),
      hres, hgp', (hg.so.trans hf1).mono fun q h => h.elim id fun h => .inl (.inr (.inl h)),
      fun q hq => (hl1 q (hg.kp q hq)).trans (hg.lv q hq), exit_saved hm1 rfl hFm hpop1 hpops hkeep,
      hcf.kept.trans (hm1.kept hwf), hm1.df.trans hcf.df⟩

end

end

end X86.Pilot.ExecDlogAt
