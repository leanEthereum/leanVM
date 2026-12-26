module

public import ProverAsm.Runtime.LibcWitness.Alloc

/-!
# `realloc` and `posix_memalign` meet their contracts

`realloc_spec`: `realloc(p, n)` reads the old block's size `n0` from its header, allocates `n`
bytes by the core and, on success, copies the old block's first `min n0 n` bytes by a tail call of
`memcpy`. The old block stays where it was, no longer live; the runtime does not take its bytes
back.

`posixMemalign_spec`: an alignment above 16 fails with `ENOMEM` (12); otherwise the core's block,
aligned to 16, is stored at `out`.
-/

namespace ProverAsm.Runtime.LibcWitness

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Mem ProverAsm.Runtime

public section

theorem bytesOf_congr' {d d' : DataMem} {a : BitVec 64} {n : Nat}
    (h : ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) :
    NativeRustcX64.bytesOf d' a n = NativeRustcX64.bytesOf d a n :=
  List.map_congr_left fun i hi => by rw [h i (List.mem_range.mp hi)]

theorem inRange_mono {q p : BitVec 64} {l n : Nat} (h : InRange q l p) (hl : l ≤ n) :
    InRange q n p := by
  unfold InRange at h ⊢
  omega

section
variable [Host] {k B S : Nat}

/-- **`realloc` meets its contract**, for the witness's runtime, with `memcpy`'s contract. -/
theorem realloc_spec (hp : Placed libc k) (hdf : DfKept)
    (hmemcpy : Spec (Kraken.label! "memcpy") MemcpyPre MemcpyPost) : ReallocSpec (wrt B) S := by
  intro σ n0
  refine spec_df' hdf (fun _ h => h.2.2.2.2.2.2) fun m ⟨hpre, hlive, hmap, hnw, _, hpos, _⟩ => ?_
  have hstk0 := stackOk_zero hpre.1
  obtain ⟨h, hi⟩ := hpre.2.1
  obtain ⟨a1, -, hhdr, -⟩ := hi.live _ hlive
  have a1' : 0x10000010 + 16 ≤ (reg m .rdi).toNat := a1
  have hn0 : n0 < 2 ^ 64 := by
    have e : wordOf m.dmem (reg m .rdi - 8#64) 8 = n0 := hhdr.2
    rw [← e]
    exact wordOf_lt _ _
  rw [lbl hp (i := 37) rfl]
  let p := reg m .rdi
  let env := Env.ofMachine m [(p - 8#64, 8)]
  have hp8 : (p - 8#64).toNat = p.toNat - 8 := by
    show (reg m .rdi - 8#64).toNat = (reg m .rdi).toNat - 8
    bv_omega
  have hwf : env.WF := Env.wf_of ⟨⟨hhdr.1, by unfold NoWrap; rw [hp8]; omega⟩, trivial⟩
    (List.pairwise_singleton _ _)
  have hm : Match env sHdr m := match_ofMachine ⟨rfl, trivial⟩
    ⟨by simp [Sym.eval, Env.base_ofMachine_eq, p, BitVec.sub_add_cancel], trivial⟩ trivial trivial
    trivial
  refine exec_then (blk hp rfl (by simp [re0])) e_re0 hwf (fun _ h => nomatch h) hm
    fun st1 hm1 hpc1 => ?_
  simp only [PcOk] at hpc1
  rw [lbl hp (i := 23) rfl] at hpc1
  have hload : env.load 0 0 8 = BitVec.ofNat 64 n0 := load_of_wordAt (by
    rw [Env.base_ofMachine _ _ _ _ rfl, Env.ofMachine_mem0, BitVec.add_zero]
    exact hhdr)
  have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq hwf rfl
  have hs1 : Saved m st1.data := Match.saved hm hm1 hwf rfl (by decide)
  have hsp1 : reg st1.data .rsp = rspOf m := Match.reg_eq hm hm1 rfl rfl
  have hmin : ∀ r : Reg64, st1.data.regs.get64 r = (Sym.ite
      ((SBool.cmp .ult .W64 (.load 0 0 8) (.reg .rsi)).not.and
        (SBool.cmp .eq .W64 (.load 0 0 8) (.reg .rsi)).not) (.reg .rsi) (.load 0 0 8)).eval env →
      (st1.data.regs.get64 r).toNat = min n0 (reg m .rsi).toNat := by
    intro r hr
    rw [hr]
    simp only [Sym.eval, SBool.eval, CmpOp.apply, low_W64, hload, env, Env.ofMachine_regs]
    have hn : (BitVec.ofNat 64 n0).toNat = n0 := by rw [BitVec.toNat_ofNat]; omega
    by_cases hc : n0 < (reg m .rsi).toNat ∨ n0 = (reg m .rsi).toNat
    · have : (!(BitVec.ofNat 64 n0).ult (reg m .rsi) && !(BitVec.ofNat 64 n0 == reg m .rsi)) =
          false := by
        rcases hc with hc | hc
        · simp [BitVec.ult, hn, hc]
        · have : BitVec.ofNat 64 n0 = reg m .rsi := BitVec.eq_of_toNat_eq (by rw [hn]; exact hc)
          simp [this]
      rw [this]
      simp only [Bool.false_eq_true, ite_false, hn]
      omega
    · have : (!(BitVec.ofNat 64 n0).ult (reg m .rsi) && !(BitVec.ofNat 64 n0 == reg m .rsi)) =
          true := by
        have h1 : ¬ n0 < (reg m .rsi).toNat := fun h => hc (.inl h)
        have h2 : BitVec.ofNat 64 n0 ≠ reg m .rsi := fun h => hc (.inr (by rw [← h, hn]))
        simp [BitVec.ult, hn, h1, h2]
      rw [this]
      simp only [ite_true]
      show (reg m .rsi).toNat = _
      omega
  have hr10 : (reg st1.data .r10).toNat = min n0 (reg m .rsi).toNat := hmin .r10 (hm1.regs .r10 _ rfl)
  have hr91 : reg st1.data .r9 = p := by
    show st1.data.regs.get64 .r9 = _
    rw [hm1.regs .r9 _ rfl]
    simp [Sym.eval, Env.base_ofMachine_eq, env, BitVec.sub_add_cancel]
  have hrdi1 : reg st1.data .rdi = reg m .rsi := hm1.regs .rdi _ rfl
  have hr81 : (reg st1.data .r8).toNat = 2 := by
    show (st1.data.regs.get64 .r8).toNat = _
    rw [hm1.regs .r8 _ rfl]
    rfl
  refine Eventually.bind (core hp hpre hpc1 hd1 (by rw [hrdi1]; exact hpos))
    fun st3 ⟨hpc3, hk3, hres⟩ => ?_
  rw [hrdi1] at hres
  refine disp hp hpc3 (by rw [hk3.r8, hr81]) fun st4 hpc4 hk4 ha4 hd4 => ?_
  have hs4 := hs1.trans (hk3.saved.trans hk4.saved)
  have hsp4 : reg st4.data .rsp = rspOf m := hk4.rsp.trans (hk3.rsp.trans hsp1)
  refine run0 hp (i := 38) rfl (by simp [re1]) e_re1 (fun _ h => nomatch h) hpc4
    fun st5 hm5 hpc5 => ?_
  have hd5 := (hm5.dmem_eq (Env.wf_nil _) rfl).trans hd4
  have hs5 := hs4.trans (Match.saved (match_nil _) hm5 (Env.wf_nil _) rfl (by decide))
  have hsp5 : reg st5.data .rsp = rspOf m := (Match.reg_eq (match_nil _) hm5 rfl rfl).trans hsp4
  have ha5 : reg st5.data .rax = reg st3.data .rax := (Match.reg_eq (match_nil _) hm5 rfl rfl).trans ha4
  have hpc5 := pc_cond (P := reg st3.data .rax = 0) hpc5 (by
    rw [eval_test_self]
    simp only [Sym.eval, Env.ofMachine_regs]
    rw [show st4.data.regs.get64 .rax = reg st3.data .rax from ha4, Bool.eq_iff_iff, beq_iff_eq,
      decide_eq_true_iff]
    rfl)
  by_cases h0 : reg st3.data .rax = 0
  · rw [ite_eq_left h0, lbl hp (i := 40) rfl] at hpc5
    have hd3 : st3.data.dmem = m.dmem := by
      rcases hres with ⟨_, h⟩ | hA
      · exact h
      · exact absurd h0 hA.ne
    refine Eventually.mono (ret0 hp (i := 40) rfl (by simp [re3]) e_re3 rfl rfl rfl (by decide) hpc5
      hstk0 hsp5 (hd5.trans hd3)) fun st6 ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, ?_⟩
    exact ⟨σ, .inl ⟨by rw [h4, ha5, h0], rtPost_same hpre (hs5.trans h5) h3 _, rfl⟩, holeKept_of_eq h3⟩
  rw [ite_eq_right h0] at hpc5
  obtain ⟨h0', -⟩ | hA := hres
  · exact absurd h0' h0
  generalize hn : (reg m .rsi).toNat = n at hA hr10
  generalize hqd : reg st3.data .rax = q at hA ha5 h0
  have hmn : min n0 n ≤ n := Nat.min_le_right _ _
  have hmn0 : min n0 n ≤ n0 := Nat.min_le_left _ _
  refine run0 hp (i := 39) rfl (by simp [re2]) e_re2 (fun _ h => nomatch h) hpc5
    fun st6 hm6 hpc6 => ?_
  simp only [PcOk] at hpc6
  have hd6 : st6.data.dmem = st3.data.dmem := (hm6.dmem_eq (Env.wf_nil _) rfl).trans hd5
  have hs6 := hs5.trans (Match.saved (match_nil _) hm6 (Env.wf_nil _) rfl (by decide))
  have hsp6 : reg st6.data .rsp = rspOf m := (Match.reg_eq (match_nil _) hm6 rfl rfl).trans hsp5
  have hdi6 : reg st6.data .rdi = q := by
    show st6.data.regs.get64 .rdi = _
    rw [hm6.regs .rdi _ rfl]
    exact ha5
  have hsi6 : reg st6.data .rsi = p := by
    show st6.data.regs.get64 .rsi = _
    rw [hm6.regs .rsi _ rfl]
    show st5.data.regs.get64 .r9 = _
    rw [Match.reg_eq (r := .r9) (match_nil _) hm5 rfl rfl]
    show reg st4.data .r9 = _
    rw [hk4.r9, hk3.r9, hr91]
  have hdx6 : (reg st6.data .rdx).toNat = min n0 n := by
    show (st6.data.regs.get64 .rdx).toNat = _
    rw [hm6.regs .rdx _ rfl]
    show (st5.data.regs.get64 .r10).toNat = _
    rw [Match.reg_eq (r := .r10) (match_nil _) hm5 rfl rfl]
    show (reg st4.data .r10).toNat = _
    rw [hk4.r10, hk3.r10, hr10]
  have hslot := slot_same hpre hA.same
  have hnotown : ∀ i < n0, ¬ σ.own (p + BitVec.ofNat 64 i) := hpre.2.2.1.1 _ hlive
  have hpsame : ∀ i < n0, st3.data.dmem.get? (p + BitVec.ofNat 64 i) =
      m.dmem.get? (p + BitVec.ofNat 64 i) := fun i hi => hA.same _ (hnotown i hi)
  have hpre6 : MemcpyPre st6.data := by
    refine ⟨StackOk.of_kept hstk0 hsp6 (fun p hp' => by rw [hd6]; exact hA.kept p hp'), ?_, ?_, ?_,
      ?_, ?_, ?_⟩ <;> simp only [hdi6, hdx6, hsi6]
    · rw [hd6]
      exact fun i hi => hA.mapped i (by omega)
    · rw [hd6]
      exact fun i hi => hA.kept _ (hmap i (by omega))
    · have := hA.nowrap
      unfold NoWrap at this ⊢
      omega
    · unfold NoWrap at hnw ⊢
      exact Nat.le_trans (Nat.add_le_add_left hmn0 _) hnw
    · by_cases hz : min n0 n = 0
      · rw [hz]
        unfold Apart
        omega
      · exact apart_of_disjoint (by have := hA.nowrap; unfold NoWrap at this ⊢; omega)
          (by unfold NoWrap at hnw ⊢; exact Nat.le_trans (Nat.add_le_add_left hmn0 _) hnw)
          (by omega)
          fun i hi j hj he => hnotown j (by omega) (he ▸ hA.own i (by omega))
    · rw [show rspOf st6.data = rspOf m from hsp6]
      exact hA.apart_slot' hpre hmn
  refine Eventually.mono (Spec.apply hmemcpy hpc6 hpre6) fun st7 ⟨h1, h2, h3⟩ => ?_
  obtain ⟨h3a, h3b, h3c, h3d⟩ := h3
  have hret : retOf st6.data = retOf m := retOf_eq hsp6 (by rw [hd6]; exact hslot)
  have hs7 : Saved m st7.data := hs6.trans h3d
  have hsame7 : ∀ p', ¬ InRange q n p' → st7.data.dmem.get? p' = st3.data.dmem.get? p' :=
    fun p' hp' => by
      rw [h3c p' (by simp only [hdi6, hdx6]; exact fun h => hp' (inRange_mono h hmn)), hd6]
  have hk37 : Kept st3.data.dmem st7.data.dmem := fun p' hp' => h3d.2 p' (by rw [hd6]; exact hp')
  refine ⟨by rw [h1, hret], by rw [h2, show rspOf st6.data = rspOf m from hsp6], ?_⟩
  rw [show reg st7.data .rax = q from h3a.trans hdi6]
  have hsub : ((q, n) :: σ.live.erase (p, n0)).Sublist (grant σ q n).live :=
    List.erase_sublist.cons_cons _
  obtain ⟨h', hi'⟩ := hA.inv
  refine ⟨⟨(grant σ q n).own, (q, n) :: σ.live.erase (p, n0), σ.tls, σ.thr, σ.arg⟩, .inr ⟨hA.ne,
    ⟨savedOff_of_saved hs7,
      ⟨h', (hi'.frame fun p' hp' => hsame7 p' hp'.2.1).sub fun _ hb => hsub.subset hb⟩,
      LiveApart.kept (liveApart_sub hA.apart hsub) hk37,
      fun p' hp' => ?_, fun _ h => .inl h.1, gotSlots_sub (hA.got_frame hsame7) hsub, rfl, rfl⟩, hA.handed hpre _ hk37,
    fun j hj _ => aligned16 hA.al hj, ?_, rfl⟩, hA.holeKept fun p' hu => hsame7 p'
      (not_inRange_of_unm hA.mapped (by rw [hA.unm p' hu]; exact hu))⟩
  · have hno : ¬ σ.own p' := fun h => hp' (.inl h)
    rw [hsame7 p' (fun hr => hno (hA.inRange_own hr))]
    exact hA.same p' hno
  · have := h3b
    simp only [hdi6, hdx6, hsi6, hd6] at this
    rw [bytesOf_congr' fun i hi => hpsame i (by omega)] at this
    exact this

/-- **`posix_memalign` meets its contract**, for the witness's runtime. -/
theorem posixMemalign_spec (hp : Placed libc k) (hdf : DfKept) : PosixMemalignSpec (wrt B) S := by
  intro σ
  refine spec_df' hdf (fun _ h => h.2) fun m hm => ?_
  obtain ⟨⟨hpre, ⟨ka, hka, ha⟩, hmo, hno, hout, hga, hpos⟩, -⟩ := hm
  have hstk0 := stackOk_zero hpre.1
  rw [lbl hp (i := 41) rfl]
  refine run0 hp rfl (by simp [pm0]) e_pm0 (fun _ h => nomatch h) rfl fun st1 hm1 hpc1 => ?_
  have hd1 : st1.data.dmem = m.dmem := hm1.dmem_eq (Env.wf_nil _) rfl
  have hs1 : Saved m st1.data := Match.saved (match_nil _) hm1 (Env.wf_nil _) rfl (by decide)
  have hsp1 : reg st1.data .rsp = rspOf m := Match.reg_eq (match_nil _) hm1 rfl rfl
  have hrax1 : reg st1.data .rax = 12#64 := hm1.regs .rax _ rfl
  have h12 : (12#64 : BitVec 64).setWidth 32 ≠ 0 := fun h => by
    have := congrArg BitVec.toNat h
    simp at this
  have hpc1 := pc_cond (P := 16 < (reg m .rsi).toNat) hpc1 (by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, Env.ofMachine_regs]
    rw [toNat_eq_iff]
    simp only [BitVec.toNat_ofNat]
    by_cases h : 16 < (m.regs.get64 .rsi).toNat
    · simp [h, show ¬ (m.regs.get64 .rsi).toNat < 16 by omega,
        show (m.regs.get64 .rsi).toNat ≠ 16 by omega]
    · simp only [h, decide_false]
      simp
      omega)
  by_cases hbig : 16 < (reg m .rsi).toNat
  · rw [ite_eq_left hbig, lbl hp (i := 46) rfl] at hpc1
    refine Eventually.mono (ret0 hp (i := 46) rfl (by simp [pm5]) e_pm5 rfl rfl rfl (by decide)
      hpc1 hstk0 hsp1 hd1) fun st2 ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, σ, .inr ⟨(by rw [h4, hrax1]; exact h12), rtPost_same hpre (hs1.trans h5) h3 _, rfl⟩,
        holeKept_of_eq h3⟩
  rw [ite_eq_right hbig] at hpc1
  have hk4 : ka ≤ 4 := by
    apply Classical.byContradiction
    intro hk
    have : 2 ^ 5 ≤ 2 ^ ka := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  refine run0 hp rfl (by simp [pm1]) e_pm1 (fun _ h => nomatch h) hpc1 fun st2 hm2 hpc2 => ?_
  simp only [PcOk] at hpc2
  rw [lbl hp (i := 23) rfl] at hpc2
  have hd2 := (hm2.dmem_eq (Env.wf_nil _) rfl).trans hd1
  have hs2 := hs1.trans (Match.saved (match_nil _) hm2 (Env.wf_nil _) rfl (by decide))
  have hsp2 : reg st2.data .rsp = rspOf m := (Match.reg_eq (match_nil _) hm2 rfl rfl).trans hsp1
  have hrdi2 : reg st2.data .rdi = reg m .rdx := by
    show st2.data.regs.get64 .rdi = _
    rw [hm2.regs .rdi _ rfl]
    exact Match.reg_eq (r := .rdx) (match_nil _) hm1 rfl rfl
  have hr92 : reg st2.data .r9 = reg m .rdi := by
    show st2.data.regs.get64 .r9 = _
    rw [hm2.regs .r9 _ rfl]
    exact Match.reg_eq (r := .rdi) (match_nil _) hm1 rfl rfl
  have hr82 : (reg st2.data .r8).toNat = 3 := by
    show (st2.data.regs.get64 .r8).toNat = _
    rw [hm2.regs .r8 _ rfl]
    rfl
  refine Eventually.bind (core hp hpre hpc2 hd2 (by rw [hrdi2]; exact hpos))
    fun st3 ⟨hpc3, hk3, hres⟩ => ?_
  rw [hrdi2] at hres
  refine disp hp hpc3 (by rw [hk3.r8, hr82]) fun st4 hpc4 hk4' ha4 hd4 => ?_
  have hs4 := hs2.trans (hk3.saved.trans hk4'.saved)
  have hsp4 : reg st4.data .rsp = rspOf m := hk4'.rsp.trans (hk3.rsp.trans hsp2)
  refine run0 hp (i := 43) rfl (by simp [pm2]) e_pm2 (fun _ h => nomatch h) hpc4
    fun st5 hm5 hpc5 => ?_
  have hd5 := (hm5.dmem_eq (Env.wf_nil _) rfl).trans hd4
  have hs5 := hs4.trans (Match.saved (match_nil _) hm5 (Env.wf_nil _) rfl (by decide))
  have hsp5 : reg st5.data .rsp = rspOf m := (Match.reg_eq (match_nil _) hm5 rfl rfl).trans hsp4
  have ha5 : reg st5.data .rax = reg st3.data .rax :=
    (Match.reg_eq (match_nil _) hm5 rfl rfl).trans ha4
  have hpc5 := pc_cond (P := reg st3.data .rax = 0) hpc5 (by
    rw [eval_test_self]
    simp only [Sym.eval, Env.ofMachine_regs]
    rw [show st4.data.regs.get64 .rax = reg st3.data .rax from ha4, Bool.eq_iff_iff, beq_iff_eq,
      decide_eq_true_iff]
    rfl)
  by_cases h0 : reg st3.data .rax = 0
  · rw [ite_eq_left h0, lbl hp (i := 45) rfl] at hpc5
    have hd3 : st3.data.dmem = m.dmem := by
      rcases hres with ⟨_, h⟩ | hA
      · exact h
      · exact absurd h0 hA.ne
    refine run0 hp (i := 45) rfl (by simp [pm4]) e_pm4 (fun _ h => nomatch h) hpc5
      fun st6 hm6 hpc6 => ?_
    simp only [PcOk] at hpc6
    have hrax6 : reg st6.data .rax = 12#64 := hm6.regs .rax _ rfl
    refine Eventually.mono (ret0 hp (i := 46) rfl (by simp [pm5]) e_pm5 rfl rfl rfl (by decide)
      hpc6 hstk0 ((Match.reg_eq (match_nil _) hm6 rfl rfl).trans hsp5)
      ((hm6.dmem_eq (Env.wf_nil _) rfl).trans (hd5.trans hd3)))
      fun st7 ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, σ, .inr ⟨(by rw [h4, hrax6]; exact h12),
        rtPost_same hpre ((hs5.trans (Match.saved (match_nil _) hm6 (Env.wf_nil _) rfl
          (by decide))).trans h5) h3 _, rfl⟩, holeKept_of_eq h3⟩
  rw [ite_eq_right h0] at hpc5
  obtain ⟨h0', -⟩ | hA := hres
  · exact absurd h0' h0
  generalize hqd : reg st3.data .rax = q at hA ha5 h0
  let out := reg m .rdi
  have hr95 : reg st5.data .r9 = out := by
    show st5.data.regs.get64 .r9 = _
    rw [Match.reg_eq (r := .r9) (match_nil _) hm5 rfl rfl]
    show reg st4.data .r9 = _
    rw [hk4'.r9, hk3.r9, hr92]
  let env := Env.ofMachine st5.data [(out, 8)]
  have hwf : env.WF := Env.wf_of ⟨⟨fun i hi => by
      rw [Env.ofMachine_mem0, hd5]
      exact hA.kept _ (hmo i hi), hno⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env sOut st5.data := match_ofMachine ⟨rfl, trivial⟩
    ⟨by simp [Sym.eval, Env.base_ofMachine_eq]; exact hr95, trivial⟩ trivial trivial trivial
  refine exec_at (blk hp rfl (by simp [pm3])) e_pm3 hwf (fun _ h => nomatch h) hpc5 hm
    fun st6 hm6 hpc6 => ?_
  simp only [PcOk] at hpc6
  rw [lbl hp (i := 46) rfl] at hpc6
  have hs6 := hs5.trans (Match.saved hm hm6 hwf rfl (by decide))
  have hsp6 : reg st6.data .rsp = rspOf m := (Match.reg_eq hm hm6 rfl rfl).trans hsp5
  have hrax6 : reg st6.data .rax = 0 := hm6.regs .rax _ rfl
  have hw : WordAt st6.data.dmem out 8 q.toNat := by
    have hb := hm6.bytesAt_write (r := 0) (o := 0) (n := 8) (b := out) (sz := 8) rfl (by omega)
      (fun i hi' => findWrite_head hi')
    simp only [BitVec.add_zero] at hb
    refine (congrArg (WordAt _ _ 8) ?_).mp (wordAt_of_byteOf hb)
    show (st5.data.regs.get64 .rax).toNat = _
    rw [show st5.data.regs.get64 .rax = q from ha5]
  have hno' := hno
  unfold NoWrap at hno'
  have hst6 : ∀ p, ¬ InRange out 8 p → st6.data.dmem.get? p = st3.data.dmem.get? p := by
    intro p hp'
    rw [hm6.get?_mem0 hwf, Env.ofMachine_mem0, hd5]
    rintro ⟨w, hw', b, sz, hb, hb1, hb2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw'
    subst hw'
    cases hb
    exact hp' ((inRange_iff hno').mpr ⟨by simpa using hb1, by simpa using hb2⟩)
  have houtOwn : ∀ p, InRange out 8 p → ¬ σ.own p ∧ ¬ scratchRet m S p := by
    intro p hp'
    have e : p = out + BitVec.ofNat 64 (p - out).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      bv_omega
    rw [e]
    exact hout _ (by unfold InRange at hp'; omega)
  have hslot : ∀ i < 8, st6.data.dmem.get? (rspOf m + BitVec.ofNat 64 i) =
      m.dmem.get? (rspOf m + BitVec.ofNat 64 i) := fun i hi => by
    rw [hst6 _ (fun hr => (houtOwn _ hr).2 (slot_scratchRet hpre.1 hi))]
    exact slot_same hpre hA.same i hi
  refine Eventually.mono (ret1 hp (i := 46) rfl (by simp [pm5]) e_pm5 rfl rfl rfl (by decide) hpc6
    hstk0 hsp6 hslot) fun st7 ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, ?_⟩
  have hs7 := hs6.trans h5
  have hk37 : Kept st3.data.dmem st7.data.dmem := fun p hp' => by
    rw [h3]
    exact hm6.kept hwf p (by rw [Env.ofMachine_mem0, hd5]; exact hp')
  refine ⟨grant σ q (reg m .rdx).toNat, .inl ⟨(by rw [h4, hrax6]; rfl), q,
    ⟨savedOff_of_saved hs7, (wrt B).inv_frame _ _ _ hA.inv fun p hp' => by
      rw [h3, hst6 p (fun hr => (houtOwn p hr).1 hp'.1)], LiveApart.kept hA.apart hk37,
      fun p hp' => ?_, fun _ h => .inl h.1,
      GotSlots.frame hA.got fun l hl i hi => by rw [h3, hst6 _ (hga l hl i hi)], rfl, rfl⟩,
    fun _ h => .inl h.1, by rw [h3]; exact hw, hA.handed hpre _ hk37, ?_, rfl⟩,
    hA.holeKept fun p hu => by rw [h3, hst6 p (not_inRange_of_unm hmo hu)]⟩
  · have hno2 : ¬ σ.own p := fun h => hp' (.inl h)
    have hni : ¬ InRange out 8 p := fun h => hp' (.inr (.inr (.inl h)))
    rw [h3, hst6 p hni]
    exact hA.same p hno2
  · rw [ha]
    exact aligned16 hA.al hk4

end

end

end ProverAsm.Runtime.LibcWitness
