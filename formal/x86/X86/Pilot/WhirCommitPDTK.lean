module

public import X86.Pilot.WhirCommitPDTKit9
public import X86.Pilot.WhirCommitPDTB2
public meta import X86.Code.F.Whir_commit_words
public meta import X86.Sym

/-!
# `commit_words`: the runs' `free`

`tK`: from `D413`, `z413` (an empty runs' `Vec` refuted), `free` of the runs' block (`tq_free`), `z417`, to `L421`.
-/

namespace X86.Pilot.WhirCommit

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Whir_commit_words X86.Pilot.WhirCommitPDTWalks

@[expose] public section

section
variable [XHost] [AllocModel]

/-- **The runs' `free`**: `z413`, `free`, `z417`. -/
theorem tK {SX k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hSX : 296 ≤ SX) (hS : stack + 304 ≤ SX) {m : MachineData} (hpre : Pre SX m) {p q : BitVec 64}
    {st : MachineState} (hD : D413 SX k m p q st) : Eventually stepX (L421 SX k m) st := by
  have g := geo hpre (by omega)
  have hb := hD.tb
  have hk := hb.fx.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre (by omega) hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have hz0 : (B0 m).toNat % 2 ^ 4 = 0 := by omega_only [g.hB, g.sp, hpre.al]
  have hrsp : rspOf st.data = B0 m + BitVec.ofNat 64 16 := hD.rsp.trans (G_B0 m)
  have tn := tnum hpre hb.sl
  have hrcl := tn.rcl
  obtain ⟨-, -, hcw57⟩ := slab_lt hpre hb.sl
  have hrc0 := hb.rc0
  let E := Env.ofMachine st.data [(B0 m, 1168)] (fun _ => 0) (Host.addrOf (k + 417)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E U0 st.data := by match_with using [U0] [hrsp] [hz0]
  ok_split z413_ok with k0 rdi0 rsp0 r80 r140 mem0 rg0 cs1 k1 rdi1 rsp1 ret1 ww1 rg1
  wc_open hp z413 hwf hD.pc hm [] as st1 hm1 hc1 hpc1
  · -- no runs: refuted
    exfalso
    have h : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0)).eval E = true := hc1.1
    simp only [SBool.eval, Sym.eval, show E.regs .rbx = _ from hD.rbx, CmpOp.apply, BinOp.apply, low_W64, ext_W64,
      BitVec.and_self, beq_iff_eq] at h
    have := congrArg BitVec.toNat h
    rw [tnl (by omega), tnl (by decide)] at this
    omega
  · -- the runs' `free`
    obtain ⟨hb1, hf1⟩ := TB.walk hpre (by omega) hb hm1 hwf ww1 rfl rfl rfl (by decide)
    have hk1 := hm1.kept hwf
    have hcs1 : ∀ r, calleeSaved r = true → st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr =>
      reg_cs hm1 cs1 hr
    have hqn := hb1.qb.nw
    have hkm := hb1.fx.cf.kept
    refine tq_free hpre hSX hS hfree hb1.toTQ0 hpc1 ((reg_of hm1 rsp1).trans (eval_ptr (sz := 1168) rfl 8)) hb1.qb
      (by omega) (by rw [reg_of hm1 rdi1]; exact hD.r14) fun st' hpc' hsp' hcf' hf' hk' hlv' hcs hrgF => ?_
    have nIn : ∀ {b' : BitVec 64} {k' : Nat}, Apart q (16 * (argsOf m).rc) b' k' → NoWrap b' k' →
        ∀ i < k', ¬InRange q (16 * (argsOf m).rc) (b' + BitVec.ofNat 64 i) := fun {b' k'} hA hnb i hi => by
      have := Apart.notIn hA hqn hnb (o := 0) (w := k') (Nat.le_refl _) (by omega) hi
      rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this
    have hRm : ∀ x, InRange q (16 * (argsOf m).rc) x → m.dmem.get? x = none := fun x hi => by
      have hnw := hqn
      unfold NoWrap at hnw
      rw [inRange_iff hnw] at hi
      have := hb1.qb.fresh (x.toNat - q.toNat) (by omega)
      rwa [show q + BitVec.ofNat 64 (x.toNat - q.toNat) = x by
        apply BitVec.eq_of_toNat_eq; rw [toNat_add_ofNat _ _ (by omega)]; omega] at this
    have hXl : ∀ l : List Nat, l.all (fun o => decide (o + 8 ≤ 864)) = true → ∀ x,
        (InRange q (16 * (argsOf m).rc) x ∨ LoW SX m st1.data.dmem x) → Xf SX m x ∧ NotW l m st1.data.dmem x :=
      fun l hl8 x hx => hx.elim (fun h' => notTQ_blk hpre (by omega) hb1.mf hl8 hb1.qb hb1.qL hb1.qR h')
        (fun h' => notTQ_lo hpre (by omega) hkm hb1.mf hl8 h')
    have hq2 := hb1.toTQ0.keepR hpre (by omega) hcf' hf' hk' hlv' hRm (nIn hb1.qp hb1.cb.db.nw)
      (nIn hb1.qL hb1.mf.lb.nw) (fun h0 => nIn (hb1.qR h0) (hb1.mf.rbk h0).nw) (hXl tq0W (by decide)) hrgF
    have htt2 := tt_keep hpre (by omega) hb1.tt hf' fun x hx => (hXl tqW (by decide) x hx).2
    have hfw : ∀ o, o ∈ tqW → fw m st'.data.dmem o = fw m st.data.dmem o := fun o ho =>
      (tq_fw hpre (by omega) (by decide) hf' (fun x hx => (hXl tqW (by decide) x hx).2) (.inl ho)).trans
        (tq_fw hpre (by omega) (by decide) hf1 (fun x hx => (notTQ_lim hpre (by omega) hb.mf (by decide) hx).2)
          (.inl ho))
    -- `z417`
    obtain ⟨hBm2, -⟩ := frame_ok hpre (by omega) hq2.fx.cf.kept
    have hrsp2 : rspOf st'.data = B0 m + BitVec.ofNat 64 16 := hsp'.trans (G_B0 m)
    let E2 := Env.ofMachine st'.data [(B0 m, 1168)] (fun _ => 0) 0
    have hwf2 : E2.WF := by env_with [⟨hBm2, hBn⟩] [hBn']
    have hm2 : Match E2 U0 st'.data := by match_with using [U0] [hrsp2] [hz0]
    ok_split z417_ok with k2 rdi2 rsp2 r82 r142 mem2 rg2
    wc_open hp z417 hwf2 hpc' hm2 [] as st3 hm3 hc3 hpc3
    obtain ⟨hq3, hf3⟩ := TQ0.walk hpre (by omega) hq2 hm3 hwf2 z417_ww0 rfl rfl rfl rfl
    have hkp : ∀ r, r ∈ [Reg64.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r9, .r10, .r11, .r12, .r13, .r15] →
        st3.data.regs.get64 r = st'.data.regs.get64 r := fun r hr => reg_all hm3 k2 hr
    have e15 : st3.data.regs.get64 .r15 = p := by
      rw [hkp .r15 (by simp), hcs .r15 rfl, hcs1 .r15 rfl]; exact hD.rk.r15
    have hf3w : ∀ o, o + 8 ≤ 1152 → fw m st3.data.dmem o = fw m st'.data.dmem o := fun o ho =>
      fw_keep hf3 fun j hj ⟨r, hr, _⟩ => absurd hr List.not_mem_nil
    have hcn := cwN hpre
    have hcw : CwP m p st3.data.dmem (argsOf m).cwT :=
      ((hD.cw.keep hpre hb.cb.db.nw hf1 fun x hx => lim_notBlk hpre (by omega) hb.cb.db
        (by have := hcn.c0; have := hcn.it; omega) (l := []) rfl hx).keep hpre hb.cb.db.nw hf' fun x hx =>
          hx.elim (fun h' hi => by
            have aqp := hb1.qp
            have hpn := hb1.cb.db.nw
            unfold Apart at aqp
            unfold NoWrap at hqn hpn
            rw [inRange_iff hqn] at h'
            rw [inRange_iff hpn] at hi
            omega) (fun h' => lo_notBlk hpre (by omega) hb1.cb.db (by have := hcn.c0; have := hcn.it; omega) h')).keep
        hpre hb.cb.db.nw hf3 fun x ⟨r, hr, _⟩ => absurd hr List.not_mem_nil
    have tl : ∀ {o : Nat} {v : BitVec 64}, (o, v) ∈ tT m → o + 8 ≤ 1168 → E2.load 0 o 8 = v :=
      fun h ho => tbl_load rfl hBm2 htt2 h ho
    refine .done _ ⟨hpc3, ⟨hq3.fx, hq3.mf, (reg_of hm3 rsp2).trans ((eval_ptr (sz := 1168) rfl 16).trans
      (G_B0 m).symm), hq3.nl, by rw [e15]; exact hq3.cb, ?_, by rw [reg_of hm3 r142]; rfl⟩, ?_, ?_,
      fun w hw => by rw [e15]; exact hcw w hw, ?_, ?_, ?_, ?_⟩
    · rw [hkp .r12 (by simp), hcs .r12 rfl, hcs1 .r12 rfl]; exact hD.rk.r12
    · rw [hf3w 304 (by omega), fwB]; exact htt2 (320, BitVec.ofNat 64 (argsOf m).rw) (by simp [tT, tT0])
    · rw [hf3w 208 (by omega), fwB]; exact htt2 (224, BitVec.ofNat 64 (argsOf m).split) (by simp [tT, tT0])
    · rw [reg_of hm3 rdi2]
      exact tl (v := BitVec.ofNat 64 ((argsOf m).ld - (argsOf m).split)) (by simp [tT, tT0]) (by omega)
    · rw [reg_of hm3 r82]; exact tl (v := BitVec.ofNat 64 (argsOf m).slab) (by simp [tT, tT0]) (by omega)
    · rw [hkp .rbp (by simp), hcs .rbp rfl, hcs1 .rbp rfl]; exact hD.rk.rbp
    · rw [hkp .r13 (by simp), hcs .r13 rfl, hcs1 .r13 rfl, hD.r13, hf3w 176 (by omega),
        hfw 176 (by simp [tqW, tq0W])]

/-- **`TopK`**: `tK`. -/
theorem topK {SX k : Nat} (hp : Placed code k) (hfree : Spec (Labels.label "free") FreePre FreePost)
    (hSX : 296 ≤ SX) (hS : stack + 304 ≤ SX) : TopK SX k :=
  fun _ _ _ hpre _ hD => tK hp hfree hSX hS hpre hD

end

end

end X86.Pilot.WhirCommit
