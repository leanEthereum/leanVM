module

public import X86.Pilot.AHxLimbDefs
public import X86.Pilot.KWordAt
public import X86.Pilot.ApplyHintArmPrint

/-!
# `apply_hint`, arm 13: through `word_at`

`stepW`: from the arm's label, `w466` (its `ud2` excluded by `1 <= len <= 2`) and `word_at(out = frame + 72, pages,
len, fp, value)`; `A480` is the point after it returns: on `c1 < 2^28` the cell's word in the frame (tag 0), else the
box (tag 1). As arm 14's `AHxInv.stepW`.
-/

namespace X86.Pilot.AHxLimb

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv
open X86.Pilot.PBits (MemAt WinN putsF putsF_le putsF_succ winN_call memEff_trans cstk8 effOf putOk)

@[expose] public section

theorem inF0 {m : MachineData} (hBn : NoWrap (R 208 m) 216) :
    ∀ q, InRange (R 208 m + BitVec.ofNat 64 160) 48 q → InRange (R 208 m) 216 q := fun q hq => by
  have e := frame_nat hBn (o := 160) (by decide)
  have hBn' := hBn
  unfold NoWrap at hBn'
  rw [X86.Sym.inRange_iff (by omega), e] at hq
  rw [X86.Sym.inRange_iff hBn']
  omega

/-- `w466`'s `ud2` condition is false for `1 <= len <= 2`. -/
theorem len_ok [Labels] {E : Env} {m : MachineData} (h : (Sym.load 1 12 4).eval E = lenW m) (h1 : 1 ≤ lenOf m)
    (h2 : lenOf m ≤ 2) : (SBool.not (SBool.cmp .ult .W32 (.un .trunc .W32 (.bin .add .W64 (.load 1 12 4)
      (.lit 18446744073709551615))) (.lit 2))).eval E = false := by
  show (!(CmpOp.apply .ult .W32 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64 ((Sym.load 1 12 4).eval E)
    (BitVec.ofNat 64 18446744073709551615))) (BitVec.ofNat 64 2))) = false
  rw [h]
  unfold lenOf at h1 h2
  rcases (show (lenW m).toNat = 1 ∨ (lenW m).toNat = 2 by omega) with e | e
  · rw [show lenW m = 1#64 from BitVec.eq_of_toNat_eq e]; decide
  · rw [show lenW m = 2#64 from BitVec.eq_of_toNat_eq e]; decide

variable [AllocModel]

/-- `put`'s window at the entry as numbers. -/
theorem geo8 {m : MachineData} (hM : MemAt (cStk - 8) m (MOf m)) :
    (W (cStk - 8) m).toNat = (rspOf m).toNat - (stack + 4088) ∧ stack + 4088 ≤ (rspOf m).toNat ∧
      (W (cStk - 8) m).toNat + (stack + 4096) ≤ 2 ^ 64 := by
  have hs := hM.stk
  have hsp := hs.sp
  have w := hs.wNw
  unfold NoWrap at w
  have hc : cStk = 4096 := rfl
  exact ⟨by rw [hs.nat.1, hc], by omega_only [hsp, hc], by omega_only [w, hc]⟩

variable [XHostV]

/-- Back from `word_at`. -/
structure A480 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 480)
  rsp : rspOf st.data = R 208 m + BitVec.ofNat 64 8
  r14 : reg st.data .r14 = R 208 m + BitVec.ofNat 64 72
  r12 : reg st.data .r12 = BitVec.ofNat 64 (fpOf m)
  r15 : reg st.data .r15 = baseOf m
  rbx : reg st.data .rbx = lenW m
  rbp : reg st.data .rbp = MOf m
  cf : CallFrame m (R 208 m) (ApplyHint.ws m) st.data
  ok : c1 m < 2 ^ 28 → word st.data.dmem (R 208 m + BitVec.ofNat 64 72) = 0 ∧
    word st.data.dmem (R 208 m + BitVec.ofNat 64 80) = (vE m).1 ∧
    word st.data.dmem (R 208 m + BitVec.ofNat 64 88) = (vE m).2 ∧ SameOutside m.dmem st.data.dmem (Win m)
  err : 2 ^ 28 ≤ c1 m → word st.data.dmem (R 208 m + BitVec.ofNat 64 72) = 1 ∧
    BoxW m st.data (word st.data.dmem (R 208 m + BitVec.ofNat 64 80)) 6

theorem stepW {k : Nat} (hp : Placed code k) (hwa : Spec (Labels.label KWordAt.waL) WordAt.Pre WordAt.Post)
    {m : MachineData} (hpre : ApplyHint.Pre m) (hb : BP m) {st : MachineState} (ha : ArmAt k 13 m st) :
    Eventually (stepX) (A480 k m) st := by
  have hs := hpre.stk
  obtain ⟨hR, hW, h0, w0⟩ := nats hs
  obtain ⟨hBm0, hBn⟩ := frame_ok hs
  have hM := mem8 hb.mem
  obtain ⟨g1, g2, g3⟩ := geo8 hM
  have hc : cStk = 4096 := rfl
  have hsg := hs.wG
  unfold Apart at hsg
  have hBm : Mapped st.data.dmem (R 208 m) 216 := hBm0.of_kept ha.cf.kept
  have hHm : Mapped st.data.dmem (reg m .rdi) 16 := hb.hMap.of_kept ha.cf.kept
  have hMm : Mapped st.data.dmem (MOf m) 24 := (hM.hMap.mono (by decide)).of_kept ha.cf.kept
  have hMn : NoWrap (MOf m) 24 := hM.hNw.mono (by decide)
  have fM : Apart (R 208 m) 216 (MOf m) 24 :=
    apart_symm ((LogBelow.apart_in hM.hW (b := R 208 m) (k := 216) (by rw [g1, hR]; omega_only [g2])
      (by rw [g1, hR]; omega_only [g2, hc])).mono (by decide) (Nat.le_refl _))
  have hfh := hb.fh
  have hhM : Apart (reg m .rdi) 16 (MOf m) 24 := hb.hM.mono (Nat.le_refl _) (by decide)
  let E := Env.ofMachine st.data [(R 208 m, 216), (reg m .rdi, 16), (MOf m, 24)] (fun _ => 0)
    (Host.addrOf (k + 480)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨⟨hBm, hBn⟩, ⟨hHm, hb.hNw⟩, ⟨hMm, hMn⟩, trivial⟩
    (.cons (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hfh
      · exact fM)
      (.cons (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hhM)
        (.cons (fun _ hx => absurd hx List.not_mem_nil) .nil)))
  have hm : Match E S466 st.data := match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
    ⟨ha.rsp.trans (eval_ptr rfl 8).symm, ha.r13.trans (ptr0 rfl).symm, ha.rbp.trans (ptr0 rfl).symm, trivial⟩
    trivial trivial trivial
  ok_split w466_ok with hbx hcx hdx hsi hdi hsp1 h8 h14 h15 h12 hbp1 h13 hra hww hrg
  have hHst : ∀ o, o + 4 ≤ 16 → wordN st.data.dmem (reg m .rdi + BitVec.ofNat 64 o) 4 =
      wordN m.dmem (reg m .rdi + BitVec.ofNat 64 o) 4 := fun o ho => ha.frame.wordN fun i hi hx => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    exact not_inRange_of_apart (apart_symm hfh) hb.hNw hBn (by omega) (inF0 hBn _ hx)
  have hlen : (Sym.load 1 12 4).eval E = lenW m := by
    show E.load 1 12 4 = _
    rw [load_eqN (r := 1) rfl hHm (by decide)]
    exact hHst 12 (by decide)
  walk_open hp w466 hwf ha.pc hm [] [] as st1 hm1 hc1 hpc1
  · exact absurd ((len_ok hlen hb.len1 hb.len2).symm.trans hc1.1) (by decide)
  have hk1 : Kept m.dmem st1.data.dmem := ha.cf.kept.trans (hm1.kept hwf)
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 208 m) 8) :=
    (frR hm1 hwf hww (r := 0) rfl rfl).mono fun q ⟨p, hp, h1, h2⟩ => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      subst hp
      unfold NoWrap at hBn
      rw [X86.Sym.inRange_iff (by omega)]
      dsimp only at h1 h2
      omega
  have hfm1 : SameOutside m.dmem st1.data.dmem (InRange (W 224 m) (stack + 224)) :=
    (ha.frame.trans hf1).mono fun q h => h.elim (inW hs (o := 160) (n := 48) (by decide)) (inW0 hs (by decide))
  have hfw1 : SameOutside m.dmem st1.data.dmem (Win m) := hfm1.mono fun q h => w224_win hM h
  have hcf1 : CallFrame m (R 208 m) (ApplyHint.ws m) st1.data :=
    ha.cf.walk hm1 hwf hww (r := 0) (sz := 216) rfl rfl fun q hq hne => absurd (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rw [hq]) hne
  have wn : NoWrap (W (cStk - 8) m) (stack + cStk) := by have h := hM.stk.wNw; rwa [cstk8] at h
  have hFst : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n → Apart a n (W (cStk - 8) m) (stack + cStk) →
      ∀ i < n, st1.data.dmem.get? (a + BitVec.ofNat 64 i) = m.dmem.get? (a + BitVec.ofNat 64 i) :=
    fun ha' hA i hi => hfw1 _ (not_inRange_of_apart hA ha' wn hi)
  have inF : ∀ q, InRange (R 208 m + BitVec.ofNat 64 160) 48 q → InRange (R 208 m) 216 q := fun q hq => by
    have e := frame_nat hBn (o := 160) (by decide)
    have hBn' := hBn
    unfold NoWrap at hBn'
    rw [X86.Sym.inRange_iff (by omega), e] at hq
    rw [X86.Sym.inRange_iff hBn']
    omega
  have hMst : ∀ o, o + 8 ≤ 24 → word st.data.dmem (MOf m + BitVec.ofNat 64 o) =
      word m.dmem (MOf m + BitVec.ofNat 64 o) := fun o ho => ha.frame.word fun i hi hx => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    exact not_inRange_of_apart (apart_symm fM) hMn hBn (by omega) (inF _ hx)
  have hsp1' : rspOf st1.data = R 208 m := by reg_fast [] []
  have hdi1 : reg st1.data .rdi = R 208 m + BitVec.ofNat 64 72 := by
    show st1.data.regs.get64 _ = _; reg_fast [] []
  have hsi1 : reg st1.data .rsi = word m.dmem (MOf m + BitVec.ofNat 64 8) := by
    show st1.data.regs.get64 _ = _
    rw [reg_of hm1 hsi]
    exact (load_eq (r := 2) rfl hMm (by decide)).trans (hMst 8 (by decide))
  have hdx1 : reg st1.data .rdx = word m.dmem (MOf m + BitVec.ofNat 64 16) := by
    show st1.data.regs.get64 _ = _
    rw [reg_of hm1 hdx]
    exact (load_eq (r := 2) rfl hMm (by decide)).trans (hMst 16 (by decide))
  have hval : (Sym.load 1 4 4).eval E = valOf m := by
    show E.load 1 4 4 = _
    rw [load_eqN (r := 1) rfl hHm (by decide)]
    exact hHst 4 (by decide)
  have hbase : (Sym.load 1 8 4).eval E = baseOf m := by
    show E.load 1 8 4 = _
    rw [load_eqN (r := 1) rfl hHm (by decide)]
    exact hHst 8 (by decide)
  have hfp : E.regs .r14 = UnOp.apply .trunc .W32 (reg m .rsi) := ha.r14
  have hfpv : (Sym.un .trunc .W32 (.reg .r14)).eval E = BitVec.ofNat 64 (fpOf m) := by
    simp only [Sym.eval, hfp, Store.trunc32]
    congr 1
    rw [BitVec.toNat_ofNat]
    unfold fpOf
    omega
  have hcx1 : reg st1.data .rcx = BitVec.ofNat 64 (fpOf m) := by
    show st1.data.regs.get64 _ = _; rw [reg_of hm1 hcx]; exact hfpv
  have h81 : reg st1.data .r8 = valOf m := by show st1.data.regs.get64 _ = _; rw [reg_of hm1 h8]; exact hval
  have hv32 : (valOf m).toNat < 2 ^ 32 := Print.wordN4_lt (hb.hMap.shift (o := 4) (n' := 4) (by decide))
  have hfp32 : fpOf m < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hcO : WordAt.cOf st1.data = c1 m := by
    unfold WordAt.cOf c1
    rw [hcx1, h81, BitVec.toNat_ofNat]
    omega
  have l96 : (W 96 st1.data).toNat = (rspOf m).toNat - 208 - (stack + 96) := by
    unfold W; rw [hsp1', toNat_below (by rw [hR]; omega_only [g2]), hR]
  have ai96 : ∀ {a : BitVec 64} {n : Nat}, Apart a n (W (cStk - 8) m) (stack + cStk) →
      Apart a n (W 96 st1.data) (stack + 104) := fun h =>
    LogBelow.apart_in h (by rw [l96, g1]; omega_only [g2]) (by rw [l96, g1]; omega_only [g2, hc])
  have hsrcF : c1 m < 2 ^ 28 → WordAt.srcC st1.data = srcE m ∧ WordAt.CellPre st1.data := fun hlt => by
    have cp := hb.cell hlt
    have hseg : WordAt.segC st1.data = segE m := by unfold WordAt.segC segE; rw [hcO]
    have hoff : WordAt.offC st1.data = offE m := by unfold WordAt.offC offE; rw [hcO]
    have hpage : WordAt.pageC st1.data = pageE m := by unfold WordAt.pageC pageE; rw [hseg, hsi1]
    have hlen : (reg st1.data .rdx).toNat = lenE m := by rw [hdx1]; rfl
    have hpw : ∀ o, o + 8 ≤ 24 → segE m < lenE m →
        word st1.data.dmem (pageE m + BitVec.ofNat 64 o) = word m.dmem (pageE m + BitVec.ofNat 64 o) :=
      fun o ho hl => by
        obtain ⟨-, pn, pW, -⟩ := cp.page hl
        exact word_congr fun i hi => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hFst pn pW _ (by omega)
    have hsrc : WordAt.srcC st1.data = srcE m := by
      unfold WordAt.srcC srcE
      rw [hseg, hpage, hoff, hlen]
      by_cases hl : segE m < lenE m
      · simp only [hl, ↓reduceIte]
        rw [hpw 8 (by decide) hl]
      · simp only [hl, ↓reduceIte]
    refine ⟨hsrc, hb.lab32, fun hl => ?_, by rw [hsrc]; exact cp.sMap.of_kept hk1, by rw [hsrc]; exact cp.sNw,
      by rw [hsrc]; exact ai96 cp.sW⟩
    rw [hseg, hlen] at hl
    obtain ⟨pm, pn, pW, po⟩ := cp.page hl
    rw [hpage, hoff, hpw 16 (by decide) hl]
    exact ⟨pm.of_kept hk1, pn, ai96 pW, po⟩
  have hP : WordAt.Pre st1.data := by
    refine ⟨⟨by rw [hsp1', hR]; omega_only [g2], mapped_sub (hM.stk.wMap.of_kept hk1) hM.stk.wNw
        (by rw [l96, g1]; omega_only [g2]) (by rw [l96, g1]; omega_only [g2, hc]),
        by unfold NoWrap; rw [l96]; omega_only [g2, g3, hc],
        apart_symm (LogBelow.apart_in (apart_symm hM.stk.wG) (by rw [l96, g1]; omega_only [g2])
          (by rw [l96, g1]; omega_only [g2, hc])), (hm1.df.trans ha.cf.df).trans hM.stk.df⟩, ?_, ?_, ?_, ?_,
      fun hlt => (hsrcF (by rw [← hcO]; exact hlt)).2⟩
    · unfold WordAt.outOf; rw [hdi1]
      exact (frame_part hBm0 hBn hk1 (o := 72) (n := 24) (by decide) (by decide)).1
    · unfold WordAt.outOf; rw [hdi1]
      exact (frame_part hBm0 hBn hk1 (o := 72) (n := 24) (by decide) (by decide)).2
    · unfold WordAt.outOf Apart; rw [hdi1, frame_nat hBn (by decide), l96]; omega_only [hR, g2]
    · unfold WordAt.outOf; rw [hdi1]
      exact apart_symm (LogBelow.apart_in (apart_symm hs.wG) (by rw [frame_nat hBn (by decide), hW, hR]; omega)
        (by rw [frame_nat hBn (by decide), hW, hR]; omega))
  have n96 : NoWrap (W 96 st1.data) (stack + 96) := by unfold NoWrap; rw [l96]; omega_only [g2, g3, hc]
  have h96W : ∀ q, InRange (W 96 st1.data) (stack + 96) q → Win m q := fun q h => by
    unfold Win
    rw [X86.Sym.inRange_iff wn]
    rw [X86.Sym.inRange_iff n96] at h
    rw [l96] at h
    rw [g1]
    omega_only [h, g2, hc]
  have hOW : ∀ q, InRange (R 208 m + BitVec.ofNat 64 72) 24 q → Win m q := fun q h =>
    w224_win hM (inW hs (o := 72) (n := 24) (by decide) h)
  have hBm1 : Mapped st1.data.dmem (R 208 m) 216 := hBm0.of_kept hk1
  have a80 : R 208 m + BitVec.ofNat 64 72 + BitVec.ofNat 64 8 = R 208 m + BitVec.ofNat 64 80 := by
    rw [BitVec.add_assoc]; rfl
  have a88 : R 208 m + BitVec.ofNat 64 72 + BitVec.ofNat 64 16 = R 208 m + BitVec.ofNat 64 88 := by
    rw [BitVec.add_assoc]; rfl
  refine CallFrame.step hcf1 hpc1 hwa hP (X := fun q => InRange (R 208 m + BitVec.ofNat 64 72) 24 q ∨
    InRange (W 96 st1.data) (stack + 96) q ∨ InRange base size q ∨ st1.data.dmem.get? q = none)
    (fun d' hq => ⟨?_, hq.2.2⟩) (fun p hp j hj hx => ?_) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · obtain ⟨hok, herr, -⟩ := hq
    by_cases hlt : WordAt.cOf st1.data < 2 ^ 28
    · obtain ⟨-, -, -, ofr⟩ := hok hlt
      unfold WordAt.outOf at ofr
      rw [hdi1] at ofr
      exact ofr.mono fun q h => h.elim .inl fun h => .inr (.inl h)
    · obtain ⟨-, -, -, bF, -, -, bfr⟩ := herr (Nat.le_of_not_lt hlt)
      unfold WordAt.outOf WordAt.box at bfr
      exact bfr.mono fun q h => by
        rcases h with h | h | h | h
        · exact .inl (by rwa [hdi1] at h)
        · obtain ⟨hk', he'⟩ := inRange_eq h
          rw [← he']
          exact .inr (.inr (.inr (bF.2.1 _ hk')))
        · exact .inr (.inr (.inl h))
        · exact .inr (.inl h)
  · obtain ⟨e, h1, h2⟩ := wnat hs hp hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    rcases hx with hx | hx | hx | hx
    · rw [X86.Sym.inRange_iff (by rw [frame_nat hBn (by decide)]; unfold NoWrap at hBn; omega), e,
        frame_nat hBn (by decide)] at hx
      omega
    · rw [X86.Sym.inRange_iff n96, e, l96] at hx
      omega
    · have b0 := base_nw (self := ‹AllocModel›)
      unfold NoWrap at b0
      rw [X86.Sym.inRange_iff b0, e] at hx
      omega
    · have := hBm1 (p.1 + j) (by omega)
      rw [hx] at this
      exact absurd this (by decide)
  · refine ⟨hpc2, by rw [hsp2, hsp1'], ?_, ?_, ?_, ?_, ?_, hcf2, fun hlt => ?_, fun hge => ?_⟩
    · show st2.data.regs.get64 _ = _; rw [hcs2 .r14 rfl]; reg_fast [] []
    · show st2.data.regs.get64 _ = _; rw [hcs2 .r12 rfl, reg_of hm1 h12]; exact hfpv
    · show st2.data.regs.get64 _ = _; rw [hcs2 .r15 rfl, reg_of hm1 h15]; exact hbase
    · show st2.data.regs.get64 _ = _; rw [hcs2 .rbx rfl, reg_of hm1 hbx]; exact hlen
    · show st2.data.regs.get64 _ = _; rw [hcs2 .rbp rfl]; exact (hm1.regs .rbp _ hbp1).trans (ptr0 rfl)
    · obtain ⟨hsrc, -⟩ := hsrcF hlt
      have cp := hb.cell hlt
      obtain ⟨o0, o8, o16, ofr⟩ := hq.1 (by rw [hcO]; exact hlt)
      unfold WordAt.outOf at o0 o8 o16 ofr
      rw [hdi1] at o0 o8 o16 ofr
      rw [a80, hsrc] at o8
      rw [a88, hsrc] at o16
      have hsw : ∀ o, o + 8 ≤ 24 → word st1.data.dmem (srcE m + BitVec.ofNat 64 o) =
          word m.dmem (srcE m + BitVec.ofNat 64 o) := fun o ho => word_congr fun i hi => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact hFst cp.sNw cp.sW _ (by omega)
      have s0 := hsw 0 (by decide)
      rw [BitVec.add_zero] at s0
      exact ⟨o0, o8.trans s0, o16.trans (hsw 8 (by decide)), (hfw1.trans (ofr.mono fun q h =>
        h.elim (hOW q) (h96W q))).mono fun q h => h.elim id id⟩
    · obtain ⟨e0, b0', b16, bF, bA, b4, bfr⟩ := hq.2.1 (by rw [hcO]; omega)
      unfold WordAt.box WordAt.outOf at *
      rw [hdi1] at e0
      rw [hdi1, a80] at b0' b16 bF bA b4 bfr
      have hl : ∀ q, live st1.data.dmem q = live m.dmem q := live_eq hfm1 (base_out hs)
      refine ⟨e0, b0', b16, KWordAt.fresh_of hk1 bF, ⟨bA.1, fun q hq => (bA.2 q hq).trans (hl q),
          (hl _).symm.trans bA.3⟩, b4,
        (hfw1.trans (bfr.mono fun q h => ?_)).mono fun q h => h.elim (fun h => .inr (.inr h)) id⟩
      rcases h with h | h | h | h
      · exact .inr (.inr (hOW q h))
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (h96W q h))

end

end X86.Pilot.AHxLimb
