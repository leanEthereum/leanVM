module

public import X86.Pilot.AHxDgDefs
public import X86.Pilot.AHxBeCall

/-!
# `apply_hint`, arm 11: through the first `dlog_at`

`stepD`: from the arm's label, `w47` and `dlog_at(out = R 240 + 104, pages, len, g, fp, value, nbits, what)` (its
precondition from `BP.dl` at the call, arm 10's `AHxBe.DCall`); `A76` is the point after it returns, with `dlog_at`'s
postcondition against the call and the frame's words kept (the `Mem`, its length, the `GPow`, `dst`'s tag, `digit_bits`,
`dst`'s offset, `start_cell`'s offset). As arm 10's `AHxBe.stepD`.
-/

namespace X86.Pilot.AHxDg

open X86 X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.ApplyHint
  X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsMemCall X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsDec
  X86.Pilot.ExecScalarsCuts X86.Pilot.PutModel X86.Cfg X86.Pilot.ExecPages X86.Pilot.AHxInv X86.Pilot.AHxBd
open X86.Pilot.PBits (MemAt WinN putsF)
open X86.Pilot.AHxLimb (N)
open X86.Pilot.AHxBe (DCall dlL)

@[expose] public section

variable [AllocModel] [XHostV]

/-- Back from `dlog_at`. -/
structure A76 (k : Nat) (m : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 76)
  rsp : rspOf st.data = R 240 m + BitVec.ofNat 64 8
  r15 : reg st.data .r15 = R 240 m + BitVec.ofNat 64 104
  r14 : reg st.data .r14 = UnOp.apply .trunc .W32 (reg m .rsi)
  rbx : reg st.data .rbx = ndW m
  rbp : reg st.data .rbp = scT m
  r12 : reg st.data .r12 = stW m
  r13 : reg st.data .r13 = word m.dmem (MOf m + BitVec.ofNat 64 8)
  cf : CallFrame m (R 240 m) (ws32 m) st.data
  w56 : word st.data.dmem (R 240 m + BitVec.ofNat 64 56) = MOf m
  w64 : word st.data.dmem (R 240 m + BitVec.ofNat 64 64) = word m.dmem (MOf m + BitVec.ofNat 64 16)
  w72 : word st.data.dmem (R 240 m + BitVec.ofNat 64 72) = reg m .rcx
  w84 : wordN st.data.dmem (R 240 m + BitVec.ofNat 64 84) 4 = tgW m
  w88 : word st.data.dmem (R 240 m + BitVec.ofNat 64 88) = dbW m
  w160 : word st.data.dmem (R 240 m + BitVec.ofNat 64 160) = ofW m
  w172 : wordN st.data.dmem (R 240 m + BitVec.ofNat 64 172) 4 = scW m
  call : ∃ d, DCall m d ∧ ExecDlogAt.Post d st.data

theorem stepD {k : Nat} (hp : Placed code k) (hdl : Spec (Labels.label dlL) ExecDlogAt.Pre ExecDlogAt.Post)
    {m : MachineData} (hpre : ApplyHint.Pre m) (hb : BP m) {st : MachineState} (ha : ArmAt k 11 m st) :
    Eventually (stepX) (A76 k m) st := by
  have hs := hpre.stk
  have hra : rspOf m = rspOf m := rfl
  obtain ⟨g1, g2, g3, g4, hc⟩ := g240 hb.mem hra
  have hF := fr240 hb.mem hra ha.cf.kept
  have hFn := hF.2
  unfold NoWrap at hFn
  have hM := hb.mem
  have hHm : Mapped st.data.dmem (reg m .rdi) 40 := hb.hMap.of_kept ha.cf.kept
  have hMm : Mapped st.data.dmem (MOf m) 24 := (hM.hMap.mono (by decide)).of_kept ha.cf.kept
  have hMn : NoWrap (MOf m) 24 := hM.hNw.mono (by decide)
  have fM : Apart (R 240 m) 248 (MOf m) 24 :=
    apart_symm ((LogBelow.apart_in hM.hW (b := R 240 m) (k := 248) (by rw [g1, g2]; omega_only [g3, hc])
      (by rw [g1, g2]; omega_only [g3, hc])).mono (by decide) (Nat.le_refl _))
  have hhM : Apart (reg m .rdi) 40 (MOf m) 24 := hb.hM.mono (Nat.le_refl _) (by decide)
  let E := Env.ofMachine st.data [(R 240 m, 248), (reg m .rdi, 40), (MOf m, 24)] (fun _ => 0)
    (Host.addrOf (k + 76)).toBitVec
  have hwf : E.WF := Env.wf_of ⟨hF, ⟨hHm, hb.hNw⟩, ⟨hMm, hMn⟩, trivial⟩
    (.cons (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact hb.fh
      · exact fM)
      (.cons (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact hhM)
        (.cons (fun _ hx => absurd hx List.not_mem_nil) .nil)))
  have hm : Match E S47 st.data := match_ofMachine ⟨rfl, rfl, rfl, trivial⟩
    ⟨(ha.rsp.trans (r32 m 8).symm).trans (eval_ptr rfl 40).symm, ha.r13.trans (ptr0 rfl).symm,
      ha.rbp.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  ok_split w47_ok with di1 si1 dx1 cx1 r81 r91 sp1 bx1 bp1 r121 r131 r141 r151 ra1 m8 m56 m64 m72 m84 m88 m160 m172
    ww1 rg1
  have inF : ∀ q, InRange (R 208 m + BitVec.ofNat 64 160) 48 q → InRange (R 240 m) 248 q := fun q hq => by
    have e : (R 208 m + BitVec.ofNat 64 160).toNat = (rspOf m).toNat - 48 := by
      rw [← r32 m 160, X86.Sym.toNat_add_ofNat _ _ (by omega), g1]; omega
    rw [X86.Sym.inRange_iff (by omega), e] at hq
    rw [X86.Sym.inRange_iff hFn, g1]
    omega
  have hHst : ∀ o, o + 4 ≤ 40 → wordN st.data.dmem (reg m .rdi + BitVec.ofNat 64 o) 4 =
      wordN m.dmem (reg m .rdi + BitVec.ofNat 64 o) 4 := fun o ho => ha.frame.wordN fun i hi hx => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    exact not_inRange_of_apart (apart_symm hb.fh) hb.hNw hF.2 (by omega) (inF _ hx)
  have hl4 : ∀ o, o + 4 ≤ 40 → (Sym.load 1 o 4).eval E = wordN m.dmem (reg m .rdi + BitVec.ofNat 64 o) 4 :=
    fun o ho => by
      show E.load 1 o 4 = _
      rw [load_eqN (r := 1) rfl hHm ho]
      exact hHst o ho
  have hMst : ∀ o, o + 8 ≤ 24 → (Sym.load 2 o 8).eval E = word m.dmem (MOf m + BitVec.ofNat 64 o) :=
    fun o ho => (load_eq (r := 2) rfl hMm ho).trans (ha.frame.word fun i hi hx => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
      exact not_inRange_of_apart (apart_symm fM) hMn hF.2 (by omega) (inF _ hx))
  have hfp : (Sym.un .trunc .W32 (.reg .r14)).eval E = BitVec.ofNat 64 (fpOf m) := by
    have h14 : E.regs .r14 = UnOp.apply .trunc .W32 (reg m .rsi) := ha.r14
    simp only [Sym.eval, h14, Store.trunc32]
    congr 1
    rw [BitVec.toNat_ofNat]
    unfold fpOf
    omega
  walk_open hp w47 hwf ha.pc hm [] [] as st1 hm1 hc1 hpc1
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (R 240 m) 248) :=
    (hm1.sameOutside_within hwf ww1).mono fun q ⟨p, hp, b, sz, hb', h1, h2⟩ => by
      rw [X86.Sym.inRange_iff hFn]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> cases hb' <;> dsimp only at h1 h2 <;> omega
  have hw1 : ∀ o, o + 8 ≤ 248 → word st1.data.dmem (R 240 m + BitVec.ofNat 64 o) =
      (loadSym w47.S0.mem 0 o 8).eval E := fun o ho =>
    hm1.word hwf (r := 0) (sz := 248) (by rw [rg1]; rfl) rfl ho
  have hD : DCall m st1.data := ⟨(hm1.regs .rsp _ sp1).trans (ptr0 rfl),
    (hm1.regs .rdi _ di1).trans (eval_ptr rfl 104),
    (hm1.regs .rsi _ si1).trans (hMst 8 (by decide)), (hm1.regs .rdx _ dx1).trans (hMst 16 (by decide)),
    (hm1.regs .rcx _ cx1).trans (ha.kept .rcx (by simp [keptE])), (hm1.regs .r8 _ r81).trans hfp,
    (hm1.regs .r9 _ r91).trans (hl4 4 (by decide)),
    (hw1 8 (by decide)).trans (by rw [m8]; exact hl4 8 (by decide)),
    (ha.frame.trans hf1).mono fun q h => h.elim (inF q) id, ha.cf.kept.trans hk1, hm1.df.trans ha.cf.df⟩
  have hP := hb.dl _ hD
  have hcf1 : CallFrame m (R 240 m) (ws32 m) st1.data :=
    (cf32 ha.cf).walk hm1 hwf ww1 (r := 0) (sz := 248) rfl rfl fun q hq hne => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> exact absurd rfl hne
  have hF1 : Mapped st1.data.dmem (R 240 m) 248 := hF.1.of_kept hk1
  have l400 : (W 400 st1.data).toNat = (rspOf m).toNat - 240 - (stack + 400) := by
    unfold W; rw [hD.rsp, toNat_below (by rw [g1]; omega_only [g3, hc]), g1]
  have wGa := hM.stk.wG
  unfold Apart at wGa
  have gA := hb.gA
  unfold Apart at gA
  have nChg : ∀ t, 40 ≤ t → t < 248 → (t < 104 ∨ 136 ≤ t) →
      ¬ExecDlogAt.Chg st1.data (R 240 m + BitVec.ofNat 64 t) :=
    fun t h1 h2 h3 hx => by
      have e : (R 240 m + BitVec.ofNat 64 t).toNat = (rspOf m).toNat - 240 + t := by
        rw [X86.Sym.toNat_add_ofNat _ _ (by omega), g1]
      rcases hx with (hx | hx | hx | hx) | hx
      · rw [X86.Sym.inRange_iff (by rw [l400]; omega_only [g3, g4, g2, hc]), l400, e] at hx
        omega_only [hx, h1, g3, hc]
      · unfold ExecDlogAt.outOf at hx
        rw [hD.rdi, X86.Sym.inRange_iff (by rw [frame_nat hF.2 (by decide)]; omega), frame_nat hF.2 (by decide),
          e] at hx
        omega_only [hx, h1, h2, h3, g1, g3, hc, hFn]
      · have b0 := base_nw (self := ‹AllocModel›)
        unfold NoWrap at b0
        rw [X86.Sym.inRange_iff b0, e] at hx
        omega_only [hx, wGa, g2, g3, g4, h2, hc]
      · have := hF1 t h2
        rw [hx] at this
        exact absurd this (by decide)
      · unfold ExecDlogAt.gOf at hx
        rw [hD.rcx] at hx
        have gn := hP.gNw
        unfold NoWrap ExecDlogAt.gOf at gn
        rw [hD.rcx] at gn
        have hgn : (reg m .rcx + BitVec.ofNat 64 88).toNat + 8 ≤ 2 ^ 64 := by
          rw [X86.Sym.toNat_add_ofNat _ _ (by omega)]; omega
        rw [X86.Sym.inRange_iff hgn, e] at hx
        rw [g1] at gA
        omega_only [hx, gA, g3, h2, hc]
  refine CallFrame.step hcf1 hpc1 hdl hP (X := ExecDlogAt.Chg st1.data) (fun d' hq => ⟨hq.2.2.1, hq.2.2.2.2⟩)
    (fun p hp j hj hx => ?_) fun st2 hpc2 hsp2 hq2 hcf2 hcs2 => .done _ ?_
  · have hp1 : 192 ≤ p.1 ∧ p.1 ≤ 240 := by
      simp only [ws32, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hx
    exact nChg (p.1 + j) (by omega) (by omega) (.inr (by omega)) hx
  have hso := hq2.2.2.1
  have hkw : ∀ t, 40 ≤ t → t + 8 ≤ 104 → ∀ i < 8,
      st2.data.dmem.get? (R 240 m + BitVec.ofNat 64 t + BitVec.ofNat 64 i) =
      st1.data.dmem.get? (R 240 m + BitVec.ofNat 64 t + BitVec.ofNat 64 i) := fun t h1 h2 i hi =>
    hso _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact nChg (t + i) (by omega) (by omega) (.inl (by omega)))
  have hkw' : ∀ t, 136 ≤ t → t + 8 ≤ 248 → ∀ i < 8,
      st2.data.dmem.get? (R 240 m + BitVec.ofNat 64 t + BitVec.ofNat 64 i) =
      st1.data.dmem.get? (R 240 m + BitVec.ofNat 64 t + BitVec.ofNat 64 i) := fun t h1 h2 i hi =>
    hso _ (by rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact nChg (t + i) (by omega) (by omega) (.inr (by omega)))
  refine ⟨hpc2, hsp2.trans (by rw [hD.rsp]), ?_, ?_, ?_, ?_, ?_, ?_, hcf2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨_, hD, hq2⟩⟩
  · show st2.data.regs.get64 _ = _; rw [hcs2 .r15 rfl]; exact (hm1.regs .r15 _ r151).trans (eval_ptr rfl 104)
  · show st2.data.regs.get64 _ = _; rw [hcs2 .r14 rfl]; exact (hm1.regs .r14 _ r141).trans ha.r14
  · show st2.data.regs.get64 _ = _; rw [hcs2 .rbx rfl]; exact (hm1.regs .rbx _ bx1).trans (hl4 12 (by decide))
  · show st2.data.regs.get64 _ = _; rw [hcs2 .rbp rfl]; exact (hm1.regs .rbp _ bp1).trans (hl4 32 (by decide))
  · show st2.data.regs.get64 _ = _; rw [hcs2 .r12 rfl]; exact (hm1.regs .r12 _ r121).trans (hl4 20 (by decide))
  · show st2.data.regs.get64 _ = _; rw [hcs2 .r13 rfl]; exact (hm1.regs .r13 _ r131).trans (hMst 8 (by decide))
  · rw [word_congr fun i hi => hkw 56 (by decide) (by decide) i hi]
    exact (hw1 56 (by decide)).trans (by rw [m56]; exact ptr0 rfl)
  · rw [word_congr fun i hi => hkw 64 (by decide) (by decide) i hi]
    exact (hw1 64 (by decide)).trans (by rw [m64]; exact hMst 16 (by decide))
  · rw [word_congr fun i hi => hkw 72 (by decide) (by decide) i hi]
    exact (hw1 72 (by decide)).trans (by rw [m72]; exact ha.kept .rcx (by simp [keptE]))
  · rw [wordN_congr fun i hi => hkw 84 (by decide) (by decide) i (by omega)]
    exact (match_wordN4 hm1 hwf (r := 0) (sz := 248) (by rw [rg1]; rfl) rfl (by decide)).trans
      (by rw [m84]; exact hl4 24 (by decide))
  · rw [word_congr fun i hi => hkw 88 (by decide) (by decide) i hi]
    exact (hw1 88 (by decide)).trans (by rw [m88]; exact hl4 16 (by decide))
  · rw [word_congr fun i hi => hkw' 160 (by decide) (by decide) i hi]
    exact (hw1 160 (by decide)).trans (by rw [m160]; exact hl4 28 (by decide))
  · rw [wordN_congr fun i hi => hkw' 172 (by decide) (by decide) i (by omega)]
    exact (match_wordN4 hm1 hwf (r := 0) (sz := 248) (by rw [rg1]; rfl) rfl (by decide)).trans
      (by rw [m172]; exact hl4 36 (by decide))

end

end X86.Pilot.AHxDg
