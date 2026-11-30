module

public import X86.Pilot.LayoutBuildWinEntry

/-!
# `cpu::layout::build`: block 14 to the windows' fill loop

`w77` to `__rust_alloc(16 ncol, 8)` (its traps and zero-count paths refuted by the count 158), `MK.alloc`, then
`w93` to `At106` at entry 0 (the null trap and the empty path refuted).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Pilot.LayoutBuildGenWalks
open X86.Cfg
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **Block 14 to the windows' fill loop.** -/
theorem winEntry {D k : Nat} {TP : MachineData → Prop} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) {m : MachineData} (h : Pre D TP m)
    {G Q : BitVec 64} {st : MachineState} (h14 : At14 D k m G Q st) :
    Eventually stepX (fun st' => ∃ Wp, At106 D k m G Q Wp 0 st') st := by
  have hN := nums h
  have nc := nc158 h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hk0 := h14.cf.kept
  have hwf := eL_wf h hk0 (n := 96) (by decide) (Host.addrOf (k + 93)).toBitVec
  have l88 : (EL m st.data 96 (Host.addrOf (k + 93)).toBitVec).load 1 88 8 = BitVec.ofNat 64 158 :=
    (eL_load h h14.kp (by decide) (by decide) _).trans (lw88 h)
  have l80 := eL_load h h14.kp (n := 96) (o := 80) (by decide) (by decide) (Host.addrOf (k + 93)).toBitVec
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := h14.rsp.trans (fB hN).symm
  have hr13 : st.data.regs.get64 .r13 = layP m := h14.r13
  have hm : Match (EL m st.data 96 (Host.addrOf (k + 93)).toBitVec) S77 st.data := by
    match_with using [S77, EL] [hrsp, hr13] []
  ok_split w77_ok with z1 z2 z3 z4 z5 z6 z7 z8 z9 z10 z11 z12 z13 z14 z15 z16 z17 z18 z19 z20 z21 z22 z23 z24 z25 z26
    z27 z28 z29 z30 z31 z32 z33 a_k a_ax a_bx a_si a_di a_sp a_14 a_ret a_ww a_rg
  walk_open hp w77 hwf h14.pc hm [l88] [] as st1 hm1 hc1 hpc1
  · exfalso
    have c := hc1.1
    simp only [SBool.eval, Sym.eval, l88] at c
    exact absurd c (by decide)
  · exfalso
    have c := hc1.2.1
    simp only [SBool.eval, Sym.eval, l88] at c
    exact absurd c (by decide)
  -- The call.
  have hrg : w77.S3.regions[0]? = some 760 := by rw [a_rg]; rfl
  have hk01 := hm1.kept hwf
  have hk1 : Kept m.dmem st1.data.dmem := hk0.trans hk01
  have hsp1 : rspOf st1.data = R 752 m := (hm1.regs .rsp _ a_sp).trans (ptr0 rfl)
  have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 752) := by
    have h' := hm1.sameOutside_range hwf a_ww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl (b0n.mono (by decide))
      (by decide)
    simp only [BitVec.add_zero, Nat.sub_zero] at h'
    exact h'
  have cfx : CallFrame m (F m) (ws m ++ L14w m G) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (h14.cf.words p) (h14.fw p), h14.cf.df, h14.cf.kept⟩
  have cf1 := cfW cfx hm1 hwf a_ww rfl (by simp [wordsAvoid, sh, ws, L14w]) (by decide)
  have mk1 := MK.step h (mk14 h14) ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ hk01
    (by simp) (by simp) own0 (fun h' => absurd rfl h') (fun h' => absurd rfl h') hf1 fun a ha => .inl ha
  have hdi : RustAlloc.sizeOf st1.data = 2528 := by
    unfold RustAlloc.sizeOf
    rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ a_di]
    simp only [Sym.eval, l88]
    decide
  have hal : RustAlloc.alignOf st1.data = 2 ^ (RustAlloc.alignOf st1.data).log2 := by
    unfold RustAlloc.alignOf
    rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ a_si]
    show (BitVec.ofNat 64 8).toNat = 2 ^ (BitVec.ofNat 64 8).toNat.log2
    decide +kernel
  have hpre1 := rustAllocPre (rstk h) hsp1 hk1 (hm1.df.trans h14.cf.df) hal
  refine call_leaf hpc1 hra hpre1 fun st2 hpc2 hsp2 hqq => ?_
  have h0 : reg st2.data .rax ≠ 0 := hqq.2
  obtain ⟨mk2, fw2, hcs2⟩ := MK.alloc h mk1 (by simp) (by simp)
    (fun p hp => cf1.words p (List.mem_append_right _ hp)) l14w_off hsp1 hdi (by decide) hqq
  -- `w93` to the loop.
  have hk2 : Kept m.dmem st2.data.dmem := mk2.cf.kept
  have hwf2 : (Env.ofMachine st2.data [(B0 m, 760)] (fun _ => 0) 0).WF :=
    Env.wf_of ⟨⟨b0m.of_kept hk2, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp2 : st2.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1]; rfl)
  have hm2 : Match (Env.ofMachine st2.data [(B0 m, 760)] (fun _ => 0) 0) S93 st2.data := by
    match_with using [S93] [hrsp2] []
  have h14r : st1.data.regs.get64 .r14 = BitVec.ofNat 64 158 := by
    rw [hm1.regs .r14 _ a_14]
    exact l88
  have hr14 : st2.data.regs.get64 .r14 = BitVec.ofNat 64 158 := (hcs2 .r14 rfl).trans h14r
  ok_split w93_ok with y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 b_cs b_k b_ax b_cx b_sp b_10 b_11 b_mem b_rg y23
    y24 y25 y26 y27 y28 y29
  walk_open hp w93 hwf2 hpc2 hm2 [hr14] [] as st3 hm3 hc3 hpc3
  · refine .done _ ⟨reg st2.data .rax, ?_⟩
    have hww3 : writesWithin w93.S1 [] = true := by rw [writesWithin, b_mem]; rfl
    have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (B0 m) 752) := by
      have h' := hm3.sameOutside_range hwf2 hww3 (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
        (b0n.mono (by decide)) rfl
      simp only [BitVec.add_zero, Nat.sub_zero] at h'
      exact h'
    have hk23 := hm3.kept hwf2
    have cf3 := cfW (⟨fun p hp => (List.mem_append.mp hp).elim (mk2.cf.words p) (fw2 p), mk2.cf.df, mk2.cf.kept⟩ :
      CallFrame m (F m) (ws m ++ L14w m G) st2.data) hm3 hwf2 hww3 rfl (by simp [wordsAvoid, sh, ws, L14w]) (by decide)
    have mk3 := MK.step h mk2 ⟨fun p hp => cf3.words p (List.mem_append_left _ hp), cf3.df, cf3.kept⟩ hk23
      (by simp) (by simp) own0 (fun h' => absurd rfl h') (fun h' => absurd rfl h') hf3 fun a ha => .inl ha
    have e : bs3 m G Q (reg st2.data .rax) = [(G, 8 * gpn m), (Q, 8 * qn m)] ++ [(reg st2.data .rax, 2528)] := by
      simp [bs3, nc]
    have hcs3 := hm3.calleeSaved b_cs
    have k1 : ∀ q ∈ [Reg64.rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15], reg st1.data q = reg st.data q :=
      fun q hq => keepR' hm1 a_k hq
    have c13 : ∀ q, calleeSaved q = true → reg st3.data q = reg st1.data q := fun q hq =>
      (hcs3 q hq).trans (hcs2 q hq)
    refine ⟨hpc3, by rw [nc]; decide, (hm3.regs .rsp _ b_sp).trans ((eval_ptr rfl 8).trans (fB hN)),
      (hm3.regs .rax _ b_ax).trans ?_, (hm3.regs .rcx _ b_cx).trans (hr14.trans (by rw [nc])),
      (c13 .rbx rfl).trans ((hm1.regs .rbx _ a_bx).trans l80),
      (c13 .rbp rfl).trans ((k1 .rbp (by simp)).trans h14.rbp),
      hm3.regs .r10 _ b_10, (hm3.regs .r11 _ b_11).trans (hr14.trans (by rw [nc])),
      (c13 .r12 rfl).trans ((k1 .r12 (by simp)).trans h14.r12),
      (c13 .r13 rfl).trans ((k1 .r13 (by simp)).trans h14.r13),
      (c13 .r14 rfl).trans (h14r.trans (by rw [nc])), (c13 .r15 rfl).trans ((k1 .r15 (by simp)).trans h14.r15),
      fun p hp => cf3.words p (List.mem_append_right _ hp), fun c hc => absurd hc (Nat.not_lt_zero _), e ▸ mk3⟩
    rfl
  · exfalso
    have c : (SBool.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0))).eval
      (Env.ofMachine st2.data [(B0 m, 760)] (fun _ => 0) 0) = false := hc3.1
    simp only [SBool.eval, Sym.eval, andz, Bool.not_eq_false', beq_iff_eq] at c
    exact h0 c

end

end

end X86.Pilot.LayoutBuild
