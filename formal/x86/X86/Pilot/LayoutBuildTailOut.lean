module

public import X86.Pilot.LayoutBuildTailIn

/-!
# `cpu::layout::build`: the outputs' allocation (`OutAllocOk`)

`wT3` from 262: 274 for no rows (the dangling 8, `0` at 184) or `__rust_alloc(200 nrows, 8)` (`TK.alloc`) and `wT4`
to 274 (the outputs at 40, `nrows` at 184).
-/

namespace X86.Pilot.LayoutBuild

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Pilot.LayoutBuildTWalks
open X86.Cfg
open X86.Code.F.Layout_build (code jumps)

@[expose] public section

section
variable [AllocModel] [XHost]

/-- **`OutAllocOk`**: 262 to 274, `__rust_alloc`'s nonnull contract. -/
theorem outAllocOk {D k : Nat} {TP : MachineData → Prop} {V : Vals} (hp : Placed code k)
    (hra : Spec (Labels.label raL) RustAlloc.Pre (NonNull RustAlloc.Post)) : OutAllocOk D TP V k := by
  intro m G Q Wp P cap I st h hA
  have hN := nums h
  obtain ⟨b0m, b0n, -⟩ := reg0 h
  have hT := hA.tk
  have hk0 := hT.kk.cf.kept
  have hb200 : 200 * nrows m < 2 ^ 64 := by have := h.ck.inSz; omega
  have hwf : (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 267)).toBitVec).WF :=
    Env.wf_of ⟨⟨b0m.of_kept hk0, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hrsp : st.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hA.rsp.trans (fB hN).symm
  have hm : Match (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 267)).toBitVec)
      LayoutBuildTWalks.ST st.data := by
    match_with using [LayoutBuildTWalks.ST] [hrsp] []
  ok_split wT3_ok with a_cs a_sp a_192 a_ww a_rg b_cs b_di b_si b_sp b_ww b_rg
  have cfx : CallFrame m (F m) (ws m ++ (LV m G Q Wp P cap ++
      [(40, 8#64), (192, BitVec.ofNat 64 (nrows m)), (88, I)])) st.data :=
    ⟨fun p hp => (List.mem_append.mp hp).elim (hT.kk.cf.words p) (hT.fw p), hT.kk.cf.df, hT.kk.cf.kept⟩
  walk_open hp wT3 hwf hA.pc hm [] [] as st1 hm1 hc1 hpc1
  · -- No rows: the dangling 8.
    have c : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r14) (.reg .r14)) (.lit 0)).eval
        (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 267)).toBitVec) = true := hc1.1
    simp only [SBool.eval, Sym.eval, andz, beq_iff_eq] at c
    have c' : reg st.data .r14 = 0#64 := c
    rw [hA.r14] at c'
    have hz : 200 * nrows m = 0 := by
      have := congrArg BitVec.toNat c'
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb200] at this
    have hrg : wT3.S0.regions[0]? = some 760 := by rw [a_rg]; rfl
    have hk01 := hm1.kept hwf
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 752) := by
      have h' := hm1.sameOutside_range hwf a_ww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
        (b0n.mono (by decide)) (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h'
      exact h'
    have cf1 := cfW cfx hm1 hwf a_ww rfl (by simp [wordsAvoid, sh, ws, LV, L14w, LOw, LSw, LPw]) (by decide)
    have w184 := fword hm1 hwf rfl hrg (o := 184) (by decide)
    rw [a_192] at w184
    have hT1 : TK D m G Q Wp P cap (LO m I 8#64) [(I, 200 * nrows m)] st1.data := by
      refine TK.step h hT ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ hk01 hf1
        fun p hp => ?_
      rcases List.mem_append.mp hp with hp | hp
      · exact cf1.words p (List.mem_append_right _ (List.mem_append_left _ hp))
      · simp only [LO, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact cf1.words _ (List.mem_append_right _ (List.mem_append_right _ (by simp)))
        · exact cf1.words _ (List.mem_append_right _ (List.mem_append_right _ (by simp)))
        · exact cf1.words _ (List.mem_append_right _ (List.mem_append_right _ (by simp)))
        · rw [w184, show nrows m = 0 by omega]; rfl
    have hT1' := hT1.add0
    rw [show (0 : Nat) = 200 * nrows m by omega] at hT1'
    have hcs1 := hm1.calleeSaved a_cs
    refine .done _ ⟨8#64, hpc1, (hm1.regs .rsp _ a_sp).trans ((eval_ptr rfl 8).trans (fB hN)),
      (hcs1 .r12 rfl).trans hA.r12, (hcs1 .r13 rfl).trans hA.r13, (hcs1 .r14 rfl).trans hA.r14,
      (hcs1 .r15 rfl).trans hA.r15, (hcs1 .rbx rfl).trans hA.rbx, hT1',
      inAt_keep hA.inp (TK.stepBuf h hT hf1 (by simp))⟩
  · -- `__rust_alloc(200 nrows, 8)`.
    have c : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .r14) (.reg .r14)) (.lit 0)).eval
        (Env.ofMachine st.data [(B0 m, 760)] (fun _ => 0) (Host.addrOf (k + 267)).toBitVec) = false := hc1.1
    simp only [SBool.eval, Sym.eval, andz, beq_eq_false_iff_ne, ne_eq] at c
    have c' : ¬reg st.data .r14 = 0#64 := c
    rw [hA.r14] at c'
    have hnz : 200 * nrows m ≠ 0 := fun h0 => c' (by rw [h0])
    have hk01 := hm1.kept hwf
    have hk1 : Kept m.dmem st1.data.dmem := hk0.trans hk01
    have hsp1 : rspOf st1.data = R 752 m := (hm1.regs .rsp _ b_sp).trans (ptr0 rfl)
    have hf1 : SameOutside st.data.dmem st1.data.dmem (InRange (B0 m) 752) := by
      have h' := hm1.sameOutside_range hwf b_ww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
        (b0n.mono (by decide)) (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h'
      exact h'
    have cf1 := cfW cfx hm1 hwf b_ww rfl (by simp [wordsAvoid, sh, ws, LV, L14w, LOw, LSw, LPw]) (by decide)
    have hT1 := TK.step h hT ⟨fun p hp => cf1.words p (List.mem_append_left _ hp), cf1.df, cf1.kept⟩ hk01 hf1
      fun p hp => cf1.words p (List.mem_append_right _ hp)
    have hcs1 := hm1.calleeSaved b_cs
    have hdi : RustAlloc.sizeOf st1.data = 200 * nrows m := by
      unfold RustAlloc.sizeOf
      rw [show reg st1.data .rdi = _ from hm1.regs .rdi _ b_di]
      show (reg st.data .r14).toNat = _
      rw [hA.r14, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt hb200
    have hal : RustAlloc.alignOf st1.data = 2 ^ (RustAlloc.alignOf st1.data).log2 := by
      unfold RustAlloc.alignOf
      rw [show reg st1.data .rsi = _ from hm1.regs .rsi _ b_si]
      show (BitVec.ofNat 64 8).toNat = 2 ^ (BitVec.ofNat 64 8).toNat.log2
      decide +kernel
    have hpre1 := rustAllocPre (rstk h) hsp1 hk1 (hm1.df.trans hT.kk.cf.df) hal
    refine call_leaf hpc1 hra hpre1 fun st2 hpc2 hsp2 hqq => ?_
    have inp2 := inAt_keep (inAt_keep hA.inp (TK.stepBuf h hT hf1 (by simp)))
      (TK.allocBuf h hT1 hsp1 hqq (by simp))
    obtain ⟨hT2, hcs2⟩ := TK.alloc h hT1 (by simp) hsp1 hdi hnz hqq
    -- `wT4` to 274.
    have hk2 : Kept m.dmem st2.data.dmem := hT2.kk.cf.kept
    have hwf2 : (Env.ofMachine st2.data [(B0 m, 760)] (fun _ => 0) 0).WF :=
      Env.wf_of ⟨⟨b0m.of_kept hk2, b0n⟩, trivial⟩ (List.pairwise_singleton _ _)
    have hrsp2 : st2.data.regs.get64 .rsp = B0 m + BitVec.ofNat 64 8 := hsp2.trans (by rw [hsp1]; rfl)
    have hm2 : Match (Env.ofMachine st2.data [(B0 m, 760)] (fun _ => 0) 0) LayoutBuildTWalks.ST st2.data := by
      match_with using [LayoutBuildTWalks.ST] [hrsp2] []
    ok_split wT4_ok with c_cs c_sp c_48 c_192 c_ww c_rg
    walk_open hp wT4 hwf2 hpc2 hm2 [] [] as st3 hm3 hc3 hpc3
    · exfalso
      have c : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval
        (Env.ofMachine st2.data [(B0 m, 760)] (fun _ => 0) 0) = true := hc3.1
      simp only [SBool.eval, Sym.eval, andz, beq_iff_eq] at c
      exact hqq.2 c
    have hrg3 : wT4.S0.regions[0]? = some 760 := by rw [c_rg]; rfl
    have hk23 := hm3.kept hwf2
    have hf3 : SameOutside st2.data.dmem st3.data.dmem (InRange (B0 m) 752) := by
      have h' := hm3.sameOutside_range hwf2 c_ww (r := 0) (sz := 760) (lo := 0) (hi := 752) rfl
        (b0n.mono (by decide)) (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at h'
      exact h'
    have cfx2 : CallFrame m (F m) (ws m ++ (LV m G Q Wp P cap ++ [(192, BitVec.ofNat 64 (nrows m)), (88, I)]))
        st2.data :=
      ⟨fun p hp => (List.mem_append.mp hp).elim (hT2.kk.cf.words p) fun hp' => hT2.fw p (by
        rcases List.mem_append.mp hp' with h1 | h1
        · exact List.mem_append_left _ h1
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
          rcases h1 with rfl | rfl <;> simp), hT2.kk.cf.df,
        hT2.kk.cf.kept⟩
    have cf3 := cfW cfx2 hm3 hwf2 c_ww rfl (by simp [wordsAvoid, sh, ws, LV, L14w, LOw, LSw, LPw]) (by decide)
    have hcs3 := hm3.calleeSaved c_cs
    have w40 := fword hm3 hwf2 rfl hrg3 (o := 40) (by decide)
    have w184 := fword hm3 hwf2 rfl hrg3 (o := 184) (by decide)
    rw [c_48] at w40
    rw [c_192] at w184
    have r15 : reg st2.data .r15 = BitVec.ofNat 64 (nrows m) := (hcs2 .r15 rfl).trans ((hcs1 .r15 rfl).trans hA.r15)
    have hT3 : TK D m G Q Wp P cap (LO m I (reg st2.data .rax)) ([(I, 200 * nrows m)] ++
        [(reg st2.data .rax, 200 * nrows m)]) st3.data := by
      refine TK.step h hT2 ⟨fun p hp => cf3.words p (List.mem_append_left _ hp), cf3.df, cf3.kept⟩ hk23 hf3
        fun p hp => ?_
      rcases List.mem_append.mp hp with hp | hp
      · exact cf3.words p (List.mem_append_right _ (List.mem_append_left _ hp))
      · simp only [LO, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact w40
        · exact cf3.words _ (List.mem_append_right _ (List.mem_append_right _ (by simp)))
        · exact cf3.words _ (List.mem_append_right _ (List.mem_append_right _ (by simp)))
        · exact w184.trans r15
    have c23 : ∀ q, calleeSaved q = true → reg st3.data q = reg st.data q := fun q hq =>
      (hcs3 q hq).trans ((hcs2 q hq).trans (hcs1 q hq))
    exact .done _ ⟨reg st2.data .rax, hpc3, (hm3.regs .rsp _ c_sp).trans ((eval_ptr rfl 8).trans (fB hN)),
      (c23 .r12 rfl).trans hA.r12, (c23 .r13 rfl).trans hA.r13, (c23 .r14 rfl).trans hA.r14,
      (c23 .r15 rfl).trans hA.r15, (c23 .rbx rfl).trans hA.rbx, hT3,
      inAt_keep inp2 (TK.stepBuf h hT2 hf3 (by simp))⟩

end

end

end X86.Pilot.LayoutBuild
