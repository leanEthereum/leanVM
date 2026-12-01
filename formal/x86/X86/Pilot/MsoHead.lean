module

public import X86.Pilot.MsoMax

/-!
# `multilinear::stack_offsets`: the passes' head

`hturn` (`wH`, `out` region 1): at the end of the sizes, the next level, or at level 0 `out` written and the return;
else the scan's body (47).
-/

namespace X86.Pilot.Mso

open X86.Sym X86.Cfg X86.Code.F.Multilinear_stack_offsets_1bbfae70 X86.Alloc X86.AllocModel X86.Pilot.MallocKit
  X86.Pilot.ZeroedKit

@[expose] public section

theorem logS_eval [Labels] {E : Env} {t : BitVec 64} (h : E.regs .rcx = t) : logS.eval E = log2Ceil t := by
  show BinOp.apply .sub .W64 (BitVec.ofNat 64 64) (UnOp.apply .lzcnt .W64
    (if (!(CmpOp.apply .ult .W64 (E.regs .rcx) (BitVec.ofNat 64 1))) = true then
      BinOp.apply .sub .W64 (E.regs .rcx) (BitVec.ofNat 64 1) else BitVec.ofNat 64 0)) = _
  rw [h]
  unfold log2Ceil satSub1
  by_cases ht : t.toNat < 1
  · have hc : (!(CmpOp.apply .ult .W64 t (BitVec.ofNat 64 1))) = false := by
      simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_false', decide_eq_true_eq]
      exact ht
    simp only [hc, ht, Bool.false_eq_true, ↓reduceIte, BinOp.apply, UnOp.apply, low_W64, ext_W64]
    rfl
  · have hc : (!(CmpOp.apply .ult .W64 t (BitVec.ofNat 64 1))) = true := by
      simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not]
      exact ht
    simp only [hc, ht, ↓reduceIte, BinOp.apply, UnOp.apply, low_W64, ext_W64]
    rfl

/-- `a + 8 j = a + 8 n` (the scan's end) exactly at `j = n`. -/
theorem endIff {a : BitVec 64} {j n : Nat} (hj : j ≤ n)
    (h8 : 8 * n ≤ 9223372036854775800) :
    (a + BitVec.ofNat 64 (8 * j) == a + BitVec.ofNat 64 (8 * n)) = true ↔ j = n := by
  rw [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  constructor
  · intro e
    have := a.isLt
    omega
  · intro e
    rw [e]

section
variable [AllocModel]

theorem blkKeep {m : MachineData} {q : BitVec 64} {d d' : DataMem} (hb : BlkOk m q d) {X : BitVec 64 → Prop}
    (hf : SameOutside d d' X) (hk : Kept d d') (hX : ∀ i < size, ¬X (base + BitVec.ofNat 64 i)) : BlkOk m q d' := by
  have hl := live_eq hf hX
  refine ⟨hb.1, fun h0 => ?_⟩
  obtain ⟨q0, qa, hF, hadd⟩ := hb.2 h0
  exact ⟨q0, qa, ⟨hF.1, hF.2.1, hF.2.2.1.of_kept hk, hF.2.2.2⟩,
    ⟨(hl q).trans hadd.1, fun a ha => (hl a).trans (hadd.2 a ha), hadd.3⟩⟩

variable [XHostV]

theorem hturn {k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre m) {q : BitVec 64} {kk j : Nat}
    {st : MachineState} (hI : IH k m q kk j 44 st) :
    Eventually (stepX) (fun st' => Ret m st' ∨ (kk < mxOf m ∧ j = nOf m ∧ IH k m q (kk + 1) 0 44 st') ∨
      (j < nOf m ∧ IH k m q kk j 47 st')) st := by
  have hx := hI.fix
  have hkk := hI.kle
  have hjn := hI.jn
  obtain ⟨hFm, hOm, -⟩ := fixMap h hx
  have hFn := (frameMap h).2
  obtain ⟨eW, eZ, eF, h1, h2, hE, hal⟩ := nums h
  have sN := h.sNw
  have oN := h.oNw
  have oW := h.oW
  have oG := h.oG
  have n8 := h.n8
  have fN' := hFn
  have b0 := base_nw (self := ‹AllocModel›)
  unfold NoWrap at sN oN fN' b0
  unfold Apart at oW oG
  have aFO : Apart (F m) 72 (outOf m) 32 := by unfold Apart; omega
  let E := Env.ofMachine st.data [(F m, 72), (outOf m, 32)] (fun _ => 0) 0
  have hwf : E.WF := Env.wf_of ⟨⟨hFm, hFn⟩, ⟨hOm, h.oNw⟩, trivial⟩ (List.pairwise_pair.mpr aFO)
  have hm : Match E SH st.data := match_ofMachine ⟨rfl, rfl, trivial⟩
    ⟨hx.rsp.trans (eval_ptr rfl 8).symm, hx.rbx.trans (ptr0 rfl).symm, trivial⟩ trivial trivial trivial
  have hl : ∀ o, o + 8 ≤ 72 → E.load 0 o 8 = word st.data.dmem (F m + BitVec.ofNat 64 o) :=
    fun o ho => load_eq rfl hFm ho
  have hlv : (lvOf m kk).toNat = mxOf m - kk := by
    unfold lvOf
    rw [BitVec.toNat_ofNat]
    have : mxOf m < 2 ^ 64 := (maxTo (sOf m) (nOf m)).isLt
    omega
  have hend : ∀ b : Bool, (SBool.cmp .eq .W64 (.reg .r12) (.reg .rdx)).eval E = b → (b = true ↔ j = nOf m) := by
    intro b hb
    rw [← hb]
    show (reg st.data .r12 == reg st.data .rdx) = true ↔ _
    rw [hI.r12, hI.rdx]
    exact endIff hjn n8
  have hlev : ∀ b : Bool, (SBool.not (SBool.cmp .ult .W64 (.reg .rax) (.lit 1))).eval E = b →
      (b = true ↔ kk < mxOf m) := by
    intro b hb
    rw [← hb]
    show (!(CmpOp.apply .ult .W64 (reg st.data .rax) (BitVec.ofNat 64 1))) = true ↔ _
    simp only [CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_true', decide_eq_false_iff_not, hI.rax, hlv]
    simp only [BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
    omega
  ok_split wH0_ok with ax0 bx0 sp0 r90 r100 r120 kk0 ww0
  ok_split wH1_ok with sp1 pop1 kk1 o0 o8 o16 o24 ww1 rg1
  ok_split wH2_ok with bx2 sp2 kk2 ww2
  refine walk_then hp wH hwf (by walk_ret) hI.pc hm ⟨fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inl ?_)),
    fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inl ?_), fun st' ⟨hm', hc, hpc'⟩ => .done _ (.inr (.inr ?_)),
    trivial⟩
  · -- the next level
    have hlt := (hlev _ hc.1).mp rfl
    have hje := (hend _ hc.2.1).mp rfl
    subst hje
    have hreg : ∀ r ∈ [Reg64.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r13, .r14], reg st'.data r = reg st.data r :=
      fun r hr => reg_all hm' kk0 hr
    obtain ⟨hfx', hf⟩ := hx.walk0 h hm' hwf ww0 ((reg_of hm' sp0).trans (by rw [hx.rsp]; exact eval_ptr rfl 8))
      ((reg_of hm' bx0).trans ((ptr0 rfl).trans hx.rbx.symm)) (hreg .r14 (by simp)) fun r hr => hreg r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl <;> simp)
    have hlv1 : BinOp.apply .sub .W64 (reg st.data .rax) (BitVec.ofNat 64 1) = lvOf m (kk + 1) := by
      simp only [BinOp.apply, low_W64, ext_W64, hI.rax]
      unfold lvOf
      apply BitVec.eq_of_toNat_eq
      have : mxOf m < 2 ^ 64 := (maxTo (sOf m) (nOf m)).isLt
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega)]
      simp only [BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
      omega
    refine ⟨hlt, rfl, hpc', by omega, Nat.zero_le _, hfx', (reg_of hm' ax0).trans hlv1,
      (hreg .rcx (by simp)).trans hI.rcx, (hreg .rdx (by simp)).trans hI.rdx, (hreg .rsi (by simp)).trans hI.rsi,
      (hreg .rdi (by simp)).trans hI.rdi, (hreg .r8 (by simp)).trans hI.r8, ?_, reg_of hm' r100, ?_,
      fun t ht => (hf.word fun _ _ h => h).trans (hI.offs t ht)⟩
    · refine (reg_of hm' r90).trans ?_
      show BinOp.apply .shl .W64 (reg st.data .r8) (BinOp.apply .sub .W64 (reg st.data .rax) (BitVec.ofNat 64 1)) =
        _
      rw [hI.r8, hlv1, shl_one]
    · exact (reg_of hm' r120).trans (hx.r14.trans (BitVec.add_zero _).symm)
  · -- the return
    have hlt : ¬kk < mxOf m := fun h' => absurd ((hlev _ hc.1).mpr h') (by decide)
    have hkm : kk = mxOf m := by omega
    have hje := (hend _ hc.2.1).mp rfl
    subst hje hkm
    have hcur : cur m (mxOf m) (nOf m) = stackOffsets (sOf m) (nOf m) := rfl
    have hfo : SameOutside st.data.dmem st'.data.dmem (InRange (outOf m) 32) := by
      have hr := hm'.sameOutside_range hwf ww1 (r := 1) (sz := 32) (lo := 0) (hi := 32) rfl h.oNw (by decide)
      simp only [BitVec.add_zero, Nat.sub_zero] at hr
      exact hr
    have hk' : Kept st.data.dmem st'.data.dmem := hm'.kept hwf
    have hW : ∀ o, o + 8 ≤ 32 → word st'.data.dmem (outOf m + BitVec.ofNat 64 o) =
        (loadSym wH.S1.mem 1 o 8).eval E := fun o ho => hm'.word hwf (r := 1) (sz := 32) (by rw [rg1]; rfl) rfl ho
    have hbq : blk m st'.data = q := by
      unfold blk
      rw [hW 8 (by decide), o8]
      exact (hl 16 (by decide)).trans hx.w16
    have hOutB : ∀ a, InRange (outOf m) 32 a → ¬InRange q (8 * nOf m) a := fun a ha =>
      notBlk hx.blk (by
        have := oN
        rw [inRange_iff h.oNw] at ha
        have e : a = outOf m + BitVec.ofNat 64 (a.toNat - (outOf m).toNat) := by
          apply BitVec.eq_of_toNat_eq
          rw [toNat_add_ofNat _ _ (by omega)]
          omega
        rw [e]
        exact h.oMap _ (by omega))
    have hcw := hx.cf.words
    refine ⟨exit_ret (r := 0) rfl hFm (o := 64) (by decide) (hcw (64, word m.dmem (rspOf m)) (by simp [ws])) hpc',
      exit_rsp hm' rfl sp1 (k := 72) (by rw [← f64 m, ← add_ofNat_add]), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have e := hW 0 (by decide)
      rw [BitVec.add_zero] at e
      rw [e, o0]
      exact (hl 8 (by decide)).trans hx.w8
    · rw [hW 16 (by decide), o16]
      exact (hl 24 (by decide)).trans hx.w24
    · rw [hW 24 (by decide), o24, ← hcur]
      exact logS_eval hI.rcx
    · rw [hbq]
      exact blkKeep hx.blk hfo hk' fun i hi hx' => by revert hx'; range_omega
    · intro t ht
      rw [hbq, ← hcur]
      refine (hfo.word fun i hi hx' => ?_).trans (hI.offs t ht)
      refine hOutB _ hx' ?_
      have h0 : nOf m ≠ 0 := by omega
      have qn := (hx.blk.2 h0).2.2.1.1
      unfold NoWrap at qn
      rw [← add_ofNat_add, inRange_iff (hx.blk.2 h0).2.2.1.1, toNat_add_ofNat _ _ (by omega)]
      omega
    · rw [hbq]
      exact (hx.frame.trans hfo).mono fun a ha => ha.elim .inr .inl
    · refine ⟨exit_saved hm' rfl hFm pop1 (fun p hp => ?_) (fun r hr hn => ?_), hx.cf.kept.trans hk',
        hm'.df.trans hx.cf.df⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact ⟨by decide, hcw (32, reg m .rbx) (by simp [ws])⟩
        · exact ⟨by decide, hcw (40, reg m .r12) (by simp [ws])⟩
        · exact ⟨by decide, hcw (48, reg m .r14) (by simp [ws])⟩
        · exact ⟨by decide, hcw (56, reg m .r15) (by simp [ws])⟩
      · have : r = .rbp ∨ r = .r13 := by cases r <;> simp_all [calleeSaved]
        rcases this with rfl | rfl
        · exact hx.cs .rbp (by simp)
        · exact hx.cs .r13 (by simp)
  · -- the scan's body
    have hjn' : j ≠ nOf m := fun e => absurd ((hend _ hc.1).mpr e) (by decide)
    have hreg : ∀ r ∈ [Reg64.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r12, .r13, .r14],
        reg st'.data r = reg st.data r := fun r hr => reg_all hm' kk2 hr
    obtain ⟨hfx', hf⟩ := hx.walk0 h hm' hwf ww2 ((reg_of hm' sp2).trans (by rw [hx.rsp]; exact eval_ptr rfl 8))
      ((reg_of hm' bx2).trans ((ptr0 rfl).trans hx.rbx.symm)) (hreg .r14 (by simp)) fun r hr => hreg r (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; rcases hr with rfl | rfl <;> simp)
    exact ⟨by omega, hpc', hkk, hjn, hfx', (hreg .rax (by simp)).trans hI.rax, (hreg .rcx (by simp)).trans hI.rcx,
      (hreg .rdx (by simp)).trans hI.rdx, (hreg .rsi (by simp)).trans hI.rsi, (hreg .rdi (by simp)).trans hI.rdi,
      (hreg .r8 (by simp)).trans hI.r8, (hreg .r9 (by simp)).trans hI.r9, (hreg .r10 (by simp)).trans hI.r10,
      (hreg .r12 (by simp)).trans hI.r12, fun t ht => (hf.word fun _ _ h => h).trans (hI.offs t ht)⟩

end

end

end X86.Pilot.Mso
