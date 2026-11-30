module

public import X86.Pilot.EqTabTurn
public import X86.Pilot.EqTabOuter
public import X86.Pilot.EqTabHdr

/-!
# `multilinear::eq_table`: the inline serial loop

An inner turn ends at the next turn, the next level's head, or (after level 9) the recursive call; the loops compose
them from `calloc`'s return to the call (`toRec`), `low` holding `eqT r 10`.
-/

namespace X86.Pilot.EqTab

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.EqTabWalks X86.Code.F.Multilinear_eq_table
open X86.Pilot.EqTableSerial (El eqT midT TblAt outOf rP nOf rV rVars midT_full c99 c99_eval sub1 addB pow_lt)
open X86.Pilot.LayerMulAdd (tV tVal tV_val)

@[expose] public section

/-- The outer loop's test: levels remain. -/
def c160 : SBool := .not (.cmp .eq .W64 (.bin .add .W64 (.lit 16) (.reg .rcx)) (.lit 160))

theorem c160_eval [Labels] {E : Env} {i : Nat} (h : E.regs .rcx = BitVec.ofNat 64 (16 * i)) (hi : i < 10) :
    c160.eval E = !decide (i + 1 = 10) := by
  simp only [c160, SBool.eval, Sym.eval, h, CmpOp.apply, BinOp.apply, low_W64, ext_W64]
  congr 1
  rw [← BitVec.ofNat_add]
  by_cases h' : i + 1 = 10
  · obtain rfl : i = 9 := by omega
    rfl
  · rw [decide_eq_false h', beq_eq_false_iff_ne]
    intro he
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_ofNat] at this
    omega

theorem rdx_val (x : BitVec 64) (h : 10 ≤ x.toNat) :
    BinOp.apply .add .W64 x (BitVec.ofNat 64 18446744073709551606) = BitVec.ofNat 64 (x.toNat - 10) := by
  have e : BitVec.ofNat 64 18446744073709551606 = -BitVec.ofNat 64 10 := by decide
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [e, ← BitVec.sub_eq_add_neg]
  apply BitVec.eq_of_toNat_eq
  have h10 : (BitVec.ofNat 64 10).toNat = 10 := rfl
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [h10]; exact h)), h10, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by have := x.isLt; omega)]

section
variable [XHost] [AllocModel]

/-- **An inner turn**: the next turn, the next level's head, or the recursive call. -/
theorem innerStep {D k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre D m) (h16 : 15 < nOf m)
    {q : BitVec 64} {i t : Nat} (st : MachineState) (hH : IHead D k m q i t st) :
    Eventually (stepX) (fun st' => IHead D k m q i (t + 1) st' ∨ OHead D k m q (i + 1) st' ∨ AtRec D k m q st')
      st := by
  obtain ⟨hwf, hm⟩ := match_I hpre hH
  have hc := hH.com
  have ht := hH.tl
  have hi := hH.lt
  have hp16 : 16 * 2 ^ i ≤ 2 ^ 62 := pow_lt (by omega)
  have h9 : (EI k m st.data q i t).regs .r9 = BitVec.ofNat 64 (2 ^ i - t) := hH.r9
  have hc99 := c99_eval h9 (by omega) (by omega)
  have hc160 := c160_eval (E := EI k m st.data q i t) hH.regs.rcx hi
  ok_split wI_ok with i1 i2 i3 i4 i5 i6 i7 i8 i9 i10 i11 i12 i13 i14 i15 i16 i17 i18 i19
  refine walk_then hp wI hwf (by walk_ret) hH.pc hm ⟨fun st' ⟨hm', hc0, hpc'⟩ => .done _ (.inl ?_),
    fun st' ⟨hm', hc0, hpc'⟩ => .done _ (.inr (.inl ?_)), fun st' ⟨hm', hc0, hpc'⟩ => .done _ (.inr (.inr ?_)),
    trivial⟩
  · have h : c99.eval (EI k m st.data q i t) = true := hc0.1
    rw [hc99] at h
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h
    obtain ⟨fr, lq, lv, hf, hcf, tb⟩ := afterI hpre hH hwf hm' wI_st0
    have kr : ∀ r ∈ kI, reg st'.data r = reg st.data r := fun r hr =>
      hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp i3 r hr))
    refine ⟨hpc', hi, by omega, ⟨(kr .rax (by simp [kI])).trans hH.regs.rax,
      (kr .rbx (by simp [kI])).trans hH.regs.rbx, (kr .rcx (by simp [kI])).trans hH.regs.rcx,
      (kr .rdx (by simp [kI])).trans hH.regs.rdx, (kr .rsi (by simp [kI])).trans hH.regs.rsi,
      (kr .rdi (by simp [kI])).trans hH.regs.rdi, (kr .r12 (by simp [kI])).trans hH.regs.r12,
      (kr .r15 (by simp [kI])).trans hH.regs.r15⟩,
      (kr .r8 (by simp [kI])).trans hH.r8, ?_, ?_, (hm'.vregs .mm1 _ i6).trans (aV_val _ _ _ _ _ _),
      (hm'.vregs .mm2 _ i7).trans (a2V_val _ _ _ _ _ _), ⟨hc.q0, fr, lq, lv, hf, hcf, fun r hr => ?_⟩,
      (hm'.regs .rsp _ i4).trans (eval_ptr rfl 8), (hm'.vregs .mm0 _ i5).trans (tV_val _), tb⟩
    · refine (hm'.regs .r9 _ i2).trans ?_
      show BinOp.apply .sub .W64 (st.data.regs.get64 .r9) (BitVec.ofNat 64 1) = _
      rw [show st.data.regs.get64 .r9 = BitVec.ofNat 64 (2 ^ i - t) from hH.r9]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [sub1 (by omega) (by omega)]
      congr 1
    · refine (hm'.regs .r10 _ i1).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .r10) = _
      rw [show st.data.regs.get64 .r10 = q + BitVec.ofNat 64 (16 * t + 8) from hH.r10, addB,
        show 16 * (t + 1) + 8 = (16 * t + 8) + 16 by omega, BitVec.ofNat_add (16 * t + 8) 16]
      ac_rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (kr .rbp (by simp [kI])).trans (hc.cs .rbp (by simp))
      · exact (kr .r13 (by simp [kI])).trans (hc.cs .r13 (by simp))
  · have h1 : c160.eval (EI k m st.data q i t) = true := hc0.1
    have h2 : c99.eval (EI k m st.data q i t) = false := hc0.2.1
    rw [hc160] at h1
    rw [hc99] at h2
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at h2
    obtain ⟨fr, lq, lv, hf, hcf, tb⟩ := afterI hpre hH hwf hm' wI_st1
    have kr : ∀ r ∈ kI1, reg st'.data r = reg st.data r := fun r hr =>
      hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp i10 r hr))
    refine ⟨hpc', by omega, ⟨(kr .rax (by simp [kI1])).trans hH.regs.rax,
      (kr .rbx (by simp [kI1])).trans hH.regs.rbx, ?_, (kr .rdx (by simp [kI1])).trans hH.regs.rdx,
      (kr .rsi (by simp [kI1])).trans hH.regs.rsi, ?_, (kr .r12 (by simp [kI1])).trans hH.regs.r12,
      (kr .r15 (by simp [kI1])).trans hH.regs.r15⟩, ⟨hc.q0, fr, lq, lv, hf, hcf, fun r hr => ?_⟩,
      (hm'.regs .rsp _ i11).trans (eval_ptr rfl 8), (hm'.vregs .mm0 _ i12).trans (tV_val _), fun j hj => ?_⟩
    · refine (hm'.regs .rcx _ i8).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 16) (st.data.regs.get64 .rcx) = _
      rw [show st.data.regs.get64 .rcx = BitVec.ofNat 64 (16 * i) from hH.regs.rcx, addB, ← BitVec.ofNat_add]
      congr 1
      omega
    · refine (hm'.regs .rdi _ i9).trans ?_
      show BinOp.apply .add .W64 (st.data.regs.get64 .rdi) (BitVec.ofNat 64 1) = _
      rw [show st.data.regs.get64 .rdi = BitVec.ofNat 64 i from hH.regs.rdi, addB, ← BitVec.ofNat_add]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (kr .rbp (by simp [kI1])).trans (hc.cs .rbp (by simp))
      · exact (kr .r13 (by simp [kI1])).trans (hc.cs .r13 (by simp))
    · rw [← midT_full, show 2 ^ i = t + 1 by omega]
      exact tb j hj
  · have h1 : c160.eval (EI k m st.data q i t) = false := hc0.1
    have h2 : c99.eval (EI k m st.data q i t) = false := hc0.2.1
    rw [hc160] at h1
    rw [hc99] at h2
    simp only [Bool.not_eq_false', decide_eq_true_eq] at h1
    simp only [Bool.not_eq_false', decide_eq_true_eq] at h2
    obtain ⟨fr, lq, lv, hf, hcf, tb⟩ := afterI hpre hH hwf hm' wI_st2
    have kr : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15], reg st'.data r = reg st.data r := fun r hr =>
      hm'.regs r _ (beq_iff_eq.mp (List.all_eq_true.mp i18 r hr))
    have hrbx : st.data.regs.get64 .rbx = m.regs.get64 .rdx := hH.regs.rbx
    refine ⟨hpc'.1, hpc'.2, (hm'.regs .rsp _ i17).trans (ptr0 rfl), (hm'.regs .rdi _ i15).trans (eval_ptr rfl 56),
      (hm'.regs .r14 _ i16).trans (eval_ptr rfl 56),
      ?_, ?_, (kr .rbx (by simp)).trans hH.regs.rbx, (kr .r12 (by simp)).trans hH.regs.r12,
      (kr .r15 (by simp)).trans hH.regs.r15, ⟨hc.q0, fr, lq, lv, hf, hcf, fun r hr => ?_⟩, fun j hj => ?_⟩
    · refine (hm'.regs .rsi _ i13).trans ?_
      show BinOp.apply .add .W64 (BitVec.ofNat 64 160) (st.data.regs.get64 .rsi) = _
      rw [show st.data.regs.get64 .rsi = rP m from hH.regs.rsi, addB]
      exact BitVec.add_comm _ _
    · refine (hm'.regs .rdx _ i14).trans ?_
      show BinOp.apply .add .W64 (st.data.regs.get64 .rbx) (BitVec.ofNat 64 18446744073709551606) = _
      rw [hrbx, rdx_val _ (by have : 15 < (m.regs.get64 .rdx).toNat := h16; omega)]
      rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact (kr .rbp (by simp)).trans (hc.cs .rbp (by simp))
      · exact (kr .r13 (by simp)).trans (hc.cs .r13 (by simp))
    · rw [← h1, ← midT_full, show 2 ^ i = t + 1 by omega]
      exact tb j hj

/-- Level `i`'s turns: from its first inner head to the next level's head or the recursive call. -/
theorem levelLoop {D k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre D m) (h16 : 15 < nOf m)
    {q : BitVec 64} {i : Nat} (st : MachineState) (hI : IHead D k m q i 0 st) :
    Eventually (stepX) (fun st' => OHead D k m q (i + 1) st' ∨ AtRec D k m q st') st :=
  Sym.loop (Q := fun st' => OHead D k m q (i + 1) st' ∨ AtRec D k m q st')
    (fun n st => ∃ t, n = 2 ^ i - t ∧ IHead D k m q i t st)
    (fun _ st ⟨t, hn, hI⟩ => Eventually.mono (innerStep hp hpre h16 st hI) fun st' h =>
      h.elim (fun hI' => .inr ⟨2 ^ i - (t + 1), by have := hI.tl; omega, t + 1, rfl, hI'⟩) .inl)
    ⟨0, rfl, hI⟩

/-- **The loop**: from `calloc`'s return to the recursive call, `low` holding `eqT r 10`. -/
theorem toRec {D k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre D m) (h16 : 15 < nOf m)
    {q : BitVec 64} (st : MachineState) (hA : AtB D k m q st) : Eventually (stepX) (AtRec D k m q) st :=
  Eventually.bind (hdrStep hp hpre st hA) fun st1 hO =>
    Sym.loop (Q := AtRec D k m q) (fun n st => ∃ i, n = 10 - i ∧ OHead D k m q i st)
      (fun _ st ⟨i, hn, hO⟩ => Eventually.bind (outerStep hp hpre h16 st hO) fun st2 hI =>
        Eventually.mono (levelLoop hp hpre h16 st2 hI) fun st' h =>
          h.elim (fun hO' => .inr ⟨10 - (i + 1), by have := hO.lt; omega, i + 1, rfl, hO'⟩) .inl)
      ⟨0, rfl, hO⟩

end

end

end X86.Pilot.EqTab
