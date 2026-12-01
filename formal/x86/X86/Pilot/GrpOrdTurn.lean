module

public import X86.Pilot.GrpOrdInner2

/-!
# `child::group_order`: the insertion's seven leaves

`inner`: from 64, the bounds check refuted, then no swap (88), or a swap and the head at `j - 1`, or at `j = 1` 88.
-/

namespace X86.Pilot.GrpOrd

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Code.F.Child_group_order_2b94b1a9

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- After a swap: the head at `j - 1`. -/
theorem toHead {k : Nat} {m : MachineData} {ob : BitVec 64} {i j : Nat} {st st1 : MachineState}
    (hA : At64 k m ob i j st) (P : P64 m ob i j st.data st1.data) (hpc : st1.pc = Host.addrOf (k + 64))
    (hj : j - 1 ≠ 0) (hg : gtE (srt (elOf m) i (j - 1)) (elOf m i) = true) : At64 k m ob i (j - 1) st1 := by
  have hk := P.ks
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hk
  obtain ⟨kax, kbx, kbp, kdi, k8, k9, k10, k11, k12, k13, k14⟩ := hk
  have hs := stopAt_gt (f := srt (elOf m) i) (e := elOf m i) (j := j - 1) hg
  rw [show j - 1 + 1 = j by have := hA.j1; omega] at hs
  exact ⟨hpc, hA.lt, by omega, by have := hA.ji; omega, P.rsp, kax.trans hA.rax, kbx.trans hA.rbx, kbp.trans hA.rbp,
    P.rcx, kdi.trans hA.rdi, k8.trans hA.r8, k9.trans hA.r9, k10.trans hA.r10, k11.trans hA.r11, k12.trans hA.r12,
    k13.trans hA.r13, k14.trans hA.r14, P.e24.trans hA.e24, P.e88.trans hA.e88, P.e72.trans hA.len, P.mem, P.srtd,
    hA.stop.trans hs⟩

/-- After a swap at `j = 1`: 88. -/
theorem toEnd {k : Nat} {m : MachineData} {ob : BitVec 64} {i j : Nat} {st st1 : MachineState}
    (hA : At64 k m ob i j st) (P : P64 m ob i j st.data st1.data) (hpc : st1.pc = Host.addrOf (k + 88))
    (hj : j - 1 = 0) (hg : gtE (srt (elOf m) i (j - 1)) (elOf m i) = true) : At88 k m ob i st1 := by
  have hk := P.ks
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hk
  obtain ⟨kax, kbx, kbp, kdi, k8, k9, k10, k11, k12, k13, k14⟩ := hk
  have hs := stopAt_gt (f := srt (elOf m) i) (e := elOf m i) (j := j - 1) hg
  rw [show j - 1 + 1 = j by have := hA.j1; omega, hj] at hs
  have hst : stopAt (srt (elOf m) i) (elOf m i) i = j - 1 := by rw [hA.stop, hs, hj]; rfl
  have hi1 : 1 ≤ i := by have := hA.ji; have := hA.j1; omega
  refine ⟨hpc, hA.lt, P.rsp, kax.trans hA.rax, kdi.trans hA.rdi, k8.trans hA.r8, k9.trans hA.r9, k10.trans hA.r10,
    k11.trans hA.r11, k12.trans hA.r12, k13.trans (hA.r13.trans (sub_one hi1).symm),
    k14.trans hA.r14, P.e24.trans hA.e24, P.e88.trans hA.e88, P.e72.trans hA.len, P.mem, ?_⟩
  show OrdAt _ ob (insAt (srt (elOf m) i) (stopAt (srt (elOf m) i) (elOf m i) i) (elOf m i)) (i + 1)
  rw [hst]
  exact P.srtd

/-- **A turn of the insertion**. -/
theorem inner {k : Nat} (hp : Placed code k) {m : MachineData} (h : Pre m) {ob : BitVec 64} {i j : Nat}
    {st : MachineState} (hA : At64 k m ob i j st) :
    Eventually (stepX) (fun st' => At64 k m ob i (j - 1) st' ∨ At88 k m ob i st') st := by
  have hwf := wf64 h hA
  have hm := match64 h hA
  have hi := hA.lt
  have hji := hA.ji
  have hj1 := hA.j1
  have hn24 := h.n24
  obtain ⟨l0, l8, -, -, -, -⟩ := ld64 h hA
  ok_split w64_ok with n1 n3 x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10
  let E := E64 m ob j st.data
  have c0 : ∀ b, (SBool.or (.cmp .ult .W64 (.load 1 0 8) (.reg .rbx)) (.cmp .eq .W64 (.load 1 0 8) (.reg
      .rbx))).eval E =
      b → (BitVec.ult (srt (elOf m) i (j - 1)).1 (elOf m i).1 || (srt (elOf m) i (j - 1)).1 == (elOf m i).1) = b := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval] at hb
    rw [show E.load 1 0 8 = _ from l0, show E.regs .rbx = _ from hA.rbx] at hb
    exact hb
  have c1 : ∀ b, (SBool.or (.cmp .ult .W64 (.load 1 8 8) (.reg .rbp)) (.cmp .eq .W64 (.load 1 8 8) (.reg
      .rbp))).eval E =
      b → (BitVec.ult (srt (elOf m) i (j - 1)).2.1 (elOf m i).2.1 ||
        (srt (elOf m) i (j - 1)).2.1 == (elOf m i).2.1) = b := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval] at hb
    rw [show E.load 1 8 8 = _ from l8, show E.regs .rbp = _ from hA.rbp] at hb
    exact hb
  have ce : ∀ b, (SBool.not (.cmp .eq .W64 (.load 1 0 8) (.reg .rbx))).eval E = b →
      (b = true ↔ (srt (elOf m) i (j - 1)).1 ≠ (elOf m i).1) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval] at hb
    rw [show E.load 1 0 8 = _ from l0, show E.regs .rbx = _ from hA.rbx] at hb
    rw [← hb]
    simp
  have cj : ∀ b, (SBool.not (.cmp .eq .W64 (.bin .add .W64 (.lit 18446744073709551592) (.reg .rcx)) (.lit 0))).eval E =
      b → (b = true ↔ j - 1 ≠ 0) := by
    intro b hb
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval] at hb
    rw [show E.regs .rcx = _ from hA.rcx, m24 hj1 (by omega_only [hji, hi, hn24])] at hb
    rw [← hb]
    have h24 : 24 * (j - 1) < 2 ^ 64 := by omega_only [hji, hi, hn24]
    by_cases hz : j - 1 = 0
    · rw [hz]; simp
    · have hne : BitVec.ofNat 64 (24 * (j - 1)) ≠ BitVec.ofNat 64 0 := fun e => hz (by
        have := ofNat_inj64 (b := 0) h24 (by decide) e
        omega)
      rw [beq_eq_false_iff_ne.mpr hne]
      simp [hz]
  refine walk_then hp w64 hwf (by walk_ret) hA.pc hm ⟨fun st1 ⟨_, hc, _⟩ => ?_,
    fun st1 ⟨hm1, hc, hpc⟩ => .done _ (.inr (noSwap h hA n1 hm1 hpc ?_)),
    fun st1 ⟨hm1, hc, hpc⟩ => .done _ (.inl (toHead hA (swapped h hA hm1) hpc ((cj _ hc.1).mp rfl) ?_)),
    fun st1 ⟨hm1, hc, hpc⟩ => .done _ (.inr (toEnd hA (swapped h hA hm1) hpc ?_ ?_)),
    fun st1 ⟨hm1, hc, hpc⟩ => .done _ (.inr (noSwap h hA n3 hm1 hpc ?_)),
    fun st1 ⟨hm1, hc, hpc⟩ => .done _ (.inl (toHead hA (swapped h hA hm1) hpc ((cj _ hc.1).mp rfl) ?_)),
    fun st1 ⟨hm1, hc, hpc⟩ => .done _ (.inr (toEnd hA (swapped h hA hm1) hpc ?_ ?_)), trivial⟩
  · exfalso
    have e := hc.1
    simp only [SBool.eval, CmpOp.apply, low_W64, Sym.eval] at e
    rw [show E.regs .r13 = _ from hA.r13, show E.regs .r12 = _ from hA.r12] at e
    simp only [BitVec.ult, BitVec.toNat_ofNat, Width.bits, Nat.reducePow] at e
    rw [Nat.mod_eq_of_lt (by omega_only [hi, hn24]), Nat.mod_eq_of_lt (by omega_only [hi, hn24])] at e
    have hlt : i - 1 < i + 1 := by omega
    simp [hlt] at e
  · rw [gt_ne ((ce _ hc.2.1).mp rfl), c0 _ hc.1]; rfl
  · rw [gt_ne ((ce _ hc.2.2.1).mp rfl), c0 _ hc.2.1]; rfl
  · exact Classical.byContradiction fun hne => absurd ((cj _ hc.1).mpr hne) (by decide)
  · rw [gt_ne ((ce _ hc.2.2.1).mp rfl), c0 _ hc.2.1]; rfl
  · rw [gt_eq (Classical.byContradiction fun hne => absurd ((ce _ hc.2.1).mpr hne) (by decide)), c1 _ hc.1]; rfl
  · rw [gt_eq (Classical.byContradiction fun hne => absurd ((ce _ hc.2.2.1).mpr hne) (by decide)), c1 _ hc.2.1]; rfl
  · exact Classical.byContradiction fun hne => absurd ((cj _ hc.1).mpr hne) (by decide)
  · rw [gt_eq (Classical.byContradiction fun hne => absurd ((ce _ hc.2.2.1).mpr hne) (by decide)), c1 _ hc.2.1]; rfl

end

end

end X86.Pilot.GrpOrd
