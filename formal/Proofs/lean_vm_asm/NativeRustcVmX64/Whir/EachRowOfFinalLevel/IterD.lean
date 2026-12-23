module

public import NativeRustcVmX64.Whir.EachRowOfFinalLevel.IterC
public import NativeRustcVmX64.Whir.EachRowOfFinalLevel.Start

/-! Read the `Some` tag and check all three cubic limbs, advancing only on equality. -/

namespace NativeRustcVmX64.Whir.EachRowOfFinalLevel

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVm.Transcript
open NativeRustcVmX64.Vm.EachRowOfFinalLevel
open NativeRustcVmX64.Transcript (infix_of load4_of_tag)
open NativeRustcVm (Region WordAt)

set_option linter.concreteInstances false

public section

variable [Host] {a : Region} {q : BitVec 64} {rows : RowsW} {mu k j : Nat} {m0 m : MachineData}

private theorem keep_fold {m' : MachineData} {T : SState} {v : EW} (h : FoldRegs m0 m v j)
    (hm : Match (EnvF m0 m [] 0) T m')
    (hregs : RegFacts T [(.rbp, .reg .rbp), (.r15, .reg .r15), (.r12, .reg .r12), (.r13, .reg .r13), (.r14, .reg .r14)]) :
    FoldRegs m0 m' v j :=
  ⟨(rv hm (hregs (.rbp, .reg .rbp) (by simp))).trans h.rbp,
    (rv hm (hregs (.r15, .reg .r15) (by simp))).trans h.r15,
    (rv hm (hregs (.r12, .reg .r12) (by simp))).trans h.r12,
    (rv hm (hregs (.r13, .reg .r13) (by simp))).trans h.r13,
    (rv hm (hregs (.r14, .reg .r14) (by simp))).trans h.r14⟩

private theorem limb_branch {ds : List Directive} {i o : Nat} {T : SState} {r : Reg64} {x y : UInt64} {v : EW}
    (h : EachRowFinalPre a q rows mu m0) (hp : Placed code k) (hf : FR m0 8 m) (low : Low m0 m.dmem)
    (hfold : FoldRegs m0 m v j) (hj : j < (qsOf m0).size)
    (hk : ds.IsInfixAt Host.prog (k + i)) (hx : exec ds frameS = some (T, .cond (.not (.cmp .eq .W64 (.reg r) (.load 0 o 8))) label_7))
    (hmem : T.mem = []) (hsp : T.reg .rsp = some (.ptr 0 8))
    (hregs : RegFacts T [(.rbp, .reg .rbp), (.r15, .reg .r15), (.r12, .reg .r12), (.r13, .reg .r13), (.r14, .reg .r14)])
    (hr : reg m r = x.toBitVec) (hw : WordAt m.dmem (loc m0 o) y)
    (hbad : x ≠ y → okOf rows mu m0 (qsOf m0)[j] = false)
    (cont : ∀ m', FR m0 8 m' → m'.dmem = m.dmem → FoldRegs m0 m' v j → x = y →
      Eventually (step1 Host.exe) (Done rows mu m0) ⟨m', Host.addrOf (k + (i + ds.length))⟩) :
    Eventually (step1 Host.exe) (Done rows mu m0) ⟨m, Host.addrOf (k + i)⟩ := by
  refine branch (lay h) hf hk hx hmem hsp fun st hfr hd hs hpc ↦ ?_
  have he : (EnvF m0 m [] 0).load 0 o 8 = y.toBitVec := NativeRustcVmX64.Arrays.load_word hw
  have er : (EnvF m0 m [] 0).regs r = x.toBitVec := hr
  have fv := keep_fold hfold hs hregs
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, er, he] at hpc
  by_cases e : x = y
  · simp only [e, beq_self_eq_true, Bool.not_true, Bool.false_eq_true, ite_false, Nat.add_assoc] at hpc
    obtain ⟨d, pc⟩ := st
    change pc = _ at hpc
    subst pc
    exact cont d hfr hd fv e
  · have hh : x.toBitVec ≠ y.toBitVec := fun he ↦ e (UInt64.eq_of_toBitVec_eq he)
    simp only [beq_eq_false_iff_ne.mpr hh, Bool.not_false, ite_true, hp.label label_7_at] at hpc
    obtain ⟨d, pc⟩ := st
    change pc = _ at hpc
    subst pc
    exact finish_bad h hp hfr (hd.symm ▸ low) hj fv.r14 (hbad e)

private theorem tag_branch (h : EachRowFinalPre a q rows mu m0) (hp : Placed code k) (hf : FR m0 8 m)
    {v : EW} (hr : FoldRegs m0 m v j) (ht : WordAt m.dmem (loc m0 112) 1)
    (cont : ∀ m', FR m0 8 m' → m'.dmem = m.dmem → FoldRegs m0 m' v j →
      Eventually (step1 Host.exe) (Done rows mu m0) ⟨m', Host.addrOf (k + b10Offset)⟩) :
    Eventually (step1 Host.exe) (Done rows mu m0) ⟨m, Host.addrOf (k + b9Offset)⟩ := by
  refine branch (lay h) hf (infix_of b9_in_code (by simp [b9]) hp) (after_eq run_b9 ▸ run_b9)
    rfl rfl fun st hfr hd hs hpc ↦ ?_
  have he : (EnvF m0 m [] 0).load 0 112 4 = 1#64 := load4_of_tag (.inr rfl) ht
  simp only [SBool.eval, Sym.eval, CmpOp.apply, he, beq_self_eq_true, Bool.not_true, Bool.false_eq_true,
    ite_false, Nat.add_assoc, b9_next] at hpc
  obtain ⟨d, pc⟩ := st
  change pc = _ at hpc
  subst pc
  exact cont d hfr hd (keep_fold hr hs (by rw [after_eq run_b9]; native_decide))

omit [Host] in
private theorem equal_limbs {x y : EW} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) :
    x = y := by
  cases x
  cases y
  simp_all

set_option maxHeartbeats 600000 in
theorem compare_residual (h : EachRowFinalPre a q rows mu m0) (hp : Placed code k)
    (hi : Iter rows mu m0 j m) (hj : j < (qsOf m0).size) {ws : Array UInt64}
    (hleaf : rows.leaf (qsOf m0)[j] = some ws) {d : MachineData}
    (hf : FR m0 8 d) (low : Low m0 d.dmem) (hfold : FoldRegs m0 d (foldFor m0 ws) j)
    (hres : OptEWAt d.dmem (loc m0 112) (some (resFor m0 mu (qsOf m0)[j])))
    (cont : ∀ m', Iter rows mu m0 (j + 1) m' →
      Eventually (step1 Host.exe) (Done rows mu m0) ⟨m', Host.addrOf (k + b2Offset)⟩) :
    Eventually (step1 Host.exe) (Done rows mu m0) ⟨d, Host.addrOf (k + b9Offset)⟩ := by
  let x := foldFor m0 ws
  let y := resFor m0 mu (qsOf m0)[j]
  have hok : okOf rows mu m0 (qsOf m0)[j] = (x == y) := by simp only [okOf, EachRow.leafOk, hleaf, Option.elim_some]; rfl
  have bad (he : x ≠ y) : okOf rows mu m0 (qsOf m0)[j] = false := by rw [hok, beq_eq_false_iff_ne.mpr he]
  obtain ⟨ht, hv⟩ := hres
  obtain ⟨hw0, hw1, hw2⟩ := NativeRustcVm.ewAt_iff.mp hv
  have h0 : WordAt d.dmem (loc m0 120) y.c0 := by simpa only [loc, off, NativeRustcVm.addr_add_add] using hw0
  have h1 : WordAt d.dmem (loc m0 128) y.c1 := by simpa only [loc, off, NativeRustcVm.addr_add_add] using hw1
  have h2 : WordAt d.dmem (loc m0 136) y.c2 := by simpa only [loc, off, NativeRustcVm.addr_add_add] using hw2
  refine tag_branch h hp hf hfold ht fun d0 hf0 hd0 fv0 ↦ ?_
  refine limb_branch h hp hf0 (hd0.symm ▸ low) fv0 hj (infix_of b10_in_code (by simp [b10]) hp)
    (after_eq run_b10 ▸ run_b10) rfl rfl (by rw [after_eq run_b10]; native_decide) fv0.rbp (hd0.symm ▸ h0)
    (fun h ↦ bad fun e ↦ h (congrArg EW.c0 e)) ?_
  rw [b10_next]
  intro d1 hf1 hd1 fv1 eq0
  have hd1' := hd1.trans hd0
  refine limb_branch h hp hf1 (hd1'.symm ▸ low) fv1 hj (infix_of b11_in_code (by simp [b11]) hp)
    (after_eq run_b11 ▸ run_b11) rfl rfl (by rw [after_eq run_b11]; native_decide) fv1.r15 (hd1'.symm ▸ h1)
    (fun h ↦ bad fun e ↦ h (congrArg EW.c1 e)) ?_
  rw [b11_next]
  intro d2 hf2 hd2 fv2 eq1
  have hd2' := hd2.trans hd1'
  refine branch (lay h) hf2 (infix_of b12_in_code (by simp [b12]) hp) (after_eq run_b12 ▸ run_b12)
    rfl rfl fun st hfr hd hs hpc ↦ ?_
  have er : (EnvF m0 d2 [] 0).regs .r12 = x.c2.toBitVec := fv2.r12
  have hw' : WordAt d2.dmem (loc m0 136) y.c2 := hd2'.symm ▸ h2
  have hw : (EnvF m0 d2 [] 0).load 0 136 8 = y.c2.toBitVec := NativeRustcVmX64.Arrays.load_word hw'
  simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, er, hw] at hpc
  have hl' : Low m0 st.data.dmem := (hd.trans hd2').symm ▸ low
  by_cases e : x.c2 = y.c2
  · simp only [e, beq_self_eq_true, ite_true, hp.label label_1_at] at hpc
    have he : x = y := equal_limbs eq0 eq1 e
    have hrax : reg st.data .rax = qBytes (j + 1) := by
      rw [rv hs (r := .rax) (v := .bin .add .W64 (.reg .r14) (.lit 8)) rfl]
      change reg d2 .r14 + 8#64 = _
      rw [fv2.r14, qBytes, qBytes, Nat.mul_succ, BitVec.ofNat_add]
    obtain ⟨dm, pc⟩ := st
    change pc = _ at hpc
    subst pc
    refine cont dm ⟨hfr, hl', by omega, ?_, hrax, (rv hs (r := .r15) (v := .reg .r13) rfl).trans fv2.r13⟩
    intro i hi' hj'
    by_cases hn : i = j
    · subst i; simp [hok, he]
    · exact hi.checked i hi' (by omega)
  · have hh : x.c2.toBitVec ≠ y.c2.toBitVec := fun he ↦ e (UInt64.eq_of_toBitVec_eq he)
    simp only [beq_eq_false_iff_ne.mpr hh, Bool.false_eq_true, ite_false, Nat.add_assoc, b12_next] at hpc
    obtain ⟨dm, pc⟩ := st
    change pc = _ at hpc
    subst pc
    exact finish_bad h hp hfr hl' hj ((rv hs (r := .r14) (v := .reg .r14) rfl).trans fv2.r14)
      (bad fun he ↦ e (congrArg EW.c2 he))

end
end NativeRustcVmX64.Whir.EachRowOfFinalLevel
