module

public import NativeRustcVmX64.KeccakGkr.KeccakOpen.Check.Arrays

namespace NativeRustcVmX64.KeccakGkr.KeccakOpen

open NativeRustcX64 NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVm (Region)

@[expose] public section

abbrev ArithmeticPost (S : Nat) (v : EW) (m m' : MachineData) : Prop :=
  ewRet m' = v ∧ Saved m m' ∧ NativeRustcVm.SameOutside m.dmem m'.dmem
    (NativeRustcVm.InRange (stackBelow m S) S)

end

public section

variable [Host]

theorem check_mle_spec
    (hs : Spec (Labels.label NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval.entryLabel)
      MleOfMultilinearEvalPre MleOfMultilinearEvalPost) (lhs rhs : Array EW) :
    Spec (Labels.label NativeRustcVmX64.Vm.MultilinearEvalByOfMultilinearEval.entryLabel)
      (fun m ↦ MleOfMultilinearEvalPre m ∧ slice m (reg m .rsi) (reg m .rdx) = lhs ∧
        slice m (reg m .rcx) (reg m .r8) = rhs)
      (ArithmeticPost mleStack (multilinearEval lhs rhs)) := by
  intro m ⟨hp, hl, hr⟩
  exact (hs m hp).mono fun st ⟨hpc, hsp, hv, hc, hsv⟩ ↦
    ⟨hpc, hsp, by rwa [hl, hr] at hv, hsv, check_changes hc⟩

theorem check_eq_spec (hs : Spec (Labels.label NativeRustcVmX64.Vm.EqEval.entryLabel)
      EqEvalPre EqEvalPost) (lhs rhs : Array EW) :
    Spec (Labels.label NativeRustcVmX64.Vm.EqEval.entryLabel)
      (fun m ↦ EqEvalPre m ∧ slice m (reg m .rdi) (reg m .rsi) = lhs ∧
        slice m (reg m .rdx) (reg m .rcx) = rhs)
      (ArithmeticPost eqEvalStack (eqEval lhs rhs)) := by
  intro m ⟨hp, hl, hr⟩
  exact (hs m hp).mono fun st ⟨hpc, hsp, hv, hc, hsv⟩ ↦
    ⟨hpc, hsp, by rwa [hl, hr] at hv, hsv, check_changes hc⟩

theorem check_dot_spec (hs : Spec (Labels.label NativeRustcVmX64.Vm.Dot.entryLabel)
      DotPre DotPost) (lhs rhs : Array EW) :
    Spec (Labels.label NativeRustcVmX64.Vm.Dot.entryLabel)
      (fun m ↦ DotPre m ∧ slice m (reg m .rdi) (reg m .rsi) = lhs ∧
        slice m (reg m .rdx) (reg m .rcx) = rhs)
      (ArithmeticPost dotStack (dot lhs rhs)) := by
  intro m ⟨hp, hl, hr⟩
  exact (hs m hp).mono fun st ⟨hpc, hsp, hv, hc, hsv⟩ ↦
    ⟨hpc, hsp, by rwa [hl, hr] at hv, hsv, check_changes hc⟩

theorem check_mul_spec (hs : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (lhs rhs : EW) : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel)
      (fun m ↦ EWMulPre m ∧ reg m .rdi = lhs.c0.toBitVec ∧ reg m .rsi = lhs.c1.toBitVec ∧
        reg m .rdx = rhs.c0.toBitVec ∧ reg m .rcx = rhs.c1.toBitVec)
      (ArithmeticPost ewMulStack (lhs * rhs)) := by
  intro m ⟨hp, hdi, hsi, hdx, hcx⟩
  refine (hs m hp).mono fun st ⟨hpc, hsp, hl, hh, hc, hsv⟩ ↦ ⟨hpc, hsp, ?_, hsv, hc⟩
  rw [hdi, hsi, hdx, hcx, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec,
    UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec] at hl hh
  change (⟨UInt64.ofBitVec (reg st.data .rax), UInt64.ofBitVec (reg st.data .rdx)⟩ : EW) = lhs * rhs
  rw [hl, hh, UInt64.ofBitVec_toBitVec, UInt64.ofBitVec_toBitVec]
  cases lhs; cases rhs; rfl

omit [Host] in
theorem check_ret0 {d : MachineData} {v : EW} (h : ewRet d = v) : reg d .rax = v.c0.toBitVec :=
  congrArg (fun x : EW ↦ x.c0.toBitVec) h

omit [Host] in
theorem check_ret1 {d : MachineData} {v : EW} (h : ewRet d = v) : reg d .rdx = v.c1.toBitVec :=
  congrArg (fun x : EW ↦ x.c1.toBitVec) h

end

end NativeRustcVmX64.KeccakGkr.KeccakOpen
