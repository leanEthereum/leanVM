module

public import NativeRustcVmArm.Ring.Coeff.Ends

namespace NativeRustcVmArm.Ring.Coeff

open NativeRustcArm NativeRustcArm.Sym
open NativeRustcVmArm.Vm.RingCoefficients

section
variable [Host] {k : Nat} {m0 : MachineData}

private theorem turn (hp : Placed code k) (h : P m0)
    (hmul : Spec (Labels.label Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hsq : Spec (Labels.label Vm.EWSqIter.entryLabel) EWSqIterPre EWSqIterPost)
    {p : Nat} {m : MachineData} (hd : Head m0 p m) :
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k+b2Offset) ∧ Head m0 (p+1) st.data) ∨
      (st.pc = Host.addrOf (k+b19Offset) ∧ Done m0 st.data)) ⟨m, Host.addrOf (k+b2Offset)⟩ := by
  refine step_head h (hb b2_in_code (by native_decide) hp) hmul hd fun m hd ↦ ?_
  rw [Nat.add_assoc, b2_next]
  refine step_mul h (j := 0) (by native_decide) (hb b3_in_code (by native_decide) hp) run_b3 hmul hd (by native_decide) rfl rfl rfl rfl fun m hd ↦ ?_
  rw [Nat.add_assoc, b3_next]
  refine step_mul h (j := 1) (by native_decide) (hb b4_in_code (by native_decide) hp) run_b4 hmul hd (by native_decide) rfl rfl rfl rfl fun m hd ↦ ?_
  rw [Nat.add_assoc, b4_next]
  refine step_mul h (j := 2) (by native_decide) (hb b5_in_code (by native_decide) hp) run_b5 hmul hd (by native_decide) rfl rfl rfl rfl fun m hd ↦ ?_
  rw [Nat.add_assoc, b5_next]
  refine step_mul h (j := 3) (by native_decide) (hb b6_in_code (by native_decide) hp) run_b6 hmul hd (by native_decide) rfl rfl rfl rfl fun m hd ↦ ?_
  rw [Nat.add_assoc, b6_next]
  refine step_mul h (j := 4) (by native_decide) (hb b7_in_code (by native_decide) hp) run_b7 hmul hd (by native_decide) rfl rfl rfl rfl fun m hd ↦ ?_
  rw [Nat.add_assoc, b7_next]
  refine step_mul h (j := 5) (by native_decide) (hb b8_in_code (by native_decide) hp) run_b8 hmul hd (by native_decide) rfl rfl rfl rfl fun m hd ↦ ?_
  rw [Nat.add_assoc, b8_next]
  refine step_mul h (j := 6) (by native_decide) (hb b9_in_code (by native_decide) hp) run_b9 hmul hd (by native_decide) rfl rfl rfl rfl fun m hd ↦ ?_
  rw [Nat.add_assoc, b9_next]
  refine step_sq0 h (hb b10_in_code (by native_decide) hp) hsq hd fun m hd ↦ ?_
  rw [Nat.add_assoc, b10_next]
  refine step_sq h (j := 0) (by native_decide) (hb b11_in_code (by native_decide) hp) run_b11 hsq hd (by native_decide) rfl rfl rfl rfl fun m hd ↦ ?_
  rw [Nat.add_assoc, b11_next]
  refine step_sq h (j := 1) (by native_decide) (hb b12_in_code (by native_decide) hp) run_b12 hsq hd (by native_decide) rfl rfl rfl rfl fun m hd ↦ ?_
  rw [Nat.add_assoc, b12_next]
  refine step_sq h (j := 2) (by native_decide) (hb b13_in_code (by native_decide) hp) run_b13 hsq hd (by native_decide) rfl rfl rfl rfl fun m hd ↦ ?_
  rw [Nat.add_assoc, b13_next]
  refine step_sq h (j := 3) (by native_decide) (hb b14_in_code (by native_decide) hp) run_b14 hsq hd (by native_decide) rfl rfl rfl rfl fun m hd ↦ ?_
  rw [Nat.add_assoc, b14_next]
  refine step_sq h (j := 4) (by native_decide) (hb b15_in_code (by native_decide) hp) run_b15 hsq hd (by native_decide) rfl rfl rfl rfl fun m hd ↦ ?_
  rw [Nat.add_assoc, b15_next]
  refine step_sq h (j := 5) (by native_decide) (hb b16_in_code (by native_decide) hp) run_b16 hsq hd (by native_decide) rfl rfl rfl rfl fun m hd ↦ ?_
  rw [Nat.add_assoc, b16_next]
  refine step_sq h (j := 6) (by native_decide) (hb b17_in_code (by native_decide) hp) run_b17 hsq hd (by native_decide) rfl rfl rfl rfl fun m hd ↦ ?_
  rw [Nat.add_assoc, b17_next]
  exact step_tail h hp hd

/-- `ring_coefficients` copies `g` locally, then writes all eight eight-element rows. -/
public theorem ringCoefficients_spec (hp : Placed code k)
    (hmemcpy : Spec (Labels.label Vm.Memcpy.entryLabel) MemcpyPre MemcpyPost)
    (hmul : Spec (Labels.label Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hsq : Spec (Labels.label Vm.EWSqIter.entryLabel) EWSqIterPre EWSqIterPost) :
    Spec (Labels.label entryLabel) RingCoefficientsPre RingCoefficientsPost := by
  intro m0 hpre
  have h := P.intro hpre
  rw [hp.label entry_at]
  refine step_entry hp h hmemcpy fun m hd ↦ ?_
  refine Eventually.bind (p := fun st ↦ st.pc = Host.addrOf (k+b19Offset) ∧ Done m0 st.data) ?_
    fun ⟨m,pc⟩ ⟨hpc,hD⟩ ↦ by cases hpc; exact step_exit h hp hD
  refine Sym.loop (I := fun n st ↦ ∃ p, n = 8-p ∧ st.pc = Host.addrOf (k+b2Offset) ∧ Head m0 p st.data)
    (fun n ⟨m,pc⟩ ⟨p,hn,hpc,hH⟩ ↦ ?_) ⟨0,rfl,rfl,hd⟩
  simp only at hpc
  subst pc
  refine (turn hp h hmul hsq hH).mono fun st hs ↦ ?_
  rcases hs with ⟨hpc,hH'⟩ | hD
  · exact .inr ⟨8-(p+1), by have := hH.lt; omega, p+1, rfl,hpc,hH'⟩
  · exact .inl hD

end

end NativeRustcVmArm.Ring.Coeff
