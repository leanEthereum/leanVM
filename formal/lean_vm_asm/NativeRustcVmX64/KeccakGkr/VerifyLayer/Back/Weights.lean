module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.WeightsEntry
public import NativeRustcVmX64.KeccakGkr.VerifyLayer.Back.WeightsStore

/-! # The complete 1600-iteration layer weights loop -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model
open NativeRustcVmX64.Vm.VerifyLayer

public section

variable [Host] {m0 : MachineData} {a : NativeRustcVm.Region} {s s6 : TState} {c : KeccakClaimW}
  {ch b : EW} {pt lp t : Array EW} {k : Nat}

theorem weights_loop (hp : Placed code k) (hpre : VerifyLayerPre a s c m0)
    (hsm : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    (hpt : pt.size ≤ 30) (hlp : lp.size = 11) {R : MachineState → Prop}
    (done : ∀ d', Body m0 (wFront m0) 24 d' → WMem m0 a c ch b pt lp t s6 1600 d'.dmem →
      reg d' .r8 = sA m0 → Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + NativeRustcVmX64.Vm.VerifyLayer.b79Offset)⟩) :
    ∀ n j d, 1600 - j = n → WHead m0 a c ch b pt lp t s6 j d →
      Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + NativeRustcVmX64.Vm.VerifyLayer.b74Offset)⟩ := by
  intro n
  induction n with
  | zero =>
    intro j d hn h
    have := h.lt
    omega
  | succ n ih =>
    intro j d hn h
    refine weights_head hp hpre h fun d1 h1 hc1 ha1 hsi1 hdi1 ↦ ?_
    refine weights_four hp hpre hpt hlp h1 hsi1 hdi1 fun d2 h2 hk2 hbx2 hw32 ↦ ?_
    refine weights_three_index hp hpre h2 ((hk2 .rcx (by simp)).trans hc1)
      ((hk2 .rax (by simp)).trans ha1) fun d3 h3 hd3 hk3 ha3 ↦ ?_
    refine weights_three hp hpre hlp h3 ha3
      ((hk3 .rdi (by simp)).trans ((hk2 .rdi (by simp)).trans hdi1))
      fun d4 h4 hd4 hbx4 he3 ↦ ?_
    refine weights_mul hp hpre hsm hpt hlp h4
      (hbx4.trans ((hk3 .rbx (by simp)).trans hbx2)) (by rw [hd4, hd3]; exact hw32) he3
      fun d5 h5 ↦ ?_
    exact weights_store hp hpre hpt hlp h.lt h5
      (fun d6 h6 ↦ ih (j + 1) d6 (by omega) h6) done

theorem weights_run (hp : Placed code k) (hpre : VerifyLayerPre a s c m0)
    (hsf : Spec (Labels.label NativeRustcVmX64.Vm.ScaledFill.entryLabel) ScaledFillPre
      ScaledFillPost)
    (hsm : Spec (Labels.label NativeRustcVmX64.Vm.ScaledMul.entryLabel) ScaledMulPre ScaledMulPost)
    {d : MachineData} (h : C6 m0 a c ch b pt lp t s6 d) {R : MachineState → Prop}
    (done : ∀ d', Body m0 (wFront m0) 24 d' → WMem m0 a c ch b pt lp t s6 1600 d'.dmem →
      reg d' .r8 = sA m0 → Eventually (step1 Host.exe) R ⟨d', Host.addrOf (k + NativeRustcVmX64.Vm.VerifyLayer.b79Offset)⟩) :
    Eventually (step1 Host.exe) R ⟨d, Host.addrOf (k + NativeRustcVmX64.Vm.VerifyLayer.b68Offset)⟩ :=
  weights_entry hp hpre hsf h fun d' h' ↦ weights_loop hp hpre hsm
    (by rw [h.psz]; exact (claimPt hpre (fun _ h ↦ h) h.body).1) h.lsz done 1600 0 d' rfl h'

end

end NativeRustcVmX64.KeccakGkr.VerifyLayer
