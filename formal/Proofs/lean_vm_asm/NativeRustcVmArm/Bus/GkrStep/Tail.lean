module

public import Bridge.NativeRustcVmArm.Code.Vm.TStateSampleChallenges.Names
public import NativeRustcVmArm.Bus.GkrStep.Prods

/-! Sample the new coordinates once the product check succeeds. -/

namespace NativeRustcVmArm.Bus.GkrStep

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Vm.GkrStep
open NativeVm.Model NativeRustcVmArm.Ring NativeRustcVm.Transcript NativeRustcVm.Bus
open NativeRustcVmArm.Bus.Gkr

public section

variable [Host] {a : NativeRustcVm.Region} {s0 : TState} {g0 : GkrStateW} {m0 : MachineData} {k : Nat}

/-- Sample the one or two new point coordinates into the frame at offset `1904`. -/
theorem coords_spec (hp : Placed code k) (h : GkrStepPre a s0 g0 m0)
    (hsm : ∀ s, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.TStateSampleChallenges.entryLabel)
      (SampleChallengesPre a s) (SampleChallengesPost a s))
    {xs h0 h1 h2 : Array EW} {s : TState} {m : MachineData}
    (heval : ∀ y s' m', AtEval a s0 g0 m0 xs y h0 h1 h2 s' m' →
      Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨m', Host.addrOf (k + b19Offset)⟩)
    (hi : AtTail a s0 g0 m0 xs h0 h1 h2 s m) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨m, Host.addrOf (k + b18Offset)⟩ := by
  refine run_local h hi.fr (b18_in_code.trans hp.1 (by decide)) run_b18 rfl (o := 1904) (n := 48)
    (by decide) (by decide) fun st hf hm hk ht hpc ↦ ?_
  have args := hi.args.block hm (by decide)
  have d := hi.dataAt.keep_before h (by decide) hk
  have e0 : st.data.regs.X0 = m0.regs.X0 := (reg_of hm (r := .X0) (r' := .X21) rfl).trans hi.args.transcript
  have e1 : st.data.regs.X1.toBitVec = loc m0 1904 := reg_loc hm (r := .X1) (o := 1904) rfl
  have e2 : st.data.regs.X2.toNat = m0.regs.X1.toNat :=
    congrArg UInt64.toNat ((reg_of hm (r := .X2) (r' := .X19) rfl).trans hi.args.step)
  have hs := pre_step h
  have hn : 24 * m0.regs.X1.toNat ≤ 48 := by omega
  let X := fun q ↦ InRange (loc m0 1904) (24 * m0.regs.X1.toNat) q ∨ InRange m0.regs.X0.toBitVec tstateBytes q
  have cx := ctx h
  have hat := at_ h hf
  rw [Nat.add_assoc, b18_next] at hpc
  refine Fr.callLocal (o := 1904) (n := 24 * m0.regs.X1.toNat) (X := X) hf h.1.2.1 le_samp
    keep_callee (slots_lo (by omega)) (by omega) (outs_not_frame h)
    (fun q hq ↦ hq.elim .inr fun z ↦ .inl (.inl z)) (hsm s) hpc ?_
    (fun m' hq ↦ ⟨NativeRustcVm.SameOutside.mono hq.2.1 fun q hz ↦ ?_, hq.2.2⟩)
    fun m' hf' hq hsv hs' ↦ ?_
  · refine ⟨hf.stackOk h.1 rfl le_samp, cx.rcAt hat le_samp, ?_, ?_, ?_⟩
    · rw [e0]; exact ht _ hi.ts
    · rw [e0]; exact cx.tstateOk hat le_samp
    · rw [e0, e1, e2]; exact cx.outOk hat le_samp (o := 1904) (by omega)
  · rw [e0, e1, e2] at hz
    exact hz.elim (.inr ∘ .inl) (fun hh ↦ hh.elim (.inr ∘ .inr) .inl)
  · obtain ⟨⟨ys, s', hr, hy, ht'⟩, -, -⟩ := hq
    rw [e0] at ht'
    rw [e1] at hy
    rw [e2] at hr
    have d' := d.keep_before h (by decide : 1832 ≤ 1904) (kept_call h hf le_samp (by omega) hs')
    refine heval ys s' m' ⟨hf', args.call hsv, d'.size, sampleChallenges_size hr, d'.xsAt, hy,
      d'.c0, d'.c1, d'.c2, d'.sz0, d'.sz1, d'.sz2, ht', ?_⟩
    rw [hi.run, hr]
    rfl

/-- The transition from the successful sumcheck to the first child evaluation. -/
theorem children_spec (hp : Placed code k) (h : GkrStepPre a s0 g0 m0)
    (hrs : ∀ s, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.TStateReadScalars.entryLabel)
      (ReadScalarsPre a s) (ReadScalarsPost a s))
    (hpr : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.ProdE.entryLabel) ProdEPre ProdEPost)
    (hpe : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.PolyEval.entryLabel) PolyEvalPre PolyEvalPost)
    (hsm : ∀ s, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.TStateSampleChallenges.entryLabel)
      (SampleChallengesPre a s) (SampleChallengesPost a s))
    {c cl : EW} {xs : Array EW} {s : TState} {m : MachineData}
    (heval : ∀ y h0 h1 h2 s' m', AtEval a s0 g0 m0 xs y h0 h1 h2 s' m' →
      Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨m', Host.addrOf (k + b19Offset)⟩)
    (hi : AtChildren a s0 g0 m0 c cl xs s m) :
    Eventually (step1 Host.exe) (Goal a s0 g0 m0) ⟨m, Host.addrOf (k + b5Offset)⟩ :=
  reads_spec hp h hrs (fun h0 h1 h2 _ _ hc ↦ prods_spec hp h hpr hpe
    (fun _ ht ↦ coords_spec hp h hsm (fun y ↦ heval y h0 h1 h2) ht) hc) hi

end
end NativeRustcVmArm.Bus.GkrStep
