module

public import NativeRustcVmX64.KeccakGkr.VerifyLayer.CheckA
public import NativeRustcVmX64.KeccakGkr.VerifyLayer.B26

/-! The first check uses the received cubic product and the old claim. It does not
sample or consume any further transcript message; execution reaches the squeeze at `b35`. -/

namespace NativeRustcVmX64.KeccakGkr.VerifyLayer

open NativeRustcX64 NativeRustcX64.Sym NativeVm.Model NativeRustcVmX64.Transcript
open NativeRustcVmX64.Vm.VerifyLayer
open LeanVM.Protocol.Verifier

private theorem readFoldSize (ls : List Nat) (acc : Array EW) (s : TState) {out : Array EW} {s' : TState}
    (hr : (ls.foldlM (fun (acc : Array EW) _ ↦ do pure (acc.push (← readScalar))) acc : VM (Array EW)).run s =
      some (out, s')) : out.size = acc.size + ls.length := by
  induction ls generalizing acc s with
  | nil =>
    have he : acc = out := congrArg Prod.fst (Option.some.inj hr)
    simp [he]
  | cons _ ls ih =>
    cases hx : readScalar.run s with
    | none =>
      simp only [List.foldlM_cons, StateT.run_bind, Option.bind_eq_bind, hx, Option.bind_none,
        reduceCtorEq] at hr
    | some res =>
      obtain ⟨x, t⟩ := res
      simp only [List.foldlM_cons, StateT.run_bind, Option.bind_eq_bind, hx, Option.bind_some,
        StateT.run_pure] at hr
      have h := ih (acc.push x) t hr
      simp only [List.length_cons, Array.size_push] at h ⊢
      omega

public section

variable [Host] {a : NativeRustcVm.Region} {s : TState} {c : KeccakClaimW} {m0 : MachineData} {k : Nat}

/-- From successful product read through the first check, to direct cubic sampling on the
same transcript state, or to the native rejection path. -/
theorem checkAFromProduct (hp : Placed code k)
    (hmul : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    (hek : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.EqKernel.entryLabel) EqKernelPre EqKernelPost)
    (hsum : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.SumE.entryLabel) SumEPre SumEPost)
    (hpre : VerifyLayerPre a s c m0) {p : Array EW} {s1 : TState} {d : MachineData}
    (hr : (readScalars productBits).run s = some (p, s1)) (hProduct : ProductRead m0 a p s1 d)
    (cont : ∀ d', AfterA m0 a c p s1 d' → runL s c m0 = rest2 c p s1 →
      Eventually (step1 Host.exe) (Goal a s c m0) ⟨d', Host.addrOf (k + b35Offset)⟩) :
    Eventually (step1 Host.exe) (Goal a s c m0) ⟨d, Host.addrOf (k + b3Offset)⟩ := by
  have hsize : p.size = productBits := by
    simpa using readFoldSize (List.range productBits) #[] s hr
  have hRun : runL s c m0 = rest1 (reg m0 .rsi).toNat (stepN m0) c p s1 := by
    unfold runL
    rw [run_rest, hr]
    rfl
  exact firstCheckPrefix hp hmul hek hpre hProduct hsize fun _ hLive hCount hSecond hFirst ↦
    checkAEnd hp hmul hsum hpre hLive hCount hSecond hFirst hRun cont

end
end NativeRustcVmX64.KeccakGkr.VerifyLayer
