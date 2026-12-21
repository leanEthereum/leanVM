module

public import Bridge.NativeRustcVmArm.Code.Vm.BufEW30Extend.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Dot.Names
public import Bridge.NativeRustcVmArm.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmArm.Code.Vm.Evaluate.Names
public import Bridge.NativeRustcVmArm.Code.Vm.TStateReadScalars.Names
public import NativeRustcVmArm.Tables.TableTerms.Read
public import NativeRustcVmArm.Tables.TableTerms.Next

/-!
# `table_terms`: the loop over the six tables

From the head before table `i`: its evaluations (`read_step`), forms (`forms_step`), weighted sum
(`mul_step`), point (`ext_step`), and the running sum (`next_step`), to the head before table
`i + 1` or, after the sixth, the exit (`body`); all six by induction (`loop`).
-/

namespace NativeRustcVmArm.Tables.TableTerms

open NativeRustcArm NativeRustcArm.Sym NativeRustcVmArm.Ring NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Tables NativeRustcVm.Layout NativeRustcVmArm.Vm.TableTerms
open NativeRustcVm (BufEWAt)

public section

variable [Host] {k : Nat} {a : NativeRustcVm.Region} {s : TState} {heights : Array Nat}
  {forms : Array (Array FormW)} {m0 : MachineData}

/-- The callees' contracts. -/
structure Callees : Prop where
  rs : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.TStateReadScalars.entryLabel) (ReadScalarsPre a s) (ReadScalarsPost a s)
  dot : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Dot.entryLabel) DotPre DotPost
  ev : ∀ f, Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.Evaluate.entryLabel) (EvaluatePre f) (EvaluatePost f)
  ext : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.BufEW30Extend.entryLabel) (BufEWExtendPre 30) (BufEWExtendPost 30)
  mul : Spec (Kraken.Labels.label! NativeRustcVmArm.Vm.EWMul.entryLabel) EWMulPre EWMulPost

/-- **Table `i`**, from the head before it. -/
theorem body (hp : Placed code k) (h : TableTermsPre a s heights forms m0)
    (hh : heights.size = 6) (hf : forms.size = 6) (C : Callees) {i : Nat} (hi : i < 6)
    (contL : i + 1 < 6 → ∀ acc si m, Head a s heights forms m0 (i + 1) acc si m →
      Eventually (step1 Host.exe) (Goal a s heights forms m0) ⟨m, Host.addrOf (k + NativeRustcVmArm.Vm.TableTerms.b1Offset)⟩)
    (acc : Acc) (si : TState) (m : MachineData) (H : Head a s heights forms m0 i acc si m) :
    Eventually (step1 Host.exe) (Goal a s heights forms m0) ⟨m, Host.addrOf (k + NativeRustcVmArm.Vm.TableTerms.b1Offset)⟩ := by
  obtain ⟨f, o⟩ := acc
  refine read_step hp h hh hf C.rs hi H fun xs s' m1 hr It1 ↦ ?_
  have hxs := NativeRustcVm.Sumcheck.readScalars_size hr
  refine forms_step hp h C.ev C.dot hi It1 hxs fun m2 It2 hfd ↦ ?_
  refine mul_step hp h C.mul hi It2 hfd fun m3 It3 hprod ↦ ?_
  refine ext_step hp h C.ext hi It3 hprod fun m4 E ↦ ?_
  exact next_step hp h hh hf hi H.run hr E (fun hi1 m' Hn ↦ contL hi1 _ _ m' Hn)
    (fun _ m' Hn ↦ exit_some hp h hh hf Hn)

/-- **The tables from `i`.** -/
theorem loop (hp : Placed code k) (h : TableTermsPre a s heights forms m0)
    (hh : heights.size = 6) (hf : forms.size = 6) (C : Callees) :
    ∀ n i, i + n = 5 → ∀ acc si m, Head a s heights forms m0 i acc si m →
      Eventually (step1 Host.exe) (Goal a s heights forms m0) ⟨m, Host.addrOf (k + NativeRustcVmArm.Vm.TableTerms.b1Offset)⟩ := by
  intro n
  induction n with
  | zero => exact fun i hi ↦ body hp h hh hf C (by omega) fun h' ↦ absurd h' (by omega)
  | succ n ih => exact fun i hi ↦ body hp h hh hf C (by omega) fun _ ↦ ih (i + 1) (by omega)

end

end NativeRustcVmArm.Tables.TableTerms
