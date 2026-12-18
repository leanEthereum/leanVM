module

public import NativeRustcVmX64.Tables.TableTerms.SumStep
public import Bridge.NativeRustcVmX64.Code.Vm.BufEW30Extend.Names
public import Bridge.NativeRustcVmX64.Code.Vm.ConstraintsW.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Dot.Names
public import Bridge.NativeRustcVmX64.Code.Vm.EWMul.Names
public import Bridge.NativeRustcVmX64.Code.Vm.Evaluate.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TStateReadScalars.Names
public import Bridge.NativeRustcVmX64.Code.Vm.TableTerms.Names

/-!
# `table_terms` meets its contract (x86-64)

`entry` (`b0`), then for each of the six tables: its evaluations (`read_step`, `b1` to `b3`),
the constraints' dot product (`cons_step`, `b4`, `b5`), the three form evaluations and their
weighted contribution (`eval_forms`, `weight_step`, `b6` to `b10`), its point (`point_step`,
`b11`, `b12`), and the running sum (`sum_step`, `b13`). The exits return `Some` after the sixth
row, or `None` if the transcript rejected an evaluation.
-/

namespace NativeRustcVmX64.Tables.TableTerms

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Transcript NativeRustcVm.Transcript
open NativeVm.Model NativeRustcVm.Tables NativeRustcVm.Layout NativeRustcVm.Bus
open NativeRustcVmX64.Tables.Body NativeRustcVmX64.Sumcheck NativeRustcVmX64.Vm.TableTerms

public section

variable [Host] {k : Nat}

/-- **`table_terms` meets its contract.** -/
theorem tableTerms_spec (hp : Placed code k)
    (hrs : ∀ a s, Spec (Labels.label NativeRustcVmX64.Vm.TStateReadScalars.entryLabel) (ReadScalarsPre a s) (ReadScalarsPost a s))
    (hcw : Spec (Labels.label NativeRustcVmX64.Vm.ConstraintsW.entryLabel) ConstraintsWPre ConstraintsWPost)
    (hdot : Spec (Labels.label NativeRustcVmX64.Vm.Dot.entryLabel) DotPre DotPost)
    (hev : ∀ f, Spec (Labels.label NativeRustcVmX64.Vm.Evaluate.entryLabel) (EvaluatePre f) (EvaluatePost f))
    (hext : Spec (Labels.label NativeRustcVmX64.Vm.BufEW30Extend.entryLabel) (BufEWExtendPre 30) (BufEWExtendPost 30))
    (hmul : Spec (Labels.label NativeRustcVmX64.Vm.EWMul.entryLabel) EWMulPre EWMulPost)
    {a : NativeRustcVm.Region} {s : TState} {heights : Array Nat} {forms : Array (Array FormW)} :
    Spec (Labels.label NativeRustcVmX64.Vm.TableTerms.entryLabel) (TableTermsPre a s heights forms)
      (TableTermsPost a s heights forms) := by
  intro m0 h
  rw [lbl_entry hp]
  have hh : heights.size = 6 := (Pre.hts h).1.trans NativeVm.Math.Tables.tablesW_size
  have hf : forms.size = 6 := forms_size h
  refine entry hp h fun d H ↦ ?_
  have loop : ∀ n i acc si d, 6 - i = n → i < 6 → Head a s heights forms m0 i acc si d →
      Eventually (step1 Host.exe) (Goal a s heights forms m0) ⟨d, Host.addrOf (k + NativeRustcVmX64.Vm.TableTerms.b1Offset)⟩ := by
    intro n
    induction n with
    | zero => intro i _ _ _ hn hi; omega
    | succ n ih =>
      intro i acc si d hn hi H
      refine read_step hp h hh hf hrs hi H fun xs s' d1 R1 ↦ ?_
      refine cons_step hp h hcw hdot hi R1 fun d2 C2 ↦ ?_
      refine eval_forms hp h hev hi C2 (NativeRustcVm.Sumcheck.readScalars_size R1.rs) fun d3 C3 ↦ ?_
      refine weight_step hp h hdot hmul hi C3 fun d4 W4 ↦ ?_
      refine point_step hp h hext hi W4 fun d5 P5 ↦ ?_
      refine sum_step hp h hh hf hi R1.run R1.cur R1.rs P5 fun acc' d6 H6 ↦
        ⟨fun hlt ↦ ih (i + 1) acc' s' d6 (by omega) hlt H6,
          fun heq ↦ exit_some hp h hh hf (heq ▸ H6)⟩
  exact loop 6 0 _ _ d rfl (by omega) H

end

end NativeRustcVmX64.Tables.TableTerms
