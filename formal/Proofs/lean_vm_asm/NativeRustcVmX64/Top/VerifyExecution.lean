module

public import NativeRustcVmX64.Top.VerifyExecution.Start
public import NativeRustcVmX64.Top.VerifyExecution.Commit
public import NativeRustcVmX64.Top.VerifyExecution.Tables
public import NativeRustcVmX64.Top.VerifyExecution.Keccak

/-! The placed `verify_execution` follows the model's walk, from the announced sizes to the
bytecode's claim. Each call's failing test returns `0` through the same epilogue. -/

namespace NativeRustcVmX64.Top.VerifyExecution

open NativeRustcX64 NativeRustcVmX64.Vm.VerifyExecution NativeRustcVmX64.Transcript
open NativeVm.Model
open NativeRustcVm (Region)

public section

variable [Host] {k : Nat}

/-- `verify_execution` meets its contract from those of its callees. -/
theorem verifyExecution_spec (hp : Placed code k)
    (hras : ∀ n a s, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.ReadAnnouncedSizes.entryLabel)
      (ReadAnnouncedSizesPre n a s) (ReadAnnouncedSizesPost n a s))
    (hcs : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.CommitStack.entryLabel)
      (CommitStackPre a s) (CommitStackPost a s))
    (hro : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.ReadOod.entryLabel)
      (ReadOodPre a s) (ReadOodPost a s))
    (hbb : ∀ a s L, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.VerifyBusBalance.entryLabel)
      (VerifyBusBalancePre a s L) (VerifyBusBalancePost a s L))
    (htp : ∀ a s layout bus, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.TablePhase.entryLabel)
      (TablePhasePre a s layout bus) (TablePhasePost a s layout bus))
    (htc : ∀ evals cs, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.TableColumnClaims.entryLabel)
      (TableColumnClaimsPre evals cs) (TableColumnClaimsPost evals cs))
    (hpi : ∀ a s layout pub cs, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.PublicInputPhase.entryLabel)
      (PublicInputPhasePre a s layout pub cs) (PublicInputPhasePost a s layout pub cs))
    (hkp : ∀ a s layout evals, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.KeccakPhase.entryLabel)
      (KeccakPhasePre a s layout evals) (KeccakPhasePost a s layout evals))
    (hrs : ∀ a s, Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.RingSwitch.entryLabel)
      (RingSwitchPre a s) (RingSwitchPost a s))
    (hvso : ∀ a s layout target coefficients point slices cs z value,
      Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.VerifyStackedOpening.entryLabel)
        (VerifyStackedOpeningPre a s layout target coefficients point slices cs z value)
        (VerifyStackedOpeningPost a s layout target coefficients point cs z value))
    (hpe : Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.ProgramEvaluate.entryLabel) ProgramEvaluatePre
      ProgramEvaluatePost)
    (a : Region) (s : TState) :
    Spec (Kraken.Labels.label! NativeRustcVmX64.Vm.VerifyExecution.entryLabel) (VerifyExecutionPre a s)
      (VerifyExecutionPost a s) := by
  intro m0 hpre
  rw [lbl_entry hp]
  refine Eventually.mono (readSizes hp hras hpre ?_) ?_
  · intro L rate s' st g h hpc hrdx hr14 hbp hts hroots hL hsl hvc hheight hP
    refine callCommit hp hcs hro hbb g h hpc hrdx hr14 hbp hts hroots hL hsl ?_
    intro ood st h hpc hrate hrbp hr14 hn s hts hroots hop hL bus hbus hcl hcs hood
    refine callTables hp htp htc hpi g h hpc hrate hrbp hr14 hn hP hts hroots hop hL
      (Nat.le_succ_of_le hvc) hbus hcl hcs hood ?_
    intro st h hpc hrate hn hbus s hts hroots hop hL ev hev hk1 hk2 cs hcs hood
    exact callKeccak hp hkp hrs hvso hpe g h hpc hts hroots hop hrate hn hbus hL
      (Nat.le_trans (by decide) hheight) hev hk1 hk2 hcs hood
  · intro st h
    obtain ⟨hpc, hsp, hok, hnext, hsame, hsaved⟩ := h
    refine ⟨hpc, hsp, fun p hp ↦ ?_, hsame, hsaved⟩
    rw [pubE_eq hp]
    exact ⟨hok, hnext⟩

end
end NativeRustcVmX64.Top.VerifyExecution
