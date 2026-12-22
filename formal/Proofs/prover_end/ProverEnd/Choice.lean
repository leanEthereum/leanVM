module

public import ProverEnd.End
public import ProverEnd.Complete
import LeanVM.Prover.Witness

/-!
# An execution of a valid input is a valid choice

`modelCompleteness` and `machineBytes_eq_proof` read a `CompletenessChoice` in scope
(`CompletenessChoice.Valid`: a valid execution, a committed size at most `2^30`, a rate in `1..=4`).
`validChoice_of_execute`: the execution `Exec.execute` gives a program of fewer than `2^30`
instructions is one, at a rate in `1..=4`, where the stack of its sizes fits (`StackFits`, the
machine-code side's, from `MuIsStackLog` and `prove_execution` returning bytes,
`stackFits_of_mu`): the witness then exists (`specSide`), and a witness is a valid execution within
the cap (`isSome_witness?_iff`).
-/

namespace ProverEnd

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Extraction
open ProverAsm.Model.End

@[expose] public section

/-- **An execution of a valid input is a valid choice** at a rate in `1..=4`, where the stack of
its sizes fits. -/
theorem validChoice_of_execute {prog : LeanIsaProgram} {input : PublicInput} {adv : Exec.Advice}
    {t : Execution prog} {ρ : Nat} (hlog : prog.logSize < 30)
    (he : Exec.execute prog input adv = .ok t) (hρ : 1 ≤ ρ ∧ ρ ≤ 4) (hfit : StackFits prog t) :
    CompletenessChoice.Valid ⟨prog, input, t, ρ⟩ := by
  obtain ⟨R, -, hw, -⟩ := specSide (adv := adv) hlog he
  obtain ⟨hv, hcap⟩ := (isSome_witness?_iff prog input t).1 (hw.2 (hfit _ R.replay))
  exact ⟨hv, hcap, hρ⟩

end

end ProverEnd
