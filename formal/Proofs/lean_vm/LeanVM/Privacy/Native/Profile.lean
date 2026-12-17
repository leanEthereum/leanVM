module

public import LeanVM.Privacy.Native.Budget
public import LeanVM.Privacy.Native.Widths

/-!
# The widths of the verifier's commitments, discharged

`Budget.lean` counts the verifier's calls under `LeanVmCommitWidths`: every commitment the leanVM
verifier program reaches has leaves of at most `192` words. It holds by the structural width bound
of the program (`Widths.widthsLE_leanVmProgram`), read along a history
(`Widths.WidthsLE.commit_after`), so the verifier's budget at the wrapper's bytecode of `2^24`
instructions holds with no hypothesis (`Wrapper.verifierBudget`).
-/

@[expose] public section

namespace LeanVM.Privacy

open LeanVM.Protocol.Compile

/-- **Every commitment of the leanVM verifier program has leaves of at most `192` words**, at
every bytecode and public input and after every history. -/
theorem leanVmCommitWidths : LeanVmCommitWidths := fun bytecode publicInput ↦
  (Widths.widthsLE_leanVmProgram bytecode publicInput).commit_after

variable {s : ChildStatement} {R : Type}

/-- **The verifier's budget at the wrapper's bytecode**: with a bytecode of `2^24` instructions,
the wrapper's verifier makes fewer than `2^24` calls on every proof. -/
theorem Wrapper.verifierBudget (g : Wrapper s R) (h : g.program.logSize = 24) :
    g.VerifierBudget (2 ^ 24) :=
  g.verifierBudget_of_logSize leanVmCommitWidths h

end LeanVM.Privacy

end
