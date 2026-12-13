/-
  Guest.Functions.Main.MainGoalsDvT

  `main`'s `da_verify` on an honest run, by a tree of its honest shape (`Da.dvNH`) at the direct DA
  witness's row count and padded log.

  The witness and `Da.MatrixWitness.Opens` are Benedikt Wagner's LeanDA formalization, as ported here.
-/

module

public import Guest.Functions.Da.DvShape
public import Guest.Functions.Da.Witness
import Guest.Coverage
import Guest.Functions.Da.AtBase

/-!
# `da_verify` on an honest run, its honest shape

`hDvNH w`: `da_verify`'s honest shape on the directly held DA claim's witness (no constraint
without one).
-/

namespace LeanVM.Guest.Functions.Main

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Node Common
open LeanVM.Guest.Coverage (coveragePlan)
open LeanVM.Guest.Functions (CompleteAtD CompleteAtDT Returns)
open LeanVM.Guest.Functions.Da (reads_of_memL exists_of_length_succ wLog)

@[expose] public section

/-- **`da_verify`'s honest shape on the checked DA claim's witness.** -/
def hDvNH (w : NodeWitness) : Tree → Prop :=
  (w.daMatrix.map fun p => Da.dvNH p.2.rows.length (wLog p.2)).getD fun _ => True

variable {bytecode : List K} {iv : Digest256} {s : NodeStatement} {w : NodeWitness}

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ) (fp : ℕ)

end
end LeanVM.Guest.Functions.Main
