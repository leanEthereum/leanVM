module

public import ProverEnd.Opening
public import Bridge.ProverAsm.Statement.Whir.Follows
public import LeanVM.Prover.Ntt

/-!
# The stack's tree is the opening's honest commitment

The WHIR opening's contract (lane A's C10, `ProverAsm.Statement.Whir.X64.OpenArgs.trees`) runs
the specification beside the one tree `stackTree μ ρ stack`, the tree of `stackWordFast`'s rows that
`commit_keeping` builds. `treesAgree_stackTree`: that tree agrees (`TreesAgree`) with `lean_vm`'s
honest commitment `stackCommit μ ρ q` of the stack whose values are `stack`, from
`stackWordFast_eq`; it is the hypothesis `accepts_opening` and `accepts_opening_leanIsa` take.
-/

namespace ProverEnd

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Whir.Complete LeanVM.Prover
open LeanVM.Prover.Enc

@[expose] public section

/-- **The stack's tree agrees with the honest commitment**: for a stack of `2^μ` cells, `μ ≤ 64`,
whose values are `stack`, the tree `stackTree μ ρ stack` has `stackCommit μ ρ q`'s height and word,
whatever leaf count it is paired with. -/
theorem treesAgree_stackTree {μ : ℕ} (hμ : μ ≤ 64) (ρ : ℕ) (q : Column μ) {stack : List K}
    (hs : stack.toArray = q.values.toArray) (n : ℕ) :
    TreesAgree [stackCommit μ ρ q] [(ProverAsm.Statement.Whir.stackTree μ ρ stack, n)] := by
  refine .cons ⟨rfl, ?_⟩ .nil
  show stackWordFast μ ρ stack.toArray = stackWord μ ρ q
  rw [hs]
  exact stackWordFast_eq hμ ρ q

end

end ProverEnd
