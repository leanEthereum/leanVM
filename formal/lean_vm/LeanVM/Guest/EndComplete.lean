/-
  LeanVM.Guest.EndComplete

  What B1 gives of `main` for the completeness end theorem: its uniform placed relation on a layout
  within the budget.
-/

module

public import LeanVM.Guest.Complete
public import LeanVM.Guest.Memory.HonestMain
public import LeanVM.Guest.AcceptableChild
public import LeanVM.Guest.CoreRef

/-!
# `main`'s completeness within a budget

`MainComplete fs cert cnt b` is what the completeness of `main` (B1) gives for `NodeRelation` within the
limits and the caps agreeing: a consistent layout `L` in `[2, N)`, `N ≤ 2^30` words within the budget's words, on
every memory holding which and the statement's digest at words `0`, `1` `main` holds by a tree placed at `0`
(`RelAtIn`'s tree) within the budget's instruction counts. The counts are bounded on that tree, the one
completeness builds, not on every valid tree: `main`'s and its children's counts are hints, which a valid tree
pins only up to Keccak-256 collisions.
-/

namespace LeanVM.Guest.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Node
open LeanVM.Guest.B1 (LowDef)
open LeanVM.Guest.B1.Main (LConsistent Layout MemL)

@[expose] public section

variable (fs : FnId → ℕ) (cert : FnId → V → ℕ) (cnt : Tree → Opcode → ℕ) (b : Budget)

/-- **`main`'s completeness within the budget** (B1, `main` last): for `NodeRelation` within the
limits, the caps agreeing, the budget's size within `2^30`, a consistent layout of
`N` words, `N` within the budget, on every memory of `2^logMem N` words holding which with the
statement's digest as its header `main` holds by a tree placed at `0`, of `N` words, loading from
its own data or its header, within the budget's instruction counts. -/
def MainComplete : Prop :=
  ∀ iv s w, NodeRelation bytecode iv s w → GuestLimits s w → ChildrenOk bytecode iv w → b.size (work s w) ≤ 2 ^ 30 →
    ∃ (N : ℕ) (L : Layout), LConsistent L ∧ (∀ q ∈ L, 2 ≤ q.1 ∧ q.1 + q.2.length ≤ N) ∧
      N ≤ 2 ^ 30 ∧ N ≤ b.words.eval (work s w) ∧
      ∀ rd, LowDef (logMem N) rd → MemL rd L → rd 1 = some (hdrOf (statementDigest iv s)).1 →
        rd g = some (hdrOf (statementDigest iv s)).2 →
          ∃ t : Tree, t.name = fn_idx% «main» ∧ t.Valid coreProgram rd [] [] ∧ t.BufsOk coreProgram ∧
            t.Placed coreProgram fs cert (0, t.block fs coreProgram.loop) ∧ t.total fs = N ∧
            t.LoadsIn coreProgram fs cert (fun i => i < 2) (0, t.block fs coreProgram.loop) ∧
            ∀ op, cnt t op ≤ (b.instrs op).eval (work s w)

end
end LeanVM.Guest.End
