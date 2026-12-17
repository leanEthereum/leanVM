/-
  LeanVM.Guest.EndComplete

  The completeness end theorem's `honest` piece from its owners' forms: B1's uniform placed
  relation of `main` on a layout within the budget, the checker's certificate facts, and the
  instruction counts' invariance under the re-choice of temporaries.
-/

module

public import LeanVM.Guest.Complete
public import LeanVM.Guest.Memory.HonestMain
public import LeanVM.Guest.Data.NameStrings
import LeanVM.Guest.Memory.GuestFresh
import LeanVM.Semantics.Lemmas

/-!
# Completeness, the `honest` piece

`MainComplete cert cnt b` is what the completeness of `main` (B1) gives for `NodeRelation` within the
limits and the children's openings agreeing: a consistent layout `L`
in `[2, N)`, `N ≤ 2^30` words within the budget's words, on every memory holding which and the statement's digest at words `0`, `1` `main` holds by
a tree placed at `0` (`RelAtIn`'s tree) within the budget's
instruction counts. The counts are bounded on that tree, the one completeness builds, not on every
valid tree: `main`'s and its children's counts are hints, which a valid tree pins only up to
Keccak-256 collisions. `KFactsAll` is the checker's certificate facts for every tree of `main` (`B1.Main.KFacts`), and `CntRetemp cnt` that the counts do not
see the temporaries' values (`Tree.retemp`).
-/

namespace LeanVM.Guest.End

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory LeanVM.Node
open LeanVM.Guest.B1 (LowDef)
open LeanVM.Guest.B1.Main (KFacts imageOf LConsistent Layout MemL)

@[expose] public section

variable (fs : FnId → ℕ) (H : Inst → ℕ → E × E) (C : Inst → List (ℕ × E))
  (cert : FnId → V → ℕ) (cnt : Tree → Opcode → ℕ) (b : Budget)

/-- **`main`'s completeness within the budget** (B1, `main` last): for `NodeRelation` within the
limits, the children's openings agreeing, the budget's size within `2^30`, a consistent layout of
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

/-- **The certificate's facts for every tree of `main`** (the checker). -/
def KFactsAll : Prop :=
  ∀ hdr (T : Tree), T.name = fn_idx% «main» → KFacts coreProgram fs cert H C hdr T

/-- **The instruction counts do not see the temporaries' values.** -/
def CntRetemp : Prop :=
  ∀ (ν : ℕ → FnId → Val → V → E) (t : Tree), cnt (t.retemp coreProgram fs ν (0, t.block fs coreProgram.loop)) = cnt t

variable {fs H C cert cnt b}

end

end LeanVM.Guest.End
