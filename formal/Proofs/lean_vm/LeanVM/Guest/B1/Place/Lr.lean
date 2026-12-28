/-
  LeanVM.Guest.B1.Place.Lr

  `level_residual` complete placed, at every specialization of `lrTable`: the statement.
-/

module

public import LeanVM.Guest.B1.Place.HelperAt
public import LeanVM.Guest.B1.Bits.QueryWindowsAt
public import LeanVM.Guest.B1.Whir.HelperTables
public import LeanVM.Guest.B1.Whir.LrSound
public import LeanVM.Guest.Lift.RegD

/-!
# `level_residual`, placed

`level_residual__L{cols}(positions, row_d, mu, batches_g, rest_g)` (`lrBody loop1 loop2`) runs the
chains `h ← (h + P(p))·μ`, `hh ← (hh + f)·μ` over its `q` queries, `p` a query's position and `f` its
row's fold: the batches'
loop (`lrLoop1Body`, `resBatch` positions an iteration, its chains a `HeapBuf` of `2(q/resBatch +
1)` cells), then, when `8 ∤ q`, the rest's loop (`lrLoop2Body`, its chains a second `HeapBuf`), and
returns the chains' ends (`MeaningLevelResidual`'s values).

**The statement**: on every memory holding the caller's words `Lin` (the positions `p i`, `i < q`, at `queries`, their
folds `fo (p i)` in the fold cells, an honest query's fold being a function of its position, row `D s`, `s < cols`, of
`basis_d` at `row_d`, all where `RegPtrs` and `FoldReg` say), the helper relates `[queries, row_d, μ]` to the chains'
ends.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)
open LeanVM.Guest.B1.Whir
open LeanVM.Protocol.Verifier hiding Layout

@[expose] public section

/-- The chains' ends `level_residual` returns over the positions `p` and their folds `fo`, the row
`D`, at `μ`. -/
def lrRet (q cols : ℕ) (D : ℕ → E) (p : ℕ → E) (fo : E → E) (M : E) : E × E :=
  resFold (lrP cols D) M (0, 0) ((List.range q).map fun i ↦ (p i, fo (p i)))

/-- The fold cells of the `q` queries at `P` lie in the region `R`. -/
def FoldReg (P : E) (q : ℕ) (R : ℕ → Prop) : Prop :=
  ∀ t < q, ∃ i, P.limb 0 * addressOfIndex (qFold + t) = addressOfIndex i ∧ R i

end
end LeanVM.Guest.B1

namespace LeanVM.Guest.B1.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1 LeanVM.Guest.B1.Whir
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-- **The statement** at one query count `q`. -/
def LrAtOq (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (name : FnId) (cols q : ℕ) (Bd : Option ℕ) :
    Prop :=
  ∀ (Lin : Layout) (P BD M : E) (D p : ℕ → E) (fo : E → E),
    RegPtrs [(0, q), (1, cols)] [P, BD, M, gen ^ (q / resBatch), gen ^ (q % resBatch)] (RegionL Lin) →
    FoldReg P q (RegionL Lin) →
    (∀ rd, LowDef κ rd → MemL rd Lin →
      (∀ i < q, LoadHolds rd P i (p i)) ∧ (∀ i < q, LoadHolds rd P (qFold + i) (fo (p i))) ∧
        ∀ s < cols, LoadHolds rd BD s (D s)) →
    CompleteAtO fs cert κ name Lin [P, BD, M, gen ^ (q / resBatch), gen ^ (q % resBatch)]
      (Returns [(lrRet q cols D p fo M).1, (lrRet q cols D p fo M).2]) Bd

end
end LeanVM.Guest.B1.Arm
