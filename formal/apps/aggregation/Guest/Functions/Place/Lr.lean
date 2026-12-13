/-
  Guest.Functions.Place.Lr

  `level_residual` complete placed, at every specialization of `lrTable`: the statement.
-/

module

public import Guest.Functions.Place.HelperAt
public import Guest.Functions.Bits.QueryWindowsAt
public import Guest.Functions.Whir.HelperTables
public import Guest.Functions.Whir.LrSound
public import Guest.Lift.RegD

/-!
# `level_residual`, placed

`level_residual__L{cols}_L{nhs}_L{hbits}(positions, row_d, hs, mu, batches_g, rest_g)`
(`lrBody loop1 loop2`) runs the chains `h ← (h + P(p))·μ`, `hh ← (hh + H(p) + f)·μ` over its `q` queries, `p`
a query's position and `f` its row's fold: the batches'
loop (`lrLoop1Body`, `resBatch` positions an iteration, its chains a `HeapBuf` of `2(q/resBatch +
1)` cells), then, when `8 ∤ q`, the rest's loop (`lrLoop2Body`, its chains a second `HeapBuf`), and
returns the chains' ends (`MeaningLevelResidual`'s values).

**The statement** (`LrAtD`): on every memory holding the caller's words `Lin` (the positions `p i`,
`i < q`, at `queries`, their folds `fo (p i)` in the fold cells, an honest query's fold being a
function of its position, row `D s`, `s < cols`, of `basis_d` at `row_d`, the high part's `nhs`
coefficients at `hs`, all where `RegPtrs` and `FoldReg` say), the helper relates
`[queries, row_d, hs, μ]` to the chains' ends. `level_residual_completeAt_Spec`: every entry of `lrTable`.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open LeanVM.Guest.Functions.Whir
open Common.Parameters
open LeanVM.Protocol.Verifier hiding Layout

@[expose] public section

/-- The chains' ends `level_residual` returns over the positions `p` and their folds `fo`, the row
`D`, the high part `hsv`, at `μ`. -/
def lrRet (q cols nhs hbits : ℕ) (D : ℕ → E) (hsv : List E) (p : ℕ → E) (fo : E → E) (M : E) : E × E :=
  resFold (lrP cols D) (lrH cols nhs hbits hsv) M (0, 0) ((List.range q).map fun i ↦ (p i, fo (p i)))

/-- The fold cells of the `q` queries at `P` lie in the region `R`. -/
def FoldReg (P : E) (q : ℕ) (R : ℕ → Prop) : Prop :=
  ∀ t < q, ∃ i, P.limb 0 * addressOfIndex (qFold + t) = addressOfIndex i ∧ R i

/-- **`level_residual` at `(name, cols, nhs, hbits)`, placed**: at every query count
`resBatch ≤ q < ordG` (its arguments `g^(q / resBatch)`, `g^(q % resBatch)`), its loads among the
caller's words, on every memory holding the positions `p`, their folds `fo`, the row `D` and the
high part `hsv`, complete, returning the chains' ends. -/
def LrAtD (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (name : FnId)
    (cols nhs hbits : ℕ) : Prop :=
  ∀ (q : ℕ), resBatch ≤ q → q < ordG →
  ∀ (Lin : Layout) (P BD HS M : E) (D p : ℕ → E) (fo : E → E) (hsv : List E), hsv.length = nhs →
    RegPtrs [(0, q), (1, cols), (2, nhs)]
      [P, BD, HS, M, gen ^ (q / resBatch), gen ^ (q % resBatch)] (RegionL Lin) →
    FoldReg P q (RegionL Lin) →
    (∀ rd, LowDef κ rd → MemL rd Lin →
      (∀ i < q, LoadHolds rd P i (p i)) ∧ (∀ i < q, LoadHolds rd P (qFold + i) (fo (p i))) ∧
        (∀ s < cols, LoadHolds rd BD s (D s)) ∧ ∀ c < nhs, LoadHolds rd HS c (hsv.getD c 0)) →
    CompleteAtD fs cert κ name Lin [P, BD, HS, M, gen ^ (q / resBatch), gen ^ (q % resBatch)]
      (Returns [(lrRet q cols nhs hbits D hsv p fo M).1, (lrRet q cols nhs hbits D hsv p fo M).2])

/-- **`level_residual` is complete placed at every specialization**: for frame runs fitting their
frames, their cells consecutive, on memories defined below `2^κ`, each entry
`(name, cols, nhs, hbits, loop1, loop2)` of `lrTable` is `LrAtD`. -/
def level_residual_completeAt_Spec : Prop :=
  ∀ (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ), Lift.RunsFit fs cert → RunsConsec cert →
    11 ≤ κ → ∀ e ∈ lrTable, LrAtD fs cert κ e.1 e.2.1 e.2.2.1 e.2.2.2.1

end
end LeanVM.Guest.Functions

namespace LeanVM.Guest.Functions.Arm

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Functions LeanVM.Guest.Functions.Whir
open Common.Parameters
open LeanVM.Protocol.Verifier hiding Layout
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)

@[expose] public section

/-- `LrAtD` at an optional words bound, at query counts below `2^20`. -/
def LrAtO (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (name : FnId)
    (cols nhs hbits : ℕ) (Bd : Option ℕ) : Prop :=
  ∀ (q : ℕ), resBatch ≤ q → q ≤ 2 ^ 20 →
  ∀ (Lin : Layout) (P BD HS M : E) (D p : ℕ → E) (fo : E → E) (hsv : List E), hsv.length = nhs →
    RegPtrs [(0, q), (1, cols), (2, nhs)]
      [P, BD, HS, M, gen ^ (q / resBatch), gen ^ (q % resBatch)] (RegionL Lin) →
    FoldReg P q (RegionL Lin) →
    (∀ rd, LowDef κ rd → MemL rd Lin →
      (∀ i < q, LoadHolds rd P i (p i)) ∧ (∀ i < q, LoadHolds rd P (qFold + i) (fo (p i))) ∧
        (∀ s < cols, LoadHolds rd BD s (D s)) ∧ ∀ c < nhs, LoadHolds rd HS c (hsv.getD c 0)) →
    CompleteAtO fs cert κ name Lin [P, BD, HS, M, gen ^ (q / resBatch), gen ^ (q % resBatch)]
      (Returns [(lrRet q cols nhs hbits D hsv p fo M).1, (lrRet q cols nhs hbits D hsv p fo M).2]) Bd

/-- `LrAtO` at one query count `q`. -/
def LrAtOq (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (name : FnId)
    (cols nhs hbits q : ℕ) (Bd : Option ℕ) : Prop :=
  ∀ (Lin : Layout) (P BD HS M : E) (D p : ℕ → E) (fo : E → E) (hsv : List E), hsv.length = nhs →
    RegPtrs [(0, q), (1, cols), (2, nhs)]
      [P, BD, HS, M, gen ^ (q / resBatch), gen ^ (q % resBatch)] (RegionL Lin) →
    FoldReg P q (RegionL Lin) →
    (∀ rd, LowDef κ rd → MemL rd Lin →
      (∀ i < q, LoadHolds rd P i (p i)) ∧ (∀ i < q, LoadHolds rd P (qFold + i) (fo (p i))) ∧
        (∀ s < cols, LoadHolds rd BD s (D s)) ∧ ∀ c < nhs, LoadHolds rd HS c (hsv.getD c 0)) →
    CompleteAtO fs cert κ name Lin [P, BD, HS, M, gen ^ (q / resBatch), gen ^ (q % resBatch)]
      (Returns [(lrRet q cols nhs hbits D hsv p fo M).1, (lrRet q cols nhs hbits D hsv p fo M).2]) Bd

theorem LrAtO.q {fs : FnId → ℕ} {cert : FnId → V → ℕ} {κ : ℕ} {name : FnId} {cols nhs hbits : ℕ}
    {Bd : Option ℕ} (h : LrAtO fs cert κ name cols nhs hbits Bd) {q : ℕ} (h1 : resBatch ≤ q) (h2 : q ≤ 2 ^ 20) :
    LrAtOq fs cert κ name cols nhs hbits q Bd := h q h1 h2

end
end LeanVM.Guest.Functions.Arm
