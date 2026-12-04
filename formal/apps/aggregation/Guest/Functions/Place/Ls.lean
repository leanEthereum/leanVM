/-
  Guest.Functions.Place.Ls

  `level_residual_slow` complete placed, at every specialization: the statement.
-/

module

public import Guest.Functions.Place.HelperAt
public import Guest.Functions.Bits.QueryWindowsAt
public import Guest.Functions.Whir.SlowSpec
public import Guest.Functions.Whir.Config
public import Guest.Functions.Whir.HelperTables
public import Guest.Lift.RegD

/-!
# `level_residual_slow`, placed

`level_residual_slow__L{pre}_L{yr}_L{vo}(positions, fold_cs, tail_cs, λ, z, g^(Q / resBatch), g^(Q % resBatch))`
returns `0` at `z = 0` and, at `z = 1`, the unfactored sum over its `Q` positions (`slowVal`).

**The statement** (`LsAtO`): on every memory holding the caller's words `Lin` (the positions `p k`,
`k < Q`, at `positions`, the challenges `cs t` at `fold_cs` for `t < pre` and at `tail_cs` for the
`yr` after, all where `RegPtrs` says), at a flag `z ∈ {0, 1}`, the helper relates its arguments to
`slowVal`, within the optional bound. `level_residual_slow_completeAt_Spec`: every entry of `lrsTable`
at every query count `resBatch ≤ Q ≤ 2^20`, at no bound and, frames below `2^32`, within every bound of
its trees on the arguments of that count.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open LeanVM.Guest.Functions.Whir
open Common.Parameters
open Common.Parameters (gen)

@[expose] public section

/-- **`level_residual_slow` at `(name, pre, yr, vo)` and `Q` queries, placed at an optional words bound**: its loads
among the caller's words, on every memory holding the positions `p` and the challenges `cs`, at a flag `z ∈ {0, 1}`,
complete, returning `slowVal`. -/
def LsAtO (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (name : FnId) (Q pre yr vo : ℕ)
    (Bd : Option ℕ) : Prop :=
  ∀ (Lin : Layout) (P F T lam z : E) (p cs : ℕ → E), (z = 0 ∨ z = 1) →
    RegPtrs [(0, Q), (1, pre), (2, yr)] [P, F, T, lam, z, gen ^ (Q / resBatch), gen ^ (Q % resBatch)]
      (RegionL Lin) →
    (∀ rd, LowDef κ rd → MemL rd Lin →
      (∀ k < Q, LoadHolds rd P k (p k)) ∧ (∀ t < pre, LoadHolds rd F t (cs t)) ∧
        ∀ j < yr, LoadHolds rd T j (cs (pre + j))) →
    CompleteAtO fs cert κ name Lin [P, F, T, lam, z, gen ^ (Q / resBatch), gen ^ (Q % resBatch)]
      (Returns [slowVal Q (pre + yr) vo p cs lam z]) Bd

/-- **`level_residual_slow` is complete placed at every specialization**: for frame runs fitting their frames, their
cells consecutive, on memories defined below `2^κ`, at every entry of `lrsTable` and query count
`resBatch ≤ Q ≤ 2^20`, at no bound and, frames below `2^32`, within every bound of its trees on the arguments of that
count. -/
def level_residual_slow_completeAt_Spec : Prop :=
  ∀ (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ), Lift.RunsFit fs cert → RunsConsec cert →
    11 ≤ κ → ∀ e ∈ lrsTable, ∀ Q, resBatch ≤ Q → Q ≤ 2 ^ 20 → ∀ Bd : Option ℕ,
      (∀ B ∈ Bd, (∀ f, fs f < 2 ^ 32) ∧
        TotalLeOn coreProgram fs e.1 (fun a ↦ a.getD 5 0 = ofK (addressOfIndex (Q / resBatch)) ∧
          a.getD 6 0 = ofK (addressOfIndex (Q % resBatch))) (fun _ ↦ B)) →
      LsAtO fs cert κ e.1 Q e.2.1 e.2.2.1 e.2.2.2.1 Bd

end
end LeanVM.Guest.Functions
