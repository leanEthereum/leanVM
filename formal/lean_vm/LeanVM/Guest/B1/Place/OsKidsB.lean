/-
  LeanVM.Guest.B1.Place.OsKidsB

  `OsKids` within bounds: the callees in sequence, each entered one's tree within its name's bound
  `Bk`, so that the total is bounded before the memory. Ported from mumbai's
  `B1/Whir/OsKidsBd.lean`, the bounds by name.
-/

module

public import LeanVM.Guest.B1.Place.OsKids

/-!
# Callees in sequence within bounds

* `OsCompleteAtPB`: `OsCompleteAtP` within `B`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- The callees' bound is at most the calls' larger of frame and bound. -/
theorem os_kidsBound_le (σ : Val) (Lk : Layout) (Bk : FnId → ℕ) (cs : List Call) :
    kidsBound fs (fun k => Bk k.f) (osKidsOf σ Lk cs) ≤ (cs.map fun c => max (fs (tailKey c.f)) (Bk c.f)).sum := by
  induction cs with
  | nil => simp [kidsBound, osKidsOf]
  | cons c cs ih =>
    simp only [kidsBound, osKidsOf, List.map_cons, List.sum_cons] at ih ⊢
    refine Nat.add_le_add ?_ ih
    split
    · exact le_max_right _ _
    · exact le_max_left _ _

/-- **`OsCompleteAtP` within `B` words.** -/
def OsCompleteAtPB (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (f : FnId) (Lin : ℕ → Layout)
    (args rets : List E) (Lout : ℕ → Layout) (B : ℕ) : Prop :=
  ∀ fp, ∃ (n : ℕ) (Lown : Layout), Within (Lout fp ++ Lown) fp n ∧ DisjL (Lout fp ++ Lown) ∧ n ≤ B ∧
    ∀ rd, LowDef κ rd → MemL rd (Lout fp ++ Lown ++ Lin fp) →
      RelAtIn coreProgram fs cert rd (RegionL (Lin fp)) (RegionL (Lout fp)) fp n f args rets

/-- `OsLvKOk` within the bounds `Bk` by name. -/
structure OsLvKOkB (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (σ : Val) (Lk : Layout)
    (W S : ℕ → Layout) (Bk : FnId → ℕ) (k : OsLvK) : Prop where
  A : ∀ c ∈ k.A, c.taken = true →
    CompleteAtB fs cert κ c.f Lk (c.args.map σ) (Returns (c.rets.map σ)) (Bk c.f)
  taken : k.sq.taken = true
  sq : OsCompleteAtPB fs cert κ k.sq.f (fun p => Lk ++ W p) (k.sq.args.map σ) (k.sq.rets.map σ) S
    (Bk k.sq.f)
  B : ∀ p, ∀ c ∈ k.B, c.taken = true →
    CompleteAtB fs cert κ c.f (Lk ++ W p ++ S p) (c.args.map σ) (Returns (c.rets.map σ)) (Bk c.f)

end
end LeanVM.Guest.B1
