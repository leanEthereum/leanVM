/-
  LeanVM.Guest.Memory.UniformF

  The uniform placed completeness with the caller's words depending on the frame pointer, and a
  callee read at its frame pointer (`KidF`).
-/

module

public import LeanVM.Guest.Memory.Uniform

/-!
# Caller's words at the frame pointer

`CompleteAtB` fixes the caller's words `Lin` and quantifies over the frame pointer. A callee that
stores pointers into its own frame in its caller's memory (`keccak_layer` writes the addresses of
its buffers into its caller's record) reads caller's words that depend on where it is placed:
the form with `Lin : ℕ → Layout` and the results' `Out` read at the frame pointer
(a caller ties its record's words to the callee's buffers there).

`kidsFromIn_of_kidsGB` (`B1/KeccakGkr/FlatGB.lean`) composes such callees along a caller's calls, their
frame pointers `fps` chosen before the memory, so the caller can build its own words (the record) from them. A
`KidF` is a callee read at its frame pointer.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-- A call whose caller's words depend on the callee's frame pointer. -/
structure KidF where
  f : FnId
  taken : Bool
  args : List E
  Lin : ℕ → Layout
  Out : ℕ → List E → Layout → Prop

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {kfB : KidF → ℕ}

/-! ## Within bounds -/

/-- **Complete at every frame pointer, the caller's words a function of it, within `B` words**, before the memory. -/
def CompleteAtFB (fs : FnId → ℕ) (cert : FnId → V → ℕ) (k : ℕ) (f : FnId)
    (Lin : ℕ → Layout) (args : List E) (Out : ℕ → List E → Layout → Prop) (B : ℕ) : Prop :=
  ∀ fp, ∃ (n : ℕ) (Lown : Layout) (rets : List E) (Lout : Layout), n ≤ B ∧ Out fp rets Lout ∧
    Within (Lout ++ Lown) fp n ∧ DisjL (Lout ++ Lown) ∧ ∀ rd, LowDef k rd →
      MemL rd (Lout ++ Lown ++ Lin fp) →
      RelAtIn coreProgram fs cert rd (RegionL (Lin fp)) (RegionL Lout) fp n f args rets

theorem CompleteAtB.toFB {k : ℕ} {f : FnId} {Lin : Layout} {args : List E}
    {Out : List E → Layout → Prop} {B : ℕ} (h : CompleteAtB fs cert k f Lin args Out B) :
    CompleteAtFB fs cert k f (fun _ => Lin) args (fun _ => Out) B := fun fp =>
  let ⟨n, Lown, rets, Lout, ho, hw, hd, hn, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩

end
end LeanVM.Guest.B1
