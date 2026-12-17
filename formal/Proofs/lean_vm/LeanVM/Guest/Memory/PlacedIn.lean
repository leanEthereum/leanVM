/-
  LeanVM.Guest.Memory.PlacedIn

  A tree placed somewhere loading from a region: the placement-free trace of a callee's completeness.
-/

module

public import LeanVM.Core.Memory.Regions

/-!
# Placed somewhere, loading from a region

`Tree.PlacedIn P fs cert R t`: `t` is valid on some reader, within its buffers' sizes, and placed somewhere with
every load in `R` or its data. It does not name the placement, so a caller's predicate of its callees' trees can
carry it.
`loadsR_mono`, `Program.RelIn.mono`: loading from a region is monotone in the region.
-/

namespace LeanVM.Guest.Memory

open LeanVM.Core.Memory LeanVM.Parameters LeanVM.Semantics LeanVM.Core

@[expose] public section

/-- **A tree placed somewhere, loading from `R` or its data**, valid on some reader. -/
def _root_.LeanVM.Core.Memory.Tree.PlacedIn (P : Core.Program) (fs : FnId → ℕ) (cert : FnId → V → ℕ) (R : ℕ → Prop) (t : Tree) :
    Prop :=
  ∃ (p : ℕ × ℕ) (rd : Reader) (args rets : List E), t.Valid P rd args rets ∧ t.BufsOk P ∧
    t.Placed P fs cert p ∧ t.LoadsIn P fs cert R p

variable {P : Core.Program}

mutual
/-- **Loads in `R` are loads in a larger region.** -/
theorem loadsR_mono {R R' : ℕ → Prop} (hR : ∀ i, R i → R' i) : ∀ t : Tree, t.LoadsR P R → t.LoadsR P R'
  | .node _ _ _ kids, h => by
    rw [Tree.LoadsR] at h ⊢
    exact ⟨fun A hA => let ⟨i, e, hi⟩ := h.1 A hA; ⟨i, e, hR i hi⟩, loadsRKids_mono hR kids h.2⟩
  | .phantom .., _ => by rw [Tree.LoadsR]; trivial

/-- `loadsR_mono` of the callees. -/
theorem loadsRKids_mono {R R' : ℕ → Prop} (hR : ∀ i, R i → R' i) :
    ∀ ks : List Tree, Tree.LoadsRKids P R ks → Tree.LoadsRKids P R' ks
  | [], _ => by rw [Tree.LoadsRKids]; trivial
  | k :: ks, h => by
    rw [Tree.LoadsRKids] at h ⊢
    exact ⟨loadsR_mono hR k h.1, loadsRKids_mono hR ks h.2⟩
end

/-- **A relation loading from `R` loads from a larger region.** -/
theorem _root_.LeanVM.Core.Program.RelIn.mono {rd : Reader} {R R' : ℕ → Prop} {f : FnId}
    {args rets : List E} (h : P.RelIn rd R f args rets) (hR : ∀ i, R i → R' i) : P.RelIn rd R' f args rets :=
  let ⟨t, hn, hv, hb, hl⟩ := h
  ⟨t, hn, hv, hb, loadsR_mono hR t hl⟩

end

end LeanVM.Guest.Memory
