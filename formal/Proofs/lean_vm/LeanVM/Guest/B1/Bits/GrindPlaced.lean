/-
  LeanVM.Guest.B1.Bits.GrindPlaced

  A word every memory holding the caller's words holds at a fixed address is one of theirs.
-/

module

public import LeanVM.Guest.B1.Bits.Grind
public import LeanVM.Guest.B1.Bits.GrindFwd
import LeanVM.Guest.B1.Bits.GrindWin
public import LeanVM.Guest.Memory.Uniform
public import LeanVM.Guest.Memory.PopsNil
public import LeanVM.Guest.Exact.Defs
import LeanVM.Core.Value.Bits

/-!
# Forced loads, placed

`forced_load_region`: a word that every memory holding the caller's words holds at a fixed address
is one of theirs.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Protocol.Verifier (gen kToNat)
open LeanVM.Guest.B1.Main (MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-! ## Forced words lie in the caller's -/

/-- **A word every memory holding the caller's words reads lies among them**: if every memory
defined below `2^κ` and holding `Lin` reads `v` through `p` at `off`, and one such memory exists,
the address is one of `Lin`'s. -/
theorem forced_load_region {κ : ℕ} {Lin : Main.Layout} {p : E} {off : ℕ} {v : E} {rd0 : Reader}
    (h0 : LowDef κ rd0) (hL0 : MemL rd0 Lin)
    (h : ∀ rd, LowDef κ rd → MemL rd Lin → LoadHolds rd p off v) :
    ∃ i, p.limb 0 * addressOfIndex off = addressOfIndex i ∧ RegionL Lin i := by
  classical
  by_contra hn
  let rd : Reader := fun a => if a = p.limb 0 * addressOfIndex off then some (v + 1) else rd0 a
  have hlow : LowDef κ rd := fun i hi => by
    by_cases hA : addressOfIndex i = p.limb 0 * addressOfIndex off
    · simp [rd, hA]
    · simp only [rd, hA, ↓reduceIte]; exact h0 i hi
  have hL : MemL rd Lin := fun q hq k hk => by
    obtain ⟨hk1, hk2⟩ := hL0 q hq k hk
    refine ⟨hk1, ?_⟩
    have hne : (ofK (addressOfIndex q.1)).limb 0 * addressOfIndex k ≠
        p.limb 0 * addressOfIndex off := by
      rw [Main.addr_ofK]
      intro he
      exact hn ⟨q.1 + k, he.symm, q, hq, by omega, by omega⟩
    simp only [rd, hne, ↓reduceIte]; exact hk2
  have h1 := (h rd hlow hL).2
  simp only [rd, ↓reduceIte, Option.some.injEq] at h1
  exact one_ne_zero (add_eq_left.mp h1)

/-! ## The body -/

/-! ## Exact -/

/-! ## Inlined, evaluated: exact -/

end
end LeanVM.Guest.B1
