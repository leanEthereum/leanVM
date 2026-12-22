/-
  LeanVM.Guest.B1.Place.OsKids

  The callees of a straight-line body placed in sequence: blocks reading fixed words, and per
  level a loop whose layout depends on where it is placed, then callees reading it. Ported from
  mumbai's `B1/Whir/OsKids.lean`.
-/

module

public import LeanVM.Guest.Memory.Uniform
/-!
# Callees in sequence

-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

theorem regionL_append {L L' : Layout} {i : ℕ} (h : RegionL (L ++ L') i) : RegionL L i ∨ RegionL L' i := by
  obtain ⟨q, hq, h1, h2⟩ := h
  rcases List.mem_append.mp hq with hq | hq
  · exact Or.inl ⟨q, hq, h1, h2⟩
  · exact Or.inr ⟨q, hq, h1, h2⟩

/-- A level's frames: the calls before the loop, the loop, the calls after it. -/
structure OsLvK where
  A : List Call
  sq : Call
  B : List Call

/-- A level's frames in order. -/
def OsLvK.calls (k : OsLvK) : List Call := k.A ++ k.sq :: k.B

end
end LeanVM.Guest.B1
