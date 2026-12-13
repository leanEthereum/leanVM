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

* `OsCompleteAtP`: `CompleteAtD` with the words read and the buffers returned depending on the
  frame pointer (`open_stacked`'s query-position loops, whose decoders' pointers the caller's
  buffer holds).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- The callees of the frames `cs`, each reading `Lk` and returning its frame's words. -/
noncomputable def osKidsOf (σ : Val) (Lk : Layout) (cs : List Call) : List Kid :=
  cs.map fun c => ⟨c.f, c.taken, c.args.map σ, Lk, Returns (c.rets.map σ)⟩

theorem os_callsMatch_map (σ : Val) (Lk : Layout) : ∀ (cs : List Call) (outs : List (List E × Layout)),
    OutsOk (osKidsOf σ Lk cs) outs → CallsMatch σ cs (osKidsOf σ Lk cs) outs
  | [], [], _ => trivial
  | _ :: cs, _ :: os, ⟨ho, hos⟩ => ⟨rfl, rfl, fun ht => ⟨rfl, (ho ht).1.symm⟩, os_callsMatch_map σ Lk cs os hos⟩
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem os_regionL_append {L L' : Layout} {i : ℕ} (h : RegionL (L ++ L') i) : RegionL L i ∨ RegionL L' i := by
  obtain ⟨q, hq, h1, h2⟩ := h
  rcases List.mem_append.mp hq with hq | hq
  · exact Or.inl ⟨q, hq, h1, h2⟩
  · exact Or.inr ⟨q, hq, h1, h2⟩

/-- **`f` is complete at every frame pointer, on disjoint layouts**, reading `Lin fp` and returning
the buffers `Lout fp`. -/
def OsCompleteAtP (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (f : FnId) (Lin : ℕ → Layout)
    (args rets : List E) (Lout : ℕ → Layout) : Prop :=
  ∀ fp, ∃ (n : ℕ) (Lown : Layout), Within (Lout fp ++ Lown) fp n ∧ DisjL (Lout fp ++ Lown) ∧
    ∀ rd, LowDef κ rd → MemL rd (Lout fp ++ Lown ++ Lin fp) →
      RelAtIn coreProgram fs cert rd (RegionL (Lin fp)) (RegionL (Lout fp)) fp n f args rets

/-- A level's frames: the calls before the loop, the loop, the calls after it. -/
structure OsLvK where
  A : List Call
  sq : Call
  B : List Call

/-- A level's frames in order. -/
def OsLvK.calls (k : OsLvK) : List Call := k.A ++ k.sq :: k.B

/-- A level's callees: those before the loop on `Lk`, the loop at `p` on `Lk ++ W p` returning
`S p`, those after it on `Lk ++ W p ++ S p` for every `p`. -/
structure OsLvKOk (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (σ : Val) (Lk : Layout)
    (W S : ℕ → Layout) (k : OsLvK) : Prop where
  A : ∀ c ∈ k.A, c.taken = true → CompleteAtD fs cert κ c.f Lk (c.args.map σ) (Returns (c.rets.map σ))
  taken : k.sq.taken = true
  sq : OsCompleteAtP fs cert κ k.sq.f (fun p => Lk ++ W p) (k.sq.args.map σ) (k.sq.rets.map σ) S
  B : ∀ p, ∀ c ∈ k.B, c.taken = true →
    CompleteAtD fs cert κ c.f (Lk ++ W p ++ S p) (c.args.map σ) (Returns (c.rets.map σ))

end
end LeanVM.Guest.B1
