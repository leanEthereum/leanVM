module

public import LeanVM.FvEntry.Node

/-!
# `da_pick`: the binary's choice is `formal/`'s `daPick`

The binary pushes the index of the first child with a DA root (`da_pick`, the children's count if none has one).
`formal/`'s `daPick` (no DA matrix) picks the first child with a DA root (`daRooted`) when its DA digest is the
statement's, which `aggregate` makes it: they agree on every input (`daPick_of`).
-/

@[expose] public section

namespace X86Bridge.Wit

open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Guest.Prover LeanVM.FvEntry

/-- The first root found: at the first index with a root. -/
theorem findIdx_find : ∀ (roots : List (Option Digest)) (i : ℕ), roots.findIdx? Option.isSome = some i →
    ∃ r, roots[i]? = some (some r) ∧ (roots.find? Option.isSome).bind id = some r
  | [], i, h => by simp at h
  | none :: rs, i, h => by
    simp only [List.findIdx?_cons, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨r, h1, h2⟩ := findIdx_find rs j hj
    exact ⟨r, by simpa using h1, by simpa using h2⟩
  | some r :: rs, i, h => by
    simp only [List.findIdx?_cons, Option.isSome_some, ↓reduceIte, Option.some.injEq] at h
    subst h
    exact ⟨r, rfl, by simp⟩

/-- **`daPick` is the first child with a root**, where the statement's DA digest is that root's. -/
theorem daPick_of {s : NodeStatement} {w : NodeWitness} (roots : List (Option Digest)) (hm : w.daMatrix = none)
    (hch : w.children.map (·.statement.claims.daDigest) = roots.map daDigest)
    (hrt : w.children.map (·.daRooted) = roots.map Option.isSome)
    (hs : s.claims.daDigest = daDigest ((roots.find? Option.isSome).bind id)) :
    daPick s w = (roots.findIdx? Option.isSome).getD roots.length := by
  have hn : w.children.length = roots.length := by simpa using congrArg List.length hch
  have hidx : w.children.findIdx? (·.daRooted) = roots.findIdx? Option.isSome := by
    simpa [List.findIdx?_map] using congrArg (List.findIdx? id) hrt
  unfold daPick
  simp only [hm, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hidx]
  cases hf : roots.findIdx? Option.isSome with
  | none =>
    have hall : roots.find? Option.isSome = none :=
      List.find?_eq_none.mpr fun x hx => by simpa using List.findIdx?_eq_none_iff.mp hf x hx
    rw [hall, Option.bind_none] at hs
    simp [hs, daDigest, hn]
  | some i =>
    obtain ⟨r, hri, hfr⟩ := findIdx_find roots i hf
    rw [hfr] at hs
    have h1 : (w.children[i]?).map (·.statement.claims.daDigest) = some (daDigest (some r)) := by
      rw [← List.getElem?_map, hch, List.getElem?_map, hri]
      rfl
    obtain ⟨c, hc, hcd⟩ := Option.map_eq_some_iff.mp h1
    have hp : (w.children[i]?.any fun c => c.statement.claims.daDigest == s.claims.daDigest) = true := by
      rw [hc]
      simp [hcd, hs]
    simp only [Option.filter_some, hp, ↓reduceIte, Option.getD_some]

end X86Bridge.Wit

end
