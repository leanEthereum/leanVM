module

public import LeanVM.FvEntry.Node

/-!
# `da_pick`: the binary's choice is `formal/`'s `daPick`

The binary pushes the index of the first child with a DA root (`da_pick`, the children's count if none has one).
`formal/`'s `daPick` (no DA matrix) is the children's count if the statement's DA digest is zeros, else the first
child whose DA digest is the statement's. They agree (`daPick_of`) where the published root is the first child's and
no root's DA digest is zeros (`hnz`: a Keccak-256 output of zeros; `formal/` and the binary differ there).

**`hnz` is an open assumption.** It is a Keccak-256 non-preimage fact (no decodable child root's digest is the zero
digest) that no theorem proves, and neither `NodeRel` nor `fvEndStatementG` states it. A model of the node faithful to
the binary (`X86Open`) satisfies `NodeRel` only where it holds, so `X86Open` and `NodeRel` are jointly dischargeable
only under it, or once `formal/`'s `daPick` follows the binary (the first child with a root).
-/

@[expose] public section

namespace X86Bridge.Wit

open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Node LeanVM.Guest.Prover LeanVM.FvEntry

theorem findIdx_digest (r : Digest) (hz : daDigest (some r) ≠ zeroDigest) :
    ∀ roots : List (Option Digest), roots.find? Option.isSome = some (some r) →
      (roots.map daDigest).findIdx? (· == daDigest (some r)) = roots.findIdx? Option.isSome
  | [], h => by simp at h
  | none :: roots, h => by
    have hne : (daDigest none == daDigest (some r)) = false := by
      rw [beq_eq_false_iff_ne]
      exact fun e => hz (e.symm.trans rfl)
    simp only [List.find?_cons, Option.isSome_none] at h
    simp only [List.map_cons, List.findIdx?_cons, hne, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
      findIdx_digest r hz roots h]
  | some r' :: roots, h => by
    simp only [List.find?_cons, Option.isSome_some, Option.some.injEq] at h
    subst h
    simp [List.findIdx?_cons]

/-- **`daPick` is the first child with a root**, where the statement's DA digest is that root's and no root's digest
is zeros. -/
theorem daPick_of {s : NodeStatement} {w : NodeWitness} (roots : List (Option Digest)) (hm : w.daMatrix = none)
    (hch : w.children.map (·.statement.claims.daDigest) = roots.map daDigest)
    (hs : s.claims.daDigest = daDigest ((roots.find? Option.isSome).bind id))
    (hnz : ∀ r, some r ∈ roots → daDigest (some r) ≠ zeroDigest) :
    daPick s w = (roots.findIdx? Option.isSome).getD roots.length := by
  have hn : w.children.length = roots.length := by simpa using congrArg List.length hch
  unfold daPick
  rw [hm, Option.isSome_none, Bool.false_or, hn]
  cases hf : roots.find? Option.isSome with
  | none =>
    have hall : ∀ x ∈ roots, x.isSome = false := by simpa using List.find?_eq_none.mp hf
    have hi : roots.findIdx? Option.isSome = none := List.findIdx?_eq_none_iff.mpr fun x hx => hall x hx
    rw [hf, Option.bind_none] at hs
    rw [hs, hi]
    simp [daDigest]
  | some o =>
    obtain ⟨r, rfl⟩ : ∃ r, o = some r := by
      have := List.find?_some hf
      cases o with
      | none => simp at this
      | some r => exact ⟨r, rfl⟩
    have hz := hnz r (List.mem_of_find?_eq_some hf)
    rw [hf] at hs
    simp only [Option.bind_some, id] at hs
    have hb : (s.claims.daDigest == zeroDigest) = false := by rw [hs, beq_eq_false_iff_ne]; exact hz
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    rw [← findIdx_digest r hz roots hf, ← hch, List.findIdx?_map, hs]
    rfl

end X86Bridge.Wit

end
