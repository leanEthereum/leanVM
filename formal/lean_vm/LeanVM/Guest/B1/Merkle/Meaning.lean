/-
  LeanVM.Guest.B1.Merkle.Meaning

  The interface of B1's Merkle functions: what `verify_merkle_cap` checks of the hinted cap, and
  the statement that its core IR checks it.
-/

module

public import LeanVM.Guest.B1.Common.HashPair
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Core
public import LeanVM.Guest.Ref.Lang

/-!
# Merkle caps: meanings

The guest (`lean_ethereum.py`) opens a WHIR commitment in two parts: each opened position climbs
its leaf's hash up `depth - cap_depth` levels (`walk_path`) to a leaf of the cap, a hinted top of
the tree whose node `k` (`1 ≤ k < 2^(cap_depth+1)`, node `1` the root, `2k`, `2k + 1` its
children) sits at the cap's cells `2k`, `2k + 1`; the first path reaching a cap leaf flags it and
pins its digest to the leaf's cells (`walk_link`). `verify_merkle_cap(cap, flags, depth)` then
hashes every flagged internal node of the cap, and the root always; an unflagged internal node
pins its children's flags to zero, so every ancestor of a flagged leaf is hashed. Together they
are `climb` to the root, the root being what `openOneWithHash` compares (`B1/Merkle/Climb.lean`).

* `HashesPair l0 l1 r0 r1 p0 p1` (`B1/Common/HashPair.lean`): the parent's cells are the digest of
  the four child cells' 64 bytes (`keccak(…)` of two two-cell digests, `keccak_one`), which for
  digests' cells is `hashPair` (`LeanVM/Protocol/KeccakHash.lean`).
* `MeaningVerifyMerkleCapR D`: what `verify_merkle_cap__L{D}` checks, `2 ≤ D ≤ 8`, each hash one
  `KECCAK` of the reader (`HashesPairR`); `MeaningVerifyMerkleCap D` the same with each hash
  `HashesPair`, which a table reader's `KECCAK` gives (`Ref.hash2_pair`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

/-- `keccak(l, r, out)` on the reader: one `KECCAK` of the children's four cells, writing the
parent's two. -/
def HashesPairR (rd : Reader) (l0 l1 r0 r1 p0 p1 : E) : Prop :=
  ∃ tok, Ref.KeccakWords rd (Ref.hash2Msgs l0 l1 r0 r1) tok [p0, p1] 0 Ref.hash2Flags

/-- **`verify_merkle_cap(cap, flags, D)`**, each hash by `H`: the cap's cells `cell k`,
`2 ≤ k < 2^(D+2)` (node `k / 2`'s cell `k % 2`), are in memory; the flags `fl k` of the internal
nodes `2 ≤ k < 2^D` are in memory and in `K`; the root and every flagged internal node hash their
children; an unflagged internal node has its children's flags zero, the cap's leaves' among them;
the function returns the root's cells. -/
def MeaningCapWith (H : E → E → E → E → E → E → Prop) (D : ℕ) (rd : Reader) :
    List E → List E → Prop
  | [cap, flags], rets =>
      ∃ cell fl : ℕ → E, (∀ k, 2 ≤ k → k < 2 ^ (D + 2) → LoadHolds rd cap k (cell k)) ∧
        (∀ k, 2 ≤ k → k < 2 ^ D → LoadHolds rd flags k (fl k) ∧ IsInK (fl k)) ∧
        (∀ k, 1 ≤ k → k < 2 ^ D → (k = 1 ∨ fl k ≠ 0) →
          H (cell (4 * k)) (cell (4 * k + 1)) (cell (4 * k + 2)) (cell (4 * k + 3))
            (cell (2 * k)) (cell (2 * k + 1))) ∧
        (∀ k, 2 ≤ k → k < 2 ^ D → fl k = 0 →
          LoadHolds rd flags (2 * k) 0 ∧ LoadHolds rd flags (2 * k + 1) 0) ∧
        rets = [cell 2, cell 3]
  | _, _ => False

/-- `verify_merkle_cap`'s relation: each hash a `KECCAK` of the reader. -/
def MeaningVerifyMerkleCapR (D : ℕ) (rd : Reader) : List E → List E → Prop :=
  MeaningCapWith (HashesPairR rd) D rd

/-- `verify_merkle_cap`'s meaning: each hash the digest of the children's bytes. -/
def MeaningVerifyMerkleCap (D : ℕ) (rd : Reader) : List E → List E → Prop :=
  MeaningCapWith HashesPair D rd

/-- A meaning by one hash relation is one by any weaker. -/
theorem MeaningCapWith.mono {H H' : E → E → E → E → E → E → Prop}
    (hH : ∀ l0 l1 r0 r1 p0 p1, H l0 l1 r0 r1 p0 p1 → H' l0 l1 r0 r1 p0 p1) {D : ℕ} {rd : Reader}
    {args rets : List E} (h : MeaningCapWith H D rd args rets) : MeaningCapWith H' D rd args rets := by
  match args, h with
  | [_, _], ⟨cell, fl, h1, h2, h3, h4, h5⟩ =>
    exact ⟨cell, fl, h1, h2, fun k a b c ↦ hH _ _ _ _ _ _ (h3 k a b c), h4, h5⟩

/-- The deployed specializations, cap depths `2 .. 8`, by index. -/
def merkleCapNames : List (FnId × ℕ) :=
  [(fn_idx% «verify_merkle_cap__L2», 2),
    (fn_idx% «verify_merkle_cap__L3», 3),
    (fn_idx% «verify_merkle_cap__L4», 4),
    (fn_idx% «verify_merkle_cap__L5», 5),
    (fn_idx% «verify_merkle_cap__L6», 6),
    (fn_idx% «verify_merkle_cap__L7», 7),
    (fn_idx% «verify_merkle_cap__L8», 8)]

/-- `verify_merkle_cap__L{D}`'s function in the program `P` is its relation, `2 ≤ D ≤ 8`. -/
def verify_merkle_cap_SpecP (P : Program) : Prop :=
  ∀ p ∈ merkleCapNames, ∀ (rd : Reader) (args rets : List E),
    P.Rel rd p.1 args rets ↔ MeaningVerifyMerkleCapR p.2 rd args rets

end
end LeanVM.Guest.B1
