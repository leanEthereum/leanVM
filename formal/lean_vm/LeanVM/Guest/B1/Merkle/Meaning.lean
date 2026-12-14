/-
  LeanVM.Guest.B1.Merkle.Meaning

  The interface of B1's Merkle functions: what `verify_merkle_cap` checks of the hinted cap, and
  the statement that its core IR checks it.
-/

module

public import LeanVM.Guest.B1.Common.HashPair
public import LeanVM.Guest.Data.NameStrings
public import LeanVM.Guest.Core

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
  the four child cells' 64 bytes (`keccak(…)` of two two-cell digests, `Ref.hash2_pair`), which
  for digests' cells is `hashPair` (`LeanVM/Protocol/KeccakHash.lean`).
* `MeaningVerifyMerkleCap D`: what `verify_merkle_cap__L{D}` checks, `2 ≤ D ≤ 8`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

/-- **`verify_merkle_cap(cap, flags, D)`**: the cap's cells `cell k`,
`2 ≤ k < 2^(D+2)` (node `k / 2`'s cell `k % 2`), are in memory; the flags `fl k` of the internal
nodes `2 ≤ k < 2^D` are in memory and in `K`; the root and every flagged internal node hash their
children, whose four cells have zero top limbs (`KECCAK` reads only such cells); an unflagged internal node has its children's flags zero, the cap's leaves' among them;
the function returns the root's cells. -/
def MeaningVerifyMerkleCap (D : ℕ) (rd : Reader) : List E → List E → Prop
  | [cap, flags], rets =>
      ∃ cell fl : ℕ → E, (∀ k, 2 ≤ k → k < 2 ^ (D + 2) → LoadHolds rd cap k (cell k)) ∧
        (∀ k, 2 ≤ k → k < 2 ^ D → LoadHolds rd flags k (fl k) ∧ IsInK (fl k)) ∧
        (∀ k, 1 ≤ k → k < 2 ^ D → (k = 1 ∨ fl k ≠ 0) →
          (∀ j < 4, (cell (4 * k + j)).limb 2 = 0) ∧
          HashesPair (cell (4 * k)) (cell (4 * k + 1)) (cell (4 * k + 2)) (cell (4 * k + 3))
            (cell (2 * k)) (cell (2 * k + 1))) ∧
        (∀ k, 2 ≤ k → k < 2 ^ D → fl k = 0 →
          LoadHolds rd flags (2 * k) 0 ∧ LoadHolds rd flags (2 * k + 1) 0) ∧
        rets = [cell 2, cell 3]
  | _, _ => False

/-- The deployed specializations, cap depths `2 .. 8`, by index. -/
def merkleCapNames : List (FnId × ℕ) :=
  [(fn_idx% «verify_merkle_cap__L2», 2),
    (fn_idx% «verify_merkle_cap__L3», 3),
    (fn_idx% «verify_merkle_cap__L4», 4),
    (fn_idx% «verify_merkle_cap__L5», 5),
    (fn_idx% «verify_merkle_cap__L6», 6),
    (fn_idx% «verify_merkle_cap__L7», 7),
    (fn_idx% «verify_merkle_cap__L8», 8)]

/-- `verify_merkle_cap__L{D}`'s function in the program `P` is its meaning, `2 ≤ D ≤ 8`. -/
def verify_merkle_cap_SpecP (P : Program) : Prop :=
  ∀ p ∈ merkleCapNames, ∀ (rd : Reader) (args rets : List E),
    P.Rel rd p.1 args rets ↔ MeaningVerifyMerkleCap p.2 rd args rets

end
end LeanVM.Guest.B1
