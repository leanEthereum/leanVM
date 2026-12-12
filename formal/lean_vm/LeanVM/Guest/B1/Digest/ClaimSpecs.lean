/-
  LeanVM.Guest.B1.Digest.ClaimSpecs

  The interface of the claim lists' digests: what `claim_list_digest` and
  `child_claim_list_digest` compute, and the statements that their core IR computes it.
-/

module

public import LeanVM.Guest.B1.Digest.Interface
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
public import LeanVM.Guest.Data.NameStrings

/-!
# The claim lists' digests: meanings

| function | meaning |
| --- | --- |
| `claim_list_digest` | Keccak-256 of the cells of the list, `CLAIM_CELLS` a claim (`claimListDigest`) |
| `child_claim_list_digest` | the same over cells read at hinted slots of this node's table, each slot marked in the coverage table (by hinted indices, `child_claim_list_any`, or by hinted gaps, `child_claim_list_mono`), each claim canonical |
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

/-- `CLAIM_CELLS`: a claim's cells in a list, its raw key and message bytes (`Claim`). -/
abbrev claimCells : ℕ := guest_const% CLAIM_CELLS

/-- `KECCAK_STATE`: a chain record's cells, a sponge state's thirteen. -/
abbrev keccakState : ℕ := guest_const% KECCAK_STATE

/-- `MONO_REC`: a gap walk's record, the state's cells then the coverage slot and the table entry. -/
abbrev monoRec : ℕ := guest_const% MONO_REC

/-- The whole Keccak blocks a big frame's `CLAIM_CELLS · CLAIM_BIG` cells fill. -/
abbrev bigBlocks : ℕ := 16 * (claimCells * claimBig) / rate

/-- The whole Keccak blocks a group frame's `CLAIM_CELLS · CLAIM_GROUP` cells fill. -/
abbrev groupBlocks : ℕ := 16 * (claimCells * claimGroup) / rate

/-! ## `claim_list_digest` -/

/-- `rets` is the two cells of the Keccak-256 digest of the `claimCells · n` cells of `n` claims at
`entries` (an empty list: the empty string's), each cell's top limb zero (a `KECCAK` reads it). -/
def ClaimListOut (rd : Reader) (entries : E) (n : ℕ) (rets : List E) : Prop :=
  ∃ cells : List E, cells.length = claimCells * n ∧ ReadsAt rd entries cells ∧
    rets = digestCells (keccak256 (cellsBytes cells)) ∧ ∀ x ∈ cells, x.limb 2 = 0

/-- **`claim_list_digest(entries, n_g)`**: `n_g = g^n` for a count `n < 136 · 2^32`, and the
function returns the digest of the `n` claims at `entries` (`ClaimListOut`). -/
def MeaningClaimListDigest (rd : Reader) : List E → List E → Prop
  | [entries, ng], rets => ∃ n < claimBig * 2 ^ 32, ng = gen ^ n ∧ ClaimListOut rd entries n rets
  | _, _ => False

/-- `claim_list_digest`'s core IR gives its meaning, on a memory image. -/
def claim_list_digest_sound_Spec : Prop :=
  ∀ (rd : Reader), MemOk rd → ∀ (args rets : List E),
    coreProgram.Rel rd fn_idx% «claim_list_digest» args rets → MeaningClaimListDigest rd args rets

/-! ## `child_claim_list_digest` -/

/-- The slot `e` lies below the log of the region's size `b`: `b = g^L`, `e < L < 2^33`. -/
def SlotBelow (b : E) (e : ℕ) : Prop := ∃ L < 2 ^ 33, b = gen ^ L ∧ e < L

/-- **The `n` claims of `cells` are canonical**, `claimCells` cells a claim: each claim's last cell
is in `K` (`claims_canonical`). -/
def CellsCanonical (cells : List E) (n : ℕ) : Prop :=
  ∀ j < n, IsInK (cells.getD (claimCells * j + (claimCells - 1)) 0)

/-- **A child's claim list rebuilt from this node's table**: claim `j < n` sits at slot `o j` of
the table at `entries` (its `claimCells` cells at `entries · g^(claimCells · o j)`), the slot below the log of
`limit` and marked in the region's coverage slot `region · g^(o j)`. The walk by hinted indices
(`child_claim_list_any`) marks claim `j` with `base · g^j`; the walk by hinted gaps
(`child_claim_list_mono`, `mono`) marks every claim with `base`, its slots strictly increasing.
`rets` is the two cells of the Keccak-256 digest of the `claimCells · n` cells, every claim is
canonical (`claims_canonical`), and every cell's top limb is zero (a `KECCAK` reads it). -/
def ChildListOut (rd : Reader) (entries region base limit : E) (n : ℕ) (rets : List E) : Prop :=
  ∃ (mono : Bool) (o : ℕ → ℕ) (cells : List E), cells.length = claimCells * n ∧
    (mono = true → ∀ i j, i < j → j < n → o i < o j) ∧
    (∀ j < n, SlotBelow limit (o j) ∧
      LoadHolds rd region (o j) (base * gen ^ (if mono then 0 else j)) ∧
      ∀ c < claimCells, LoadHolds rd entries (claimCells * o j + c) (cells.getD (claimCells * j + c) 0)) ∧
    rets = digestCells (keccak256 (cellsBytes cells)) ∧ CellsCanonical cells n ∧
    ∀ x ∈ cells, x.limb 2 = 0

/-- **`child_claim_list_digest(entries, region, base, limit_g, n_g)`**: at `n_g = g^n`,
`n < 2^32` (the caller's `assert_gpow`), the function returns the digest of the claims rebuilt at
hinted slots (`ChildListOut`), by either walk (the prover's hint `child_mono`). -/
def MeaningChildClaimListDigest (rd : Reader) : List E → List E → Prop
  | [entries, region, base, limit, ng], rets => ∀ n < 2 ^ 32,
      ng = gen ^ n → ChildListOut rd entries region base limit n rets
  | _, _ => False

/-- `child_claim_list_digest`'s core IR gives its meaning, on a memory image. -/
def child_claim_list_digest_sound_Spec : Prop :=
  ∀ (rd : Reader), MemOk rd → ∀ (args rets : List E),
    coreProgram.Rel rd fn_idx% «child_claim_list_digest» args rets →
      MeaningChildClaimListDigest rd args rets

/-! ## The functions, found -/

theorem find_claim_list_digest : coreProgram.find? fn_idx% «claim_list_digest» = some
    fn% «claim_list_digest» :=
  coreProgram_find?_at (j := idx% «claim_list_digest») rfl

theorem find_child_claim_list_digest :
    coreProgram.find? fn_idx% «child_claim_list_digest» = some fn% «child_claim_list_digest» :=
  coreProgram_find?_at (j := idx% «child_claim_list_digest») rfl

end
end LeanVM.Guest.B1.Digest
