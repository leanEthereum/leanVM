/-
  LeanVM.Guest.B1.Digest.ClaimSpecs

  The interface of the claim lists' digests: what `claim_list_digest` and
  `child_claim_list_digest` compute, and the statements that their core IR computes it.
-/

module

public import LeanVM.Guest.B1.Digest.Interface
public import LeanVM.Guest.B1.Digest.ListFns
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.GuestConst
-- Private: `guest_const%` inserts literals, so importers need not see the guest's source.
import LeanVM.Guest.Data.Consts
public import LeanVM.Guest.Data.NameStrings

/-!
# The claim lists' digests: meanings

The list functions are compiled at two entry sizes (`ListFns.lean`). A meaning takes the cells of an entry, `nc`,
and the statements that the core IR computes it are stated at each compiled size.

| function | meaning |
| --- | --- |
| `claim_list_digest` | Keccak-256 of the cells of the list, `nc` an entry |
| `child_claim_list_digest` | the same over cells read at hinted slots of this node's table, each slot marked in the coverage table (by hinted indices, `child_claim_list_any`, or by hinted gaps, `child_claim_list_mono`), each claim canonical |
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

/-- `KECCAK_STATE`: a chain record's cells, a sponge state's thirteen. -/
abbrev keccakState : ℕ := guest_const% KECCAK_STATE

/-- `MONO_REC`: a gap walk's record, the state's cells then the coverage slot and the table entry. -/
abbrev monoRec : ℕ := guest_const% MONO_REC

/-- The whole Keccak blocks a big frame's `nc · CLAIM_BIG` cells fill. -/
abbrev bigBlocks (nc : ℕ) : ℕ := 16 * (nc * claimBig) / rate

/-- The whole Keccak blocks a group frame's `nc · CLAIM_GROUP` cells fill. -/
abbrev groupBlocks (nc : ℕ) : ℕ := 16 * (nc * claimGroup) / rate

/-- A big frame's blocks: sixteen for a cell of an entry. -/
theorem bigBlocks_eq (nc : ℕ) : bigBlocks nc = 16 * nc := by
  simp only [bigBlocks, claimBig, rate]; omega

/-- A group frame's blocks: two for a cell of an entry. -/
theorem groupBlocks_eq (nc : ℕ) : groupBlocks nc = 2 * nc := by
  simp only [groupBlocks, claimGroup, rate]; omega

/-- A big frame's cells fill its blocks. -/
theorem rate_bigBlocks (nc : ℕ) : 16 * (nc * claimBig) = rate * bigBlocks nc := by
  rw [bigBlocks_eq]; simp only [claimBig, rate]; omega

/-- A group frame's cells fill its blocks. -/
theorem rate_groupBlocks (nc : ℕ) : 16 * (nc * claimGroup) = rate * groupBlocks nc := by
  rw [groupBlocks_eq]; simp only [claimGroup, rate]; omega

/-- A big frame has a block. -/
theorem bigBlocks_pos {nc : ℕ} (hnc : 1 ≤ nc) : 0 < bigBlocks nc := by rw [bigBlocks_eq]; omega

/-- A group frame has a block. -/
theorem groupBlocks_pos {nc : ℕ} (hnc : 1 ≤ nc) : 0 < groupBlocks nc := by rw [groupBlocks_eq]; omega

/-- The frames' cells fill their blocks. -/
theorem rate_frames (nc a b : ℕ) :
    16 * (nc * (claimBig * a + claimGroup * b)) = rate * (bigBlocks nc * a + groupBlocks nc * b) := by
  rw [bigBlocks_eq, groupBlocks_eq]; simp only [claimBig, claimGroup, rate]
  rw [Nat.mul_add, Nat.mul_left_comm nc 136 a, Nat.mul_left_comm nc 17 b, Nat.mul_assoc 16 nc a,
    Nat.mul_assoc 2 nc b]
  omega

/-- Cell `c` of entry `j` among `n` entries of `nc` cells is one of their `nc · n` cells. -/
theorem cell_lt {nc j n c : ℕ} (hj : j < n) (hc : c < nc) : nc * j + c < nc * n :=
  calc nc * j + c < nc * j + nc := Nat.add_lt_add_left hc _
    _ = nc * (j + 1) := (Nat.mul_succ nc j).symm
    _ ≤ nc * n := Nat.mul_le_mul_left _ hj

/-- Entry `i < N` of `N` named words. -/
theorem getD_map_range (f : ℕ → E) {N i : ℕ} (hi : i < N) : ((List.range N).map f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- An entry's last cell is one of the entries' cells. -/
theorem last_cell_lt {nc j n : ℕ} (hnc : 1 ≤ nc) (hj : j < n) : nc * j + (nc - 1) < nc * n :=
  cell_lt hj (by omega)

/-! ## `claim_list_digest` -/

/-- `rets` is the two cells of the Keccak-256 digest of the `nc · n` cells of `n` entries at
`entries` (an empty list: the empty string's), each cell's top limb zero (a `KECCAK` reads it). -/
def ClaimListOut (nc : ℕ) (rd : Reader) (entries : E) (n : ℕ) (rets : List E) : Prop :=
  ∃ cells : List E, cells.length = nc * n ∧ ReadsAt rd entries cells ∧
    rets = digestCells (keccak256 (cellsBytes cells)) ∧ ∀ x ∈ cells, x.limb 2 = 0

/-- **`claim_list_digest(entries, n_g)`**: `n_g = g^n` for a count `n < 136 · 2^32`, and the
function returns the digest of the `n` claims at `entries` (`ClaimListOut`). -/
def MeaningClaimListDigest (nc : ℕ) (rd : Reader) : List E → List E → Prop
  | [entries, ng], rets => ∃ n < claimBig * 2 ^ 32, ng = gen ^ n ∧ ClaimListOut nc rd entries n rets
  | _, _ => False

/-- `claim_list_digest`'s core IR gives its meaning, on a memory image, at each compiled entry size. -/
def claim_list_digest_sound_Spec : Prop :=
  ∀ W ∈ listFnsAll, ∀ (rd : Reader), MemOk rd → ∀ (args rets : List E),
    coreProgram.Rel rd W.digest args rets → MeaningClaimListDigest W.cells rd args rets

/-! ## `child_claim_list_digest` -/

/-- The slot `e` lies below the log of the region's size `b`: `b = g^L`, `e < L < 2^33`. -/
def SlotBelow (b : E) (e : ℕ) : Prop := ∃ L < 2 ^ 33, b = gen ^ L ∧ e < L

/-- **A leanPCS statement's padding**: at a leanPCS statement's cells, the last cell of each of the `n` entries holds
one lane, the statement's fifth, so the bytes past the fortieth are zero. No condition at another entry size. -/
def EntryPadZero (nc n : ℕ) (cells : List E) : Prop :=
  nc = pcsCells → ∀ j < n, IsInK (cells.getD (pcsCells * j + 2) 0)

/-- A padded entry's last cell has no second lane. -/
theorem EntryPadZero.limb1 {n : ℕ} {cells : List E} (h : EntryPadZero pcsCells n cells) :
    ∀ j < n, (cells.getD (pcsCells * j + 2) 0).limb 1 = 0 := fun j hj => (h rfl j hj).1

/-- A signature claim has no padding. -/
theorem entryPadZero_claims (n : ℕ) (cells : List E) : EntryPadZero claimCells n cells :=
  fun h => absurd h (by decide)

/-- Entry `j`'s padding, as the guest asserts it on the entry's last cell (`child_claims`, `child_claims_mono`). -/
def PadAt (nc j : ℕ) (cells : List E) : Prop := nc = pcsCells → IsInK (cells.getD (nc * j + (nc - 1)) 0)

/-- The entries' padding, entry by entry. -/
theorem entryPadZero_iff {nc n : ℕ} {cells : List E} :
    EntryPadZero nc n cells ↔ ∀ j < n, PadAt nc j cells :=
  ⟨fun h j hj e => by subst e; exact h rfl j hj, fun h e j hj => by subst e; exact h j hj rfl⟩

/-- **A child's claim list rebuilt from this node's table**: claim `j < n` sits at slot `o j` of
the table at `entries` (its `nc` cells at `entries · g^(nc · o j)`), the slot below the log of
`limit` and marked in the region's coverage slot `region · g^(o j)`. The walk by hinted indices
(`child_claim_list_any`) marks claim `j` with `base · g^j`; the walk by hinted gaps
(`child_claim_list_mono`, `mono`) marks every claim with `base`, its slots strictly increasing.
`rets` is the two cells of the Keccak-256 digest of the `nc · n` cells, every cell's top limb is zero (a `KECCAK`
reads it), and a leanPCS statement's last cell holds one lane (`EntryPadZero`). -/
def ChildListOut (nc : ℕ) (rd : Reader) (entries region base limit : E) (n : ℕ) (rets : List E) : Prop :=
  ∃ (mono : Bool) (o : ℕ → ℕ) (cells : List E), cells.length = nc * n ∧
    (mono = true → ∀ i j, i < j → j < n → o i < o j) ∧
    (∀ j < n, SlotBelow limit (o j) ∧
      LoadHolds rd region (o j) (base * gen ^ (if mono then 0 else j)) ∧
      ∀ c < nc, LoadHolds rd entries (nc * o j + c) (cells.getD (nc * j + c) 0)) ∧
    rets = digestCells (keccak256 (cellsBytes cells)) ∧
    (∀ x ∈ cells, x.limb 2 = 0) ∧ EntryPadZero nc n cells

/-- **`child_claim_list_digest(entries, region, base, limit_g, n_g)`**: at `n_g = g^n`,
`n < 2^32` (the caller's `assert_gpow`), the function returns the digest of the claims rebuilt at
hinted slots (`ChildListOut`), by either walk (the prover's hint `child_mono`). -/
def MeaningChildClaimListDigest (nc : ℕ) (rd : Reader) : List E → List E → Prop
  | [entries, region, base, limit, ng], rets => ∀ n < 2 ^ 32,
      ng = gen ^ n → ChildListOut nc rd entries region base limit n rets
  | _, _ => False

/-- `child_claim_list_digest`'s core IR gives its meaning, on a memory image, at each compiled entry size. -/
def child_claim_list_digest_sound_Spec : Prop :=
  ∀ W ∈ listFnsAll, ∀ (rd : Reader), MemOk rd → ∀ (args rets : List E),
    coreProgram.Rel rd W.childDigest args rets →
      MeaningChildClaimListDigest W.cells rd args rets



end
end LeanVM.Guest.B1.Digest
