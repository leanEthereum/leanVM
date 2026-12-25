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
| `child_claim_list_digest` | the same over cells read at hinted offsets of this node's table, each claim's mark stored after its cells (by hinted offsets, `child_claim_list_any`, or by hinted gaps, `child_claim_list_mono`), each claim canonical |

**Slots.** A claim table's slot is `SLOT_CELLS` cells: a claim's `CLAIM_CELLS`, then its coverage mark. Cell `i` of a run of claims
in consecutive slots is at `slotAt i`.
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Value LeanVM.Core.Value.Keccak
open LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier

@[expose] public section

/-- `CLAIM_CELLS`: a claim's cells in a list, its raw key and message bytes (`Claim`). -/
abbrev claimCells : ℕ := guest_const% CLAIM_CELLS

/-- `KECCAK_STATE`: a chain record's cells, a sponge state's thirteen. -/
abbrev keccakState : ℕ := guest_const% KECCAK_STATE

/-- `SLOT_CELLS`: a claim table's cells a slot, a claim's then its coverage mark. -/
abbrev slotCells : ℕ := guest_const% SLOT_CELLS

/-- `MONO_REC`: a gap walk's record, the state's cells then the walk's slot. -/
abbrev monoRec : ℕ := guest_const% MONO_REC

/-- The whole Keccak blocks a big frame's `CLAIM_CELLS · CLAIM_BIG` cells fill. -/
abbrev bigBlocks : ℕ := 16 * (claimCells * claimBig) / rate

/-- The whole Keccak blocks a group frame's `CLAIM_CELLS · CLAIM_GROUP` cells fill. -/
abbrev groupBlocks : ℕ := 16 * (claimCells * claimGroup) / rate

/-! ## Claims in slots -/

/-- Where cell `i` of claims in consecutive slots is, from the first slot. -/
def slotAt (i : ℕ) : ℕ := slotCells * (i / claimCells) + i % claimCells

theorem slotAt_claim (j : ℕ) {c : ℕ} (hc : c < claimCells) : slotAt (claimCells * j + c) = slotCells * j + c := by
  simp only [slotAt, claimCells, slotCells] at hc ⊢
  omega

theorem slotAt_add (j i : ℕ) : slotAt (claimCells * j + i) = slotCells * j + slotAt i := by
  simp only [slotAt, claimCells, slotCells]
  omega

/-- The memory holds the claims' cells `cells` in consecutive slots from `p`. -/
def SlotsAt (rd : Reader) (p : E) (cells : List E) : Prop :=
  ∀ i (h : i < cells.length), LoadHolds rd p (slotAt i) cells[i]

theorem slotsAt_nil (rd : Reader) (p : E) : SlotsAt rd p [] := fun _ h => absurd h (by simp)

theorem slotsAt_append {rd : Reader} {p : E} {l₁ l₂ : List E} {n : ℕ} (hl : l₁.length = claimCells * n) :
    SlotsAt rd p (l₁ ++ l₂) ↔ SlotsAt rd p l₁ ∧ SlotsAt rd (p * gen ^ (slotCells * n)) l₂ := by
  constructor
  · refine fun h => ⟨fun i hi => ?_, fun i hi => ?_⟩
    · have := h i (by rw [List.length_append]; omega)
      rwa [List.getElem_append_left hi] at this
    · have := h (claimCells * n + i) (by rw [List.length_append]; omega)
      rw [List.getElem_append_right (by omega), slotAt_add] at this
      rw [loadHolds_mul_gen_pow]
      simpa [hl] using this
  · rintro ⟨h1, h2⟩ i hi
    by_cases h : i < l₁.length
    · rw [List.getElem_append_left h]; exact h1 i h
    · obtain ⟨k, rfl⟩ : ∃ k, i = claimCells * n + k := ⟨i - claimCells * n, by omega⟩
      have := h2 k (by rw [List.length_append] at hi; omega)
      rw [loadHolds_mul_gen_pow, ← slotAt_add] at this
      rw [List.getElem_append_right (by omega)]
      simpa [hl] using this

/-! ## `claim_list_digest` -/

/-- `rets` is the two cells of the Keccak-256 digest of the `claimCells · n` cells of `n` claims in the slots
from `entries` (an empty list: the empty string's), each cell's top limb zero (a `KECCAK` reads it). -/
def ClaimListOut (rd : Reader) (entries : E) (n : ℕ) (rets : List E) : Prop :=
  ∃ cells : List E, cells.length = claimCells * n ∧ SlotsAt rd entries cells ∧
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

/-- `MARK = 1 + y²`: a coverage mark is a power of `g` times it, so its low limb is the power and its top limb
is not zero. -/
abbrev markE : E := word 1 0 1

/-- A slot at the offset `e` lies inside a region of `b`'s log slots: `b^SLOT_CELLS = g^L`,
`e + SLOT_CELLS ≤ L < 2^34`. -/
def SlotFits (b : E) (e : ℕ) : Prop := ∃ L < 2 ^ 34, b ^ slotCells = gen ^ L ∧ e + slotCells ≤ L

/-- **A child's claim list rebuilt from this node's table**: claim `j < n` sits at the offset `o j` of
the table at `entries` (its `claimCells` cells there), inside the region of `limit`'s log slots
(`SlotFits`), its mark after its cells. The walk by hinted offsets
(`child_claim_list_any`) marks claim `j` with `base · g^j`; the walk by hinted gaps
(`child_claim_list_mono`, `mono`) marks every claim with `base`, each offset at least a slot past the one
before. `rets` is the two cells of the Keccak-256 digest of the `claimCells · n` cells, and every cell's top
limb is zero (a `KECCAK` reads it). Nothing here says that an offset is a slot's: `main`'s count does
(`Main/Packing.lean`). -/
def ChildListOut (rd : Reader) (entries base limit : E) (n : ℕ) (rets : List E) : Prop :=
  ∃ (mono : Bool) (o : ℕ → ℕ) (cells : List E), cells.length = claimCells * n ∧
    (mono = true → ∀ i j, i < j → j < n → o i + slotCells ≤ o j) ∧
    (∀ j < n, SlotFits limit (o j) ∧
      LoadHolds rd entries (o j + claimCells) (base * gen ^ (if mono then 0 else j)) ∧
      ∀ c < claimCells, LoadHolds rd entries (o j + c) (cells.getD (claimCells * j + c) 0)) ∧
    rets = digestCells (keccak256 (cellsBytes cells)) ∧
    ∀ x ∈ cells, x.limb 2 = 0

/-- **`child_claim_list_digest(entries, base, limit_g, n_g)`**: at `n_g = g^n`,
`n < 2^32` (the caller's `assert_gpow`), the function returns the digest of the claims rebuilt at hinted offsets (`ChildListOut`), by either walk (the prover's hint `child_mono`). -/
def MeaningChildClaimListDigest (rd : Reader) : List E → List E → Prop
  | [entries, base, limit, ng], rets => ∀ n < 2 ^ 32,
      ng = gen ^ n → ChildListOut rd entries base limit n rets
  | _, _ => False

/-- `child_claim_list_digest`'s core IR gives its meaning, on a memory image. -/
def child_claim_list_digest_sound_Spec : Prop :=
  ∀ (rd : Reader), MemOk rd → ∀ (args rets : List E),
    coreProgram.Rel rd fn_idx% «child_claim_list_digest» args rets →
      MeaningChildClaimListDigest rd args rets

/-! ## The functions, found -/

end
end LeanVM.Guest.B1.Digest
