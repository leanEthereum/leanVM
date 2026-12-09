/-
  LeanVM.Guest.Coverage

  The coverage table as an honest run lays it out (`coveragePlan`, its slots `planSlots`), and
  the claims' multiplicities `SignatureClaimsHeld` gives.
-/

module

public import Statement.LeanVmGuest
import Mathlib.Data.Nat.Notation
import Batteries.Data.List.Perm

/-!
# The coverage plan

The guest program (`guests/lean_ethereum.py`) writes every claim a node makes, its raw signatures'
then its children's, into a slot of its scheme's region of the coverage table: the declared
claims' slots, then duplicate slots. An honest run takes, for each claim in order, its declared
slot if free, else the next duplicate slot (`takeSlot`, `coveragePlan`); the table's slots are
`planSlots`, under `SignatureClaimsHeld` the number of claims made (`coverageSlots`,
`B1/Main/Plan.lean`'s `planSlots_eq`), as each declared claim's count is at most its count among
the claims made (`SignatureClaimsHeld.xmss_count_le`, `sphincs_count_le`, of the sub-multiset).
Every child's lists below `2^23` is `GuestLimits.childClaimListsBelow2Pow23` (`Limits.lean`), under
the coverage table's bound.
-/

@[expose] public section

namespace LeanVM.Guest

open LeanVM.Parameters LeanVM.Protocol LeanVM.Node

/-- **The coverage table's slots** (`n_total`): one for each raw signature and each entry
of a child's signature lists, every slot written once (written by `main` and
`child_claims`, counted by `written`). -/
def coverageSlots (witness : NodeWitness) : ℕ :=
  witness.xmssSignatures.length + witness.sphincsSignatures.length +
    (witness.children.map fun child ↦
      child.statement.claims.xmss.length + child.statement.claims.sphincs.length).sum

namespace Coverage

/-- A claim takes its declared slot if it is free, else the next duplicate slot (`take_slot`).
The state is which declared slots are taken, and the duplicates so far. -/
def takeSlot {α : Type} [BEq α] (declared : List α) (slotState : List Bool × List α) (claim : α) :
    ℕ × (List Bool × List α) :=
  match (List.range declared.length).find? fun j ↦
      declared[j]? == some claim && !(slotState.1.getD j true) with
  | some j => (j, (slotState.1.set j true, slotState.2))
  | none => (declared.length + slotState.2.length, (slotState.1, slotState.2 ++ [claim]))

/-- The slots of claims taken in order. -/
def takeSlots {α : Type} [BEq α] (declared : List α) :
    List Bool × List α → List α → List ℕ × (List Bool × List α)
  | slotState, [] => ([], slotState)
  | slotState, claim :: claims =>
    let (slot, slotState) := takeSlot declared slotState claim
    let (slots, slotState) := takeSlots declared slotState claims
    (slot :: slots, slotState)

/-- The slots of lists of claims taken in order. -/
def takeSlotsAll {α : Type} [BEq α] (declared : List α) :
    List Bool × List α → List (List α) → List (List ℕ) × (List Bool × List α)
  | slotState, [] => ([], slotState)
  | slotState, claims :: claimLists =>
    let (slots, slotState) := takeSlots declared slotState claims
    let (slotLists, slotState) := takeSlotsAll declared slotState claimLists
    (slots :: slotLists, slotState)

/-- One region of the coverage table: its duplicate claims, in slot order, and the slot of every
raw claim and of every child's claims. -/
structure CoverageRegion (α : Type) where
  /-- The duplicate claims, in slot order. -/
  duplicates : List α
  /-- The slot of each raw signature's claim. -/
  directSlots : List ℕ
  /-- The slots of each child's claims. -/
  childSlots : List (List ℕ)

/-- The region of the declared claims: the raw claims take their slots, then the children's. -/
def coveragePlan {α : Type} [BEq α] (declared raw : List α) (children : List (List α)) :
    CoverageRegion α :=
  let (raw, slotState) := takeSlots declared (declared.map fun _ ↦ false, []) raw
  let (children, slotState) := takeSlotsAll declared slotState children
  ⟨slotState.2, raw, children⟩

/-- **The coverage table's slots as an honest run lays them out** (`n_total`): each
region's declared claims and its duplicates, as `coveragePlan` assigns them. Under
`SignatureClaimsHeld`, `coverageSlots` (`B1/Main/Plan.lean`'s `planSlots_eq`). -/
def planSlots (statement : NodeStatement) (witness : NodeWitness) : ℕ :=
  let claims := statement.claims
  let children := witness.children
  claims.xmss.length + (coveragePlan claims.xmss (witness.xmssSignatures.map (·.1.toClaim))
      (children.map (·.statement.claims.xmss))).duplicates.length +
    claims.sphincs.length + (coveragePlan claims.sphincs (witness.sphincsSignatures.map (·.1.toClaim))
      (children.map (·.statement.claims.sphincs))).duplicates.length

end Coverage

section Held

variable {statement : NodeStatement} {witness : NodeWitness}

/-- A leanXMSS claim declared `n` times is made at least `n` times, by raw signatures, other cells
or in the children's lists. -/
theorem _root_.LeanVM.Node.SignatureClaimsHeld.xmss_count_le
    (held : SignatureClaimsHeld statement witness) :
    ∀ x, statement.claims.xmss.count x ≤ (witness.xmssSignatures.map (·.1.toClaim)).count x +
      (witness.xmssOtherCells.map cellsDigest).count x +
      (witness.children.map fun child ↦ child.statement.claims.xmss.count x).sum := by
  intro x
  have h := List.Subperm.count_le held.2.2.2.2.1 x
  simpa [List.count_append, List.count_flatten, Function.comp_def, Nat.add_assoc] using h

/-- Likewise for the leanSPHINCS claims. -/
theorem _root_.LeanVM.Node.SignatureClaimsHeld.sphincs_count_le
    (held : SignatureClaimsHeld statement witness) :
    ∀ x, statement.claims.sphincs.count x ≤
      (witness.sphincsSignatures.map (·.1.toClaim)).count x +
      (witness.sphincsOtherCells.map cellsDigest).count x +
      (witness.children.map fun child ↦ child.statement.claims.sphincs.count x).sum := by
  intro x
  have h := List.Subperm.count_le held.2.2.2.2.2 x
  simpa [List.count_append, List.count_flatten, Function.comp_def, Nat.add_assoc] using h

/-- **What a declared leanXMSS claim says of its key and message**: a declared `claim.toClaim` is
held by a raw signature on a claim with the same cells, which verifies, or by a child's entry, or
the witness names cells other than `claim.cells` with the same digest, a Keccak-256 collision. -/
theorem _root_.LeanVM.Node.SignatureClaimsHeld.xmss_claim
    (held : SignatureClaimsHeld statement witness) {claim : LeanXmssClaim}
    (hmem : claim.toClaim ∈ statement.claims.xmss) :
    (∃ raw ∈ witness.xmssSignatures, raw.1.cells = claim.cells ∧
        LeanXmss.verifyWithKeccak raw.1.1 raw.1.2 raw.2 = true) ∨
      (∃ child ∈ witness.children, claim.toClaim ∈ child.statement.claims.xmss) ∨
      ∃ cells ∈ witness.xmssSignatures.map (·.1.cells) ++ witness.xmssOtherCells,
        cells ≠ claim.cells ∧ cellsDigest cells = cellsDigest claim.cells := by
  obtain ⟨l, hperm, hsub⟩ := held.2.2.2.2.1
  have h := hsub.subset (hperm.mem_iff.mpr hmem)
  simp only [List.mem_append, List.mem_map, List.mem_flatten] at h
  rcases h with (⟨raw, hraw, heq⟩ | ⟨cells, hcells, heq⟩) | ⟨_, ⟨child, hchild, rfl⟩, hin⟩
  · by_cases hc : raw.1.cells = claim.cells
    · exact .inl ⟨raw, hraw, hc, held.1 raw hraw⟩
    · exact .inr (.inr ⟨raw.1.cells, List.mem_append_left _ (List.mem_map_of_mem hraw), hc, heq⟩)
  · exact .inr (.inr ⟨cells, List.mem_append_right _ hcells,
      fun h ↦ held.2.2.1 cells hcells claim h.symm, heq⟩)
  · exact .inr (.inl ⟨child, hchild, hin⟩)

/-- Likewise for a declared leanSPHINCS claim. -/
theorem _root_.LeanVM.Node.SignatureClaimsHeld.sphincs_claim
    (held : SignatureClaimsHeld statement witness) {claim : LeanSphincsClaim}
    (hmem : claim.toClaim ∈ statement.claims.sphincs) :
    (∃ raw ∈ witness.sphincsSignatures, raw.1.cells = claim.cells ∧
        Sphincs.verifyWithKeccak raw.1.1 raw.1.2 raw.2 = true) ∨
      (∃ child ∈ witness.children, claim.toClaim ∈ child.statement.claims.sphincs) ∨
      ∃ cells ∈ witness.sphincsSignatures.map (·.1.cells) ++ witness.sphincsOtherCells,
        cells ≠ claim.cells ∧ cellsDigest cells = cellsDigest claim.cells := by
  obtain ⟨l, hperm, hsub⟩ := held.2.2.2.2.2
  have h := hsub.subset (hperm.mem_iff.mpr hmem)
  simp only [List.mem_append, List.mem_map, List.mem_flatten] at h
  rcases h with (⟨raw, hraw, heq⟩ | ⟨cells, hcells, heq⟩) | ⟨_, ⟨child, hchild, rfl⟩, hin⟩
  · by_cases hc : raw.1.cells = claim.cells
    · exact .inl ⟨raw, hraw, hc, held.2.1 raw hraw⟩
    · exact .inr (.inr ⟨raw.1.cells, List.mem_append_left _ (List.mem_map_of_mem hraw), hc, heq⟩)
  · exact .inr (.inr ⟨cells, List.mem_append_right _ hcells,
      fun h ↦ held.2.2.2.1 cells hcells claim h.symm, heq⟩)
  · exact .inr (.inl ⟨child, hchild, hin⟩)

end Held

end LeanVM.Guest
