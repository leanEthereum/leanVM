/-
  LeanVM.Guest.ProverGuest

  `Spec/Guest/Prover.lean`'s witness generation is the honest hint generator the proofs use
  (`LeanVM.Guest.Hints`).
-/

module

public import Spec.Guest.Prover
public import LeanVM.Guest.Hints
public import LeanVM.Guest.AcceptableChild
import LeanVM.Facts.Lanes

/-!
# The statement's witness generation is the proofs' hint generator

`LeanVM.Guest.Hints` re-exports most of `Spec/Guest/Prover.lean`'s definitions. What it
writes again agrees function by function (`honestPushes_eq`). The differences are of form:
the deferring verifier's run as `Coverage.childRead` states it (`childRead_eq`), a level's Merkle
hints split into their parts, and the coverage plan's own structure (`coveragePlan_eq`).
`cellOfBytes_eq` reads a cell of 16 bytes or more by `kOfBytes`, its top limb zero.
-/

namespace LeanVM.Guest.ProverGuest

open LeanVM.Core LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node

public section

/-! ## Coverage -/

theorem takeSlot_eq : @Prover.takeSlot = @Coverage.takeSlot := rfl

theorem takeSlots_eq : @Prover.takeSlots = @Coverage.takeSlots := by
  funext α _ d st l
  induction l generalizing st with
  | nil => rfl
  | cons c l ih => simp only [Prover.takeSlots, Coverage.takeSlots, takeSlot_eq, ih]

theorem takeSlotsAll_eq : @Prover.takeSlotsAll = @Coverage.takeSlotsAll := by
  funext α _ d st l
  induction l generalizing st with
  | nil => rfl
  | cons c l ih => simp only [Prover.takeSlotsAll, Coverage.takeSlotsAll, takeSlots_eq, ih]

theorem coveragePlan_eq {α : Type} [BEq α] (d r : List α) (c : List (List α)) :
    Prover.coveragePlan d r c = ⟨(Coverage.coveragePlan d r c).duplicates,
      (Coverage.coveragePlan d r c).directSlots, (Coverage.coveragePlan d r c).childSlots⟩ := by
  simp only [Prover.coveragePlan, Coverage.coveragePlan, takeSlots_eq, takeSlotsAll_eq]

/-! ## Children -/

theorem childRead_eq : Prover.childRead = Coverage.childRead := by
  funext b iv c
  have hP : deferringVerifierProgram c.freshClaim b (statementDigest iv c.statement) =
      (verifyExecution (claimedBytecodeValue c.freshClaim) b
        (statementDigest iv c.statement)).bind fun _ ↦ .ret true := rfl
  simp only [Prover.childRead, Coverage.childRead, Coverage.childBytesStart, hP,
    Compile.run_bind_ret (m := Id), Id.run_map]
  cases Id.run (Compile.run (m := Id) keccakF1600
    (verifyExecution (claimedBytecodeValue c.freshClaim) b (statementDigest iv c.statement))
    ⟨⟨keccakF1600 (seedInput iv (statementDigest iv c.statement)), [], none⟩, c.proof, [], {}⟩) <;>
    rfl

theorem levelHints_eq : Prover.levelHints = Hints.levelHints := by
  funext z os
  simp only [Prover.levelHints, Hints.levelHints, Hints.levelHintsAt, Hints.capPushes,
    Hints.queryPushes, List.map_map]
  rfl

theorem merkleHints_eq : Prover.merkleHints = Hints.merkleHints := by
  funext z phs
  induction phs generalizing z with
  | nil => rfl
  | cons ph phs ih => simp only [Prover.merkleHints, Hints.merkleHints, levelHints_eq, ih]

theorem childHints_eq : Prover.childHints = Hints.childHints := by
  funext b iv c
  simp only [Prover.childHints, Hints.childHints, merkleHints_eq, childRead_eq]
  rfl

/-! ## The node -/

/-- The slots of claims taken in order are as many as the claims. -/
theorem length_takeSlots {α : Type} [BEq α] (declared : List α) :
    ∀ (claims : List α) (slotState : List Bool × List α),
      (Coverage.takeSlots declared slotState claims).1.length = claims.length
  | [], _ => rfl
  | _ :: claims, slotState => by
    simp only [Coverage.takeSlots, List.length_cons, length_takeSlots declared claims]

/-- **The raw leanPCS statement's pushes**, one slot for the raw statement, if any: the witness's
claims at the slot, as the proofs' generator pairs them. -/
theorem rawLeanPcs_flatMap {β : Type} (w : NodeWitness) (f : ℕ → List OpenedLeanPcsClaim → List β)
    (slots : List ℕ) (hl : slots.length = w.rawLeanPcs.length) :
    slots.flatMap (fun slot ↦ f slot w.leanPcsClaims) =
      (w.rawLeanPcs.zip slots).flatMap fun (raw, slot) ↦ f slot raw.2 := by
  unfold NodeWitness.rawLeanPcs at hl ⊢
  generalize LeanPcs.statement (w.leanPcsClaims.map (·.claim)) = st at hl ⊢
  cases st with
  | none =>
    obtain rfl := List.eq_nil_of_length_eq_zero hl
    rfl
  | some st =>
    obtain ⟨slot, rfl⟩ := List.length_eq_one_iff.mp hl
    simp

/-- **The statement's honest pushes are the proofs'.** -/
theorem honestPushes_eq (bytecode : List K) (iv : Digest256) (s : NodeStatement) (w : NodeWitness) :
    Prover.honestPushes bytecode iv s w = Hints.honestPushes bytecode iv s w := by
  have hl : (Coverage.coveragePlan s.claims.leanPcs (w.rawLeanPcs.map (·.1))
      (w.children.map (·.statement.claims.leanPcs))).directSlots.length = w.rawLeanPcs.length := by
    simp only [Coverage.coveragePlan]
    rw [length_takeSlots, List.length_map]
  simp only [Prover.honestPushes, Hints.honestPushes, coveragePlan_eq, childHints_eq,
    ← NodeWitness.rawLeanPcs_map_fst, List.length_map,
    rawLeanPcs_flatMap w (fun slot claims ↦ ("lean_pcs_raw_index", [Prover.count (Prover.slotCells * slot)]) ::
      Prover.leanPcsStatementHints claims) _ hl]

end

end LeanVM.Guest.ProverGuest
