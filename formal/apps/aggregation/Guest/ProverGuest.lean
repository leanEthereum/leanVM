/-
  Guest.ProverGuest

  `Guest/Statement/LeanVmGuestAdvice.lean`'s witness generation is the honest hint generator the proofs use
  (`Guest.Hints`).
-/

module

public import Guest.Statement.LeanVmGuestAdvice
public import Guest.Hints
public import Guest.AcceptableChild
import Zkvm.Verifier.Load
import Snark.Sponge.Lanes

/-!
# The statement's witness generation is the proofs' hint generator

`Guest.Hints` re-exports most of `Guest/Statement/LeanVmGuestAdvice.lean`'s definitions. What it
writes again agrees function by function (`honestPushes_eq`); `EndExecFinal.lean` takes the
statement's advice to `honestAdvice` (`EndExec.prover_guestAdvice_eq`). The differences are of form:
the deferring verifier's run as `Coverage.childRead` states it (`childRead_eq`), a level's Merkle
hints split into their parts, and the coverage plan's own structure (`coveragePlan_eq`).
`cellOfBytes_eq` reads a cell of 16 bytes or more by `kOfBytes`.
-/

namespace LeanVM.Guest.ProverGuest

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash Common
  Common.KeccakHash Common.Parameters
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Node
open Common.Transcript

public section

/-! ## Cells -/

theorem lane_eq {b : List UInt8} (h : 8 ≤ b.length) : littleEndianLane b 0 = laneOfBytes b := by
  have hb : b = wordBytes (laneOfBytes b) ++ b.drop 8 := by
    rw [wordBytes_laneOfBytes h, List.take_append_drop]
  conv_lhs => rw [hb]
  exact littleEndianLane_wordBytes_append _ _

/-- A cell of 16 bytes or more, its limbs read by `kOfBytes`. -/
theorem cellOfBytes_eq {b : List UInt8} (h : 16 ≤ b.length) :
    Prover.cellOfBytes b = E.ofLimbs (kOfBytes b) (kOfBytes (b.drop 8)) := by
  rw [Prover.cellOfBytes, kOfBytes, kOfBytes, lane_eq (by omega),
    littleEndianLane_eq_drop b 1, Nat.mul_one, lane_eq (by simp; omega)]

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

/-- A program followed by a result: its run is the program's, the result mapped. -/
private theorem run_bind_ret {m : Type → Type} [Monad m] [LawfulMonad m]
    (π : KeccakState → m KeccakState) {α β : Type} (P : Iop.VerifierProgram α) (f : α → β) :
    ∀ s, Iop.run π (P.bind fun a ↦ .ret (f a)) s =
      Option.map (fun r ↦ (f r.1, r.2)) <$> Iop.run π P s := by
  induction P with
  | ret a => intro s; simp [Iop.VerifierProgram.bind, Iop.run]
  | fail => intro s; simp [Iop.VerifierProgram.bind, Iop.run]
  | read k ih => intro s; simp only [Iop.VerifierProgram.bind, Iop.run]; split <;> simp [ih]
  | sample k ih => intro s; simp [Iop.VerifierProgram.bind, Iop.run, ih]
  | grind bits k ih =>
    intro s; simp only [Iop.VerifierProgram.bind, Iop.run]; split
    · simp only [map_bind]; congr 1; funext r; split <;> simp [ih]
    · simp
  | commit height width row k ih =>
    intro s; simp only [Iop.VerifierProgram.bind, Iop.run]; split
    · split <;> simp [ih]
    · simp
  | query i ps k ih =>
    intro s; simp only [Iop.VerifierProgram.bind, Iop.run]; split
    · simp only [map_bind]; congr 1; funext r; split <;> simp [ih]
    · simp

theorem childRead_eq : Prover.childRead = Coverage.childRead := by
  funext b iv c
  have hP : deferringVerifierProgram c.freshClaim b (statementDigest iv c.statement) =
      (verifyExecution (claimedBytecodeValue c.freshClaim) b
        (statementDigest iv c.statement)).bind fun _ ↦ .ret true := rfl
  simp only [Prover.childRead, Coverage.childRead, Coverage.childBytesStart, hP,
    run_bind_ret (m := Id), Id.run_map]
  cases Id.run (Iop.run (m := Id) keccakF1600
    (verifyExecution (claimedBytecodeValue c.freshClaim) b (statementDigest iv c.statement))
    ⟨⟨keccakF1600 (seedInput iv (statementDigest iv c.statement)), [], none⟩, c.proof, [], {}⟩) <;>
    rfl

theorem levelHints_eq : Prover.levelHints = Hints.levelHints := by
  funext f z os
  simp only [Prover.levelHints, Hints.levelHints, Hints.levelHintsAt, Hints.capPushes,
    Hints.positionPushes, List.map_map]
  rfl

theorem merkleHints_eq : Prover.merkleHints = Hints.merkleHints := by
  funext f z phs
  induction phs generalizing f z with
  | nil => rfl
  | cons ph phs ih => simp only [Prover.merkleHints, Hints.merkleHints, levelHints_eq, ih]

theorem childHints_eq : Prover.childHints = Hints.childHints := by
  funext b iv c
  simp only [Prover.childHints, Hints.childHints, merkleHints_eq, childRead_eq]
  rfl

/-! ## The node -/

/-- **The statement's honest pushes are the proofs'.** -/
theorem honestPushes_eq (bytecode : List K) (iv : Digest256) (s : NodeStatement) (w : NodeWitness) :
    Prover.honestPushes bytecode iv s w = Hints.honestPushes bytecode iv s w := by
  simp only [Prover.honestPushes, Hints.honestPushes, coveragePlan_eq, childHints_eq]

end

end LeanVM.Guest.ProverGuest
