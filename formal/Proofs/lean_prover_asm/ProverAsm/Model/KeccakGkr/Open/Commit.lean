module

public import ProverAsm.Model.KeccakGkr.Open.Masks

/-!
# The column the Keccak GKR stage opens is the column the witness committed

The stage reads the committed column as an `Array K` (`committed: &[F64]`), the witness build
wrote it as words (`Buf`). `colBuf` reads the one as the other, and `WrittenBy` is the identity the
composition provides: on the states' `50 · 2^(P + 4)` words, the stage's column is what
`Witness::write_committed` wrote for the inputs (`WrittenByGenerate` for `Witness::generate`).
From it the column has the protocol's layout (`colOf_of_writtenBy`, `colOf_of_writtenByGenerate`),
which `masks_fromCommitted` and `blocksHold_fromCommitted` take; the statement's view of the column
(`K.ofLane` of its words) is the column itself (`ofLane_colBuf`).
-/

namespace ProverAsm.Model.KeccakGkr.Witness

open LeanVM.Parameters LeanVM.Semantics LeanVM.Prover LeanVM.Prover.KeccakGkr

@[expose] public section

/-- The stage's column as words. -/
def colBuf (col : Array K) : Buf := fun i ↦ (col.getD i 0).lane

/-- The statement's view of `colBuf col` is `col`. -/
theorem ofLane_colBuf (col : Array K) : (fun i ↦ K.ofLane (colBuf col i)) = fun i ↦ col.getD i 0 :=
  funext fun _ ↦ rfl

/-- **The column the stage opens is the one `Witness::write_committed` wrote** for `inputs` at
`2^(P + 4)` instances and depth `12`, on its states' words. -/
def WrittenBy (P : Nat) (inputs : Array KeccakState) (col : Array K) : Prop :=
  ∃ (committed : Buf) (len : Nat) (fresh : Buf), ∀ i < 50 * 2 ^ (P + 4),
    (col.getD i 0).lane = writeCommitted ⟨P + 4, 12⟩ inputs committed len fresh i

/-- **The column the stage opens is the one `Witness::generate` wrote.** -/
def WrittenByGenerate (P : Nat) (inputs : Array KeccakState) (col : Array K) : Prop :=
  ∃ (committed : Buf) (len : Nat) (fresh : Buf), ∀ i < 50 * 2 ^ (P + 4),
    (col.getD i 0).lane = (generate ⟨P + 4, 12⟩ inputs committed len fresh).2 i

private theorem colOf_congr {P : Nat} {inputs : Array KeccakState} {c c' : Buf}
    (h : ∀ i < 50 * 2 ^ (P + 4), c' i = c i) (hc : ColOf P inputs c) : ColOf P inputs c' := by
  intro s hs x hx
  have hlt : s * 2 ^ (P + 4) + x < 50 * 2 ^ (P + 4) := by
    have := Nat.mul_le_mul_right (2 ^ (P + 4)) (show s + 1 ≤ 50 by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  rw [h _ hlt]
  exact hc s hs x hx

/-- The column `write_committed` wrote has the protocol's layout. -/
theorem colOf_of_writtenBy {P : Nat} (hP : 5 ≤ P) {inputs : Array KeccakState} {col : Array K}
    (h : WrittenBy P inputs col) : ColOf P inputs (colBuf col) := by
  obtain ⟨committed, len, fresh, h⟩ := h
  exact colOf_congr h (colOf_writeCommitted P hP inputs committed len fresh)

/-- The column `generate` wrote has the protocol's layout. -/
theorem colOf_of_writtenByGenerate {P : Nat} (hP : 5 ≤ P) {inputs : Array KeccakState}
    {col : Array K} (h : WrittenByGenerate P inputs col) : ColOf P inputs (colBuf col) := by
  obtain ⟨committed, len, fresh, h⟩ := h
  exact colOf_congr h (colOf_generate P hP inputs committed len fresh)

end

end ProverAsm.Model.KeccakGkr.Witness
