/-
  LeanVM.Arithmetization.Soundness.KeccakRow

  A bound `KECCAK` row is a step: with the hinted value its lanes carry, the `KECCAK` it names
  executes from its registers.
-/

module

public import LeanVM.Arithmetization.Tables.Keccak
import LeanVM.Semantics.Lemmas
import LeanVM.Parameters.Field
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.GetD

@[expose] public section

/-!
# A bound `KECCAK` row is a step

`executeWith_keccak_of_row`: a row bound to the image under the flags `f` (`KeccakBindings`),
whose words are its lanes' (`KeccakRowValid`), executes the `KECCAK` its columns name from its
registers to the fall-through. Its cells form its lanes (`keccakInput_rowCells`); its written cells
are the output's (`writeCell_state`), or hold its value at the placed write's byte
(`placedBytes_writeCell`). Nothing depends on another row.
-/

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

/-- A `mapM` of a function that succeeds on each element succeeds, with the results in order. -/
private theorem mapM_eq_some_map {α β : Type} (f : α → Option β) (h : α → β) :
    ∀ xs : List α, (∀ x ∈ xs, f x = some (h x)) → xs.mapM f = some (xs.map h)
  | [], _ => rfl
  | x :: xs, hx => by
    rw [List.mapM_cons, hx x (List.mem_cons_self ..), mapM_eq_some_map f h xs
      fun y hy ↦ hx y (List.mem_cons_of_mem _ hy)]
    rfl

/-- **A bound `KECCAK` row is a step**: the `KECCAK` its columns name executes from its registers to
the fall-through. -/
theorem executeWith_keccak_of_row {κ : ℕ} {mem : MemoryImage κ} {r : KeccakRow K}
    {f : KeccakFlags} (hb : KeccakBindings mem r f) (hF : r.fword = keccakFlagWord f)
    (hv : KeccakRowValid r) :
    executeWith mem.read ⟨r.pc, r.fp⟩ (.keccak r.om.get r.otail r.ob8 r.ocap r.oout r.ox.get f) =
      some (Registers.next ⟨r.pc, r.fp⟩) := by
  have hWc : r.inwCol = inputWordK r.lanes (keccakFlagWord f) r.partB r.partA := by
    rw [hv.inwCol_eq, hF]
  have hOc := hv.outCol_eq
  have hcells : readCells mem.read r.fp (keccakInputCellOffset r.om.get r.otail r.ob8 r.ocap r.ox.get) =
      some (rowCells f.toKeccakFlagBits r.lanes
        (inputWordK r.lanes (keccakFlagWord f) r.partB r.partA) r.fill) := by
    rw [readCells_eq_some_iff]
    intro c
    rw [hb.cells c, hWc]
  have hin := keccakInput_rowCells f r.lanes r.fill r.partB r.partA
  have hw : ∀ c, f.writes c = true → mem.read (r.fp * (g ^ c.val * r.oout)) =
      some (writeCell f.toKeccakFlagBits (outputWordK (keccakF1600 r.lanes))
        (inputWordK r.lanes (keccakFlagWord f) r.partB r.partA) r.fillB r.fillA r.partA c) :=
    fun c hc ↦ by rw [hb.writes c hc, hOc, hWc]
  simp only [executeWith, hcells, hin, Option.bind_eq_bind, Option.bind_some]
  rcases hp : f.place with _ | pc
  · have hall : ∀ c : Fin 13, c.val < f.written → mem.read (r.fp * (g ^ c.val * r.oout)) =
        some (cellsOfState (keccakF1600 r.lanes) f.outOdd c) := fun c hc ↦ by
      rw [hw c ((KeccakFlagBits.writes_iff f.valid c).mpr hc), writeCell_state _ _ _ _ _ _ hp]
    simp only [guard, ite_eq_left hall]
    rfl
  · have hwr : f.written = placedCells pc := by simp [KeccakFlagBits.written, hp]
    have hlt : placedCells pc ≤ 3 := by
      have := pc.isLt
      simp only [placedCells, placedCellsAt, keccakValueBytes]
      omega
    have hread := mapM_eq_some_map (fun k ↦ mem.read (r.fp * (g ^ k * r.oout)))
      (writeCell f.toKeccakFlagBits (outputWordK (keccakF1600 r.lanes))
        (inputWordK r.lanes (keccakFlagWord f) r.partB r.partA) r.fillB r.fillA r.partA)
      (List.range (placedCells pc)) fun k hk ↦ by
        rw [List.mem_range] at hk
        exact hw ⟨k, by omega⟩ ((KeccakFlagBits.writes_iff f.valid ⟨k, by omega⟩).mpr (by
          simp only [hwr]; exact hk))
    have hwin := placedBytes_writeCell f.toKeccakFlagBits (keccakF1600 r.lanes) r.lanes
      (keccakFlagWord f) r.partB r.partA r.fillB r.fillA hp
    simp [hread, hwin]

end LeanVM.Arithmetization

end
