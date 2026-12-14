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

/-- A row's cells depend on the input words below `21` only. -/
private theorem rowCells_congr (f : KeccakFlagBits) (L : KeccakState) {W W' : ℕ → K}
    (fill : K) (hW : ∀ v < 21, W v = W' v) (c : Fin 17) :
    rowCells f L W fill c = rowCells f L W' fill c := by
  unfold rowCells
  fin_cases c <;> simp [cellExtra, slotValue, hW 13 (by decide), hW 14 (by decide),
    hW 15 (by decide), hW 16 (by decide), hW 17 (by decide), hW 18 (by decide),
    hW 19 (by decide), hW 20 (by decide)]

/-- The written cells depend on the output words below `36` and the input words below `27`
only, for a cell of the state. -/
private theorem writeCell_congr (f : KeccakFlagBits) {O O' W W' : ℕ → K} (fb fa pa : K)
    (hO : ∀ w < 36, O w = O' w) (hW : ∀ v < 27, W v = W' v) {c : ℕ} (hc : c < 13) :
    writeCell f O W fb fa pa c = writeCell f O' W' fb fa pa c := by
  have hl : ∀ l : Option ℕ, (∀ x, l = some x → x < 25) → outLimb O l = outLimb O' l := by
    rintro (_ | x) hx
    · rfl
    · simp [outLimb, hO x (by have := hx x rfl; omega)]
  have h1 : ∀ x, (cellLanes f.outOdd c).1 = some x → x < 25 := by
    intro x hx
    unfold cellLanes at hx
    split_ifs at hx <;> simp at hx <;> omega
  have h2 : ∀ x, (cellLanes f.outOdd c).2 = some x → x < 25 := by
    intro x hx
    unfold cellLanes at hx
    split_ifs at hx <;> simp at hx <;> omega
  have hs : ∀ (pc : Fin 8) (k : ℕ), k < 6 →
      placeLimb O W fb fa pa (2 * pc) k = placeLimb O' W' fb fa pa (2 * pc) k := by
    intro pc k hk
    fin_cases pc <;> interval_cases k <;>
      simp (disch := decide) [placeLimb, iwPartLo, keccakFlagCount, keccakValueBytes, windowWord,
        windowOffsets, hO, hW]
  unfold writeCell
  rcases hp : f.place with _ | pc
  · simp only [hl _ h1, hl _ h2]
  · simp only [hl _ h1, hl _ h2]
    split_ifs with hc
    · have : placedCells pc ≤ 3 := by
        have := pc.isLt
        simp only [placedCells, keccakValueBytes]
        omega
      rw [hs pc _ (by omega), hs pc _ (by omega)]
    · rfl

/-- **A bound `KECCAK` row is a step**: the `KECCAK` its columns name executes from its registers to
the fall-through. -/
theorem executeWith_keccak_of_row {κ : ℕ} {mem : MemoryImage κ} {r : KeccakRow K}
    {f : KeccakFlags} (hb : KeccakBindings mem r f) (hF : r.fword = keccakFlagWord f)
    (hv : KeccakRowValid r) :
    executeWith mem.read ⟨r.pc, r.fp⟩ (.keccak r.om.get r.otail r.ob8 r.ocap r.oout r.ox.get f) =
      some (Registers.next ⟨r.pc, r.fp⟩) := by
  have hWc : ∀ v < 27, r.inwCol v = inputWordK r.lanes (keccakFlagWord f) r.partB r.partA v :=
    fun v hv' ↦ by
      simp only [KeccakRow.inwCol, hv', ↓reduceDIte]
      rw [← hF]
      exact hv.2 ⟨v, hv'⟩
  have hOc : ∀ w < 36, r.outCol w = outputWordK (keccakF1600 r.lanes) w := fun w hw ↦ by
    simp only [KeccakRow.outCol, hw, ↓reduceDIte]
    exact hv.1 ⟨w, hw⟩
  have hcells : readCells mem.read r.fp (keccakInputCellOffset r.om.get r.otail r.ob8 r.ocap r.ox.get) =
      some (rowCells f.toKeccakFlagBits r.lanes
        (inputWordK r.lanes (keccakFlagWord f) r.partB r.partA) r.fill) := by
    rw [readCells_eq_some_iff]
    intro c
    rw [hb.cells c, rowCells_congr _ _ _ (fun v hv ↦ hWc v (by omega))]
  have hin := keccakInput_rowCells f r.lanes r.fill r.partB r.partA
  have hw : ∀ c, f.writes c = true → mem.read (r.fp * (g ^ c.val * r.oout)) =
      some (writeCell f.toKeccakFlagBits (outputWordK (keccakF1600 r.lanes))
        (inputWordK r.lanes (keccakFlagWord f) r.partB r.partA) r.fillB r.fillA r.partA c) :=
    fun c hc ↦ by
    rw [hb.writes c hc, writeCell_congr _ _ _ _ hOc hWc c.isLt]
  simp only [executeWith, hcells, hin, Option.bind_eq_bind, Option.bind_some]
  rcases hp : f.place with _ | pc
  · have hall : ∀ c : Fin 13, c.val < f.written → mem.read (r.fp * (g ^ c.val * r.oout)) =
        some (cellsOfState (keccakF1600 r.lanes) f.outOdd c) := fun c hc ↦ by
      rw [hw c ((KeccakFlagBits.writes_iff f.valid c).mpr hc), writeCell_state _ _ _ _ _ _ hp]
    simp only [guard, ite_eq_left hall]
    rfl
  · have hpc : placedCells pc ≤ 3 := by
      have := pc.isLt
      simp only [placedCells, keccakValueBytes]
      omega
    have hmap : ∀ k ∈ List.range (placedCells pc), mem.read (r.fp * (g ^ k * r.oout)) =
        some (writeCell f.toKeccakFlagBits (outputWordK (keccakF1600 r.lanes))
          (inputWordK r.lanes (keccakFlagWord f) r.partB r.partA) r.fillB r.fillA r.partA k) :=
      fun k hk ↦ by
      rw [List.mem_range] at hk
      exact hw ⟨k, by omega⟩ ((KeccakFlagBits.writes_iff f.valid ⟨k, by omega⟩).mpr
        (by simpa [KeccakFlagBits.written, hp] using hk))
    have hmapM : ∀ (l : List ℕ) (g' : ℕ → Option E) (h : ℕ → E), (∀ k ∈ l, g' k = some (h k)) →
        l.mapM g' = some (l.map h) := by
      intro l g' h hl
      induction l with
      | nil => rfl
      | cons x t ih =>
        simp only [List.mapM_cons, hl x (by simp), ih (fun k hk ↦ hl k (by simp [hk])),
          List.map_cons]
        rfl
    have hwin := placedBytes_writeCell f.toKeccakFlagBits (keccakF1600 r.lanes) r.lanes
      (keccakFlagWord f) r.partB r.partA r.fillB r.fillA hp
    dsimp only
    rw [hmapM _ _ _ hmap]
    simp [hwin]

end LeanVM.Arithmetization

end
