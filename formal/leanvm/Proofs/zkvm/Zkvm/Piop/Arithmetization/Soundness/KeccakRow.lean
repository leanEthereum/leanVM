/-
  Zkvm.Piop.Arithmetization.Soundness.KeccakRow

  A bound `KECCAK` row is a step: with the hinted value its lanes carry, the `KECCAK` it names
  executes from its registers.
-/

module

public import Zkvm.Piop.Arithmetization.Tables.Keccak
import Isa.Semantics.Lemmas
import Common.Field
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

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier Common Common.Parameters Common.Transcript Iop

/-- A row's cells depend on the input words below `21` only. -/
private theorem rowCells_congr (f : KeccakFlagBits) (L : KeccakState) {W W' : ℕ → K}
    (fill : K) (hW : ∀ v < 21, W v = W' v) (c : Fin 17) :
    rowCells f L W fill c = rowCells f L W' fill c := by
  unfold rowCells
  fin_cases c <;> simp [cellExtra, slotValue, hW _ (by decide : iwLo16In7 < 21),
    hW _ (by decide : iwLo32In9 < 21), hW _ (by decide : iwW58 < 21),
    hW _ (by decide : iwW66 < 21), hW _ (by decide : iwW74 < 21)]

/-- The written cells depend on the output words below `35` and the input words below `21`
only. -/
private theorem writeCell_congr (f : KeccakFlagBits) {O O' W W' : ℕ → K} (fill0 fill1 : K)
    (hO : ∀ w < 35, O w = O' w) (hW : ∀ v < 21, W v = W' v) (c : Fin 13) :
    writeCell f O W fill0 fill1 c = writeCell f O' W' fill0 fill1 c := by
  have hl : ∀ l : Option ℕ, (∀ x, l = some x → x < 25) → outLimb O l = outLimb O' l := by
    rintro (_ | x) hx
    · rfl
    · simp [outLimb, hO x (by have := hx x rfl; omega)]
  have h1 : ∀ x, (cellLanes f.outOdd c).1 = some x → x < 25 := by
    fin_cases c <;> cases f.outOdd <;> simp [cellLanes]
  have h2 : ∀ x, (cellLanes f.outOdd c).2 = some x → x < 25 := by
    fin_cases c <;> cases f.outOdd <;> simp [cellLanes]
  have hs : ∀ pc, placeLimbs O W fill0 fill1 pc = placeLimbs O' W' fill0 fill1 pc := by
    intro pc
    rcases pc with _ | _ | _ | _ | _ | _ | _ | _ | pc <;>
      simp [placeLimbs, iwFillLo, keccakFlagCount, hO 0 (by decide), hO 1 (by decide),
        hO 25 (by decide), hO 26 (by decide), hO 27 (by decide), hO 28 (by decide),
        hO 29 (by decide), hO 30 (by decide), hO 31 (by decide), hO 32 (by decide),
        hO 33 (by decide), hO 34 (by decide), hW 18 (by decide), hW 19 (by decide),
        hW 20 (by decide)]
  unfold writeCell
  rw [hl _ h1, hl _ h2]
  simp only [hs]

/-- **A bound `KECCAK` row is a step**: the `KECCAK` its columns name executes from its registers to
the fall-through. -/
theorem executeWith_keccak_of_row {κ : ℕ} {mem : MemoryImage κ} {r : KeccakRow K}
    {f : KeccakFlags} (hb : KeccakBindings mem r f) (hF : r.fword = keccakFlagWord f)
    (hv : KeccakRowValid r) :
    executeWith mem.read ⟨r.pc, r.fp⟩ (.keccak r.om.get r.otail r.ob8 r.ocap r.oout r.ox.get f) =
      some (Registers.next ⟨r.pc, r.fp⟩) := by
  have hWc : ∀ v < 21, r.inwCol v = inputWordK r.lanes (keccakFlagWord f) r.fill1 v :=
    fun v hv' ↦ by
      simp only [KeccakRow.inwCol, hv', ↓reduceDIte]
      rw [← hF]
      exact hv.2 ⟨v, hv'⟩
  have hOc : ∀ w < 35, r.outCol w = outputWordK (keccakF1600 r.lanes) w := fun w hw ↦ by
    simp only [KeccakRow.outCol, hw, ↓reduceDIte]
    exact hv.1 ⟨w, hw⟩
  have hcells : readCells mem.read r.fp (keccakInputCellOffset r.om.get r.otail r.ob8 r.ocap r.ox.get) =
      some (rowCells f.toKeccakFlagBits r.lanes
        (inputWordK r.lanes (keccakFlagWord f) r.fill1) r.fill) := by
    rw [readCells_eq_some_iff]
    intro c
    rw [hb.cells c, rowCells_congr _ _ _ hWc]
  have hin := keccakInput_rowCells f r.lanes r.fill r.fill1
  have hw : ∀ c, f.writes c = true → mem.read (r.fp * (g ^ c.val * r.oout)) =
      some (writeCell f.toKeccakFlagBits (outputWordK (keccakF1600 r.lanes))
        (inputWordK r.lanes (keccakFlagWord f) r.fill1) r.fill0 r.fill1 c) := fun c hc ↦ by
    rw [hb.writes c hc, writeCell_congr _ _ _ hOc hWc]
  simp only [executeWith, hcells, hin, Option.bind_eq_bind, Option.bind_some]
  rcases hp : f.place with _ | pc
  · have hall : ∀ c : Fin 13, c.val < f.written → mem.read (r.fp * (g ^ c.val * r.oout)) =
        some (cellsOfState (keccakF1600 r.lanes) f.outOdd c) := fun c hc ↦ by
      rw [hw c ((KeccakFlagBits.writes_iff _ c).mpr hc), writeCell_state _ _ _ _ _ hp]
    simp only [guard, ite_eq_left hall]
    rfl
  · have ht := (KeccakFlagBits.place_facts f.valid hp).1
    have ha := hw 0 (by simp [KeccakFlagBits.writes])
    have hb' := hw 1 (by simp [KeccakFlagBits.writes, ht])
    rw [show g ^ (0 : Fin 13).val * r.oout = r.oout by simp] at ha
    rw [show g ^ (1 : Fin 13).val * r.oout = g * r.oout by simp] at hb'
    have hwin := placedBytes_writeCell f.toKeccakFlagBits (keccakF1600 r.lanes) r.lanes
      (keccakFlagWord f) r.fill0 r.fill1 hp
    simp [ha, hb', hwin]

end LeanVM.Arithmetization

end
