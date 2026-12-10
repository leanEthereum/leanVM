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
registers to the fall-through, with the hinted value its lanes carry (`keccakHint`). Its cells form
its lanes (`keccakInput_rowCells`); its written cells are the output's (`writeCell_st`,
`writeCell_first`, `streamWindow_writeCell`). Nothing depends on another row.
-/

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

/-- A row's cells depend on the input words below `41` only. -/
private theorem rowCells_congr (f : KeccakFlagBits) (L : KeccakState) {W W' : ℕ → K}
    (fill0 imm : K) (hW : ∀ v < 41, W v = W' v) (c : Fin 13) :
    rowCells f L W fill0 imm c = rowCells f L W' fill0 imm c := by
  unfold rowCells
  fin_cases c <;> simp [cellExtra, hW _ (by decide : iwLo16In2 < 41),
    hW _ (by decide : iwUswIn3 < 41), hW _ (by decide : iwVswIn4 < 41),
    hW _ (by decide : iwLo16In7 < 41), hW _ (by decide : iwLo32In9 < 41),
    hW _ (by decide : iwMidIn7 < 41), hW _ (by decide : iwR58 < 41),
    hW _ (by decide : iwR58 + 1 < 41), hW _ (by decide : iwR58 + 2 < 41)]

/-- The written cells depend on the output words below `35` and the input words below `41`
only. -/
private theorem writeCell_congr (f : KeccakFlagBits) {O O' W W' : ℕ → K} (fill0 fill1 : K)
    (hO : ∀ w < 35, O w = O' w) (hW : ∀ v < 41, W v = W' v) (c : Fin 13) :
    writeCell f O W fill0 fill1 c = writeCell f O' W' fill0 fill1 c := by
  have hl : ∀ l : Option ℕ, (∀ x, l = some x → x < 25) → outLimb O l = outLimb O' l := by
    rintro (_ | x) hx
    · rfl
    · simp [outLimb, hO x (by have := hx x rfl; omega)]
  have h1 : ∀ x, (cellLanes f.outOdd c).1 = some x → x < 25 := by
    fin_cases c <;> cases f.outOdd <;> simp [cellLanes]
  have h2 : ∀ x, (cellLanes f.outOdd c).2 = some x → x < 25 := by
    fin_cases c <;> cases f.outOdd <;> simp [cellLanes]
  have hs : ∀ sc, streamLimbs O W fill0 fill1 sc = streamLimbs O' W' fill0 fill1 sc := by
    intro sc
    rcases sc with _ | _ | _ | _ | _ | _ | _ | _ | sc <;>
      simp [streamLimbs, iwFillLo, keccakFlagCount, hO 0 (by decide), hO 1 (by decide),
        hO 25 (by decide), hO 26 (by decide), hO 27 (by decide), hO 28 (by decide),
        hO 29 (by decide), hO 30 (by decide), hO 31 (by decide), hO 32 (by decide),
        hO 33 (by decide), hO 34 (by decide), hW 34 (by decide), hW 35 (by decide),
        hW 36 (by decide)]
  unfold writeCell
  rw [hl _ h1, hl _ h2, hO 25 (by decide)]
  simp only [hs]

/-- **A bound `KECCAK` row is a step**: the `KECCAK` its columns name executes from its registers to
the fall-through, with the hinted value its lanes carry. -/
theorem executeWith_keccak_of_row {κ : ℕ} {mem : MemoryImage κ} {r : KeccakRow K}
    {f : KeccakFlags} (hb : KeccakBindings mem r f) (hF : r.fword = keccakFlagWord f)
    (hv : KeccakRowValid r) (free : Registers K → Vector UInt8 18)
    (hfree : free ⟨r.pc, r.fp⟩ = keccakHint f.toKeccakFlagBits r.lanes) :
    executeWith mem.read free ⟨r.pc, r.fp⟩ (.keccak r.om r.orun r.ob8 r.ocap r.oout r.imm f) =
      some (Registers.next ⟨r.pc, r.fp⟩) := by
  have hWc : ∀ v < 41, r.inwCol v = inputWordK r.lanes (keccakFlagWord f) r.fill1 v :=
    fun v hv' ↦ by
      simp only [KeccakRow.inwCol, hv', ↓reduceDIte]
      rw [← hF]
      exact hv.2 ⟨v, hv'⟩
  have hOc : ∀ w < 35, r.outCol w = outputWordK (keccakF1600 r.lanes) w := fun w hw ↦ by
    simp only [KeccakRow.outCol, hw, ↓reduceDIte]
    exact hv.1 ⟨w, hw⟩
  have hcells : readCells mem.read r.fp (keccakCellOffset r.om r.orun r.ob8 r.ocap) f.unread =
      some (rowCellsU f.toKeccakFlagBits r.lanes
        (inputWordK r.lanes (keccakFlagWord f) r.fill1) r.fill0 r.imm) := by
    rw [readCells_eq_some_iff]
    intro c
    by_cases hc : f.unread c = true
    · simp [hc, rowCellsU]
    · simp only [hc, Bool.false_eq_true, ↓reduceIte]
      rw [hb.cells c (by simpa using hc), rowCellsU_apply, rowCells_congr _ _ _ _ hWc]
      simp [hc]
  have hin := keccakInput_rowCells f r.lanes r.fill0 r.fill1 r.imm
  have hw : ∀ c, f.writes c = true → mem.read (r.fp * (g ^ c.val * r.oout)) =
      some (writeCell f.toKeccakFlagBits (outputWordK (keccakF1600 r.lanes))
        (inputWordK r.lanes (keccakFlagWord f) r.fill1) r.fill0 r.fill1 c) := fun c hc ↦ by
    rw [hb.writes c hc, writeCell_congr _ _ _ hOc hWc]
  have hfacts := KeccakFlagBits.write_facts f.valid
  simp only [executeWith, hcells, hfree, hin, Option.bind_eq_bind, Option.bind_some]
  by_cases hst : f.st = true
  · have hall : ∀ c : Fin 13, mem.read (r.fp * (g ^ c.val * r.oout)) =
        some (cellsOfState (keccakF1600 r.lanes) f.outOdd c) := fun c ↦ by
      rw [hw c (by simp [KeccakFlagBits.writes, hst]), writeCell_st f _ _ _ _ hst]
    simp [hst, hall]
  · simp only [Bool.not_eq_true] at hst
    rcases hsw : f.sw with _ | sc
    · have h0 : f.w0 = true → mem.read (r.fp * r.oout) =
          some (firstOutputCell (keccakF1600 r.lanes)) := fun h ↦ by
        have := hw 0 (by simp [KeccakFlagBits.writes, h])
        rw [show g ^ (0 : Fin 13).val * r.oout = r.oout by simp] at this
        rw [this, (writeCell_first f _ _ _ _ hst hsw).1]
      have h1 : f.w1 = true → mem.read (r.fp * (g * r.oout)) =
          some (secondOutputCell f.trunc (keccakF1600 r.lanes)) := fun h ↦ by
        have := hw 1 (by simp [KeccakFlagBits.writes, h])
        rw [show g ^ (1 : Fin 13).val * r.oout = g * r.oout by simp] at this
        rw [this, (writeCell_first f _ _ _ _ hst hsw).2]
      cases h0' : f.w0 <;> cases h1' : f.w1 <;> simp_all
    · have hsome : f.sw.isSome = true := by simp [hsw]
      have hsw0 : f.w0 = true ∧ f.w1 = true := by
        obtain ⟨⟨odd, w0, w1, trunc, st, outOdd, kp, start, chain, nodeL, nodeR, shift, dig, sw,
          enc⟩, hv'⟩ := f
        simp only at hsw
        subst hsw
        revert hv'
        cases w0 <;> cases w1 <;> simp [KeccakFlagBits.valid]
      have ha := hw 0 (by simp [KeccakFlagBits.writes, hsw0.1])
      have hb' := hw 1 (by simp [KeccakFlagBits.writes, hsw0.2])
      rw [show g ^ (0 : Fin 13).val * r.oout = r.oout by simp] at ha
      rw [show g ^ (1 : Fin 13).val * r.oout = g * r.oout by simp] at hb'
      have hwin := streamWindow_writeCell f (keccakF1600 r.lanes) r.lanes (keccakFlagWord f)
        r.fill0 r.fill1 hsw
      simp [ha, hb', hwin, hst]

end LeanVM.Arithmetization

end
