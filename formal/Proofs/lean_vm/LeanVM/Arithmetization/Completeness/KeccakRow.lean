/-
  LeanVM.Arithmetization.Completeness.KeccakRow

  The `KECCAK` row of a step: its columns from the image and the instruction, and its bindings
  when the step executes.
-/

module

public import LeanVM.Arithmetization.Tables.Keccak
public import LeanVM.Semantics.Lemmas
import LeanVM.Core.KeccakStep
import LeanVM.Core.Value.KeccakWords

@[expose] public section

/-!
# The `KECCAK` row of a step

`keccakRowOf` builds the honest prover's row (`LeanVM.Prover.rowIn`) of a `KECCAK` at `(pc, fp)`
over the image: the input state of the thirteen words read (`readCells`, `keccakInput`), the output
words of its permutation and its run words. Its words are its lanes' (`keccakRowOf_valid`), and when
the step executes (`executeWith`) the row is bound to the image (`keccakRowOf_bound`, then
`keccak_holds_of` gives every read the circuit makes). -/

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

/-- The input state of a `KECCAK` with these operands at `fp` over the image (`readCells`,
`keccakInput`), the zero state where it has none. -/
noncomputable def keccakInputAt {κ : ℕ} (mem : MemoryImage κ) (fp : K) (om : Vector K 9) (o9 : K)
    (layout : KeccakInputLayout) : KeccakState :=
  ((readCells mem.read fp (keccakInputCellOffset om o9)).bind (keccakInput layout)).getD (Vector.replicate 25 0)

/-- **The `KECCAK` row** of the step at `(pc, fp)` over the image with these operands and flags,
the read counts `cnt 0, …, cnt 25` and the bytecode count `rbc`. -/
noncomputable def keccakRowOf {κ : ℕ} (mem : MemoryImage κ) (pc fp : K) (om : Vector K 9)
    (o9 oout : K) (f : KeccakFlags) (cnt : ℕ → K) (rbc : K) : KeccakRow K :=
  let input := keccakInputAt mem fp om o9 f.input
  ⟨Vector.ofFn fun w : Fin (lit% keccakOutputWords) ↦ outputWordK (keccakF1600 input) w,
    Vector.ofFn fun v : Fin (lit% keccakRunWords) ↦ runWordK input (keccakFlagWord f) v,
    Vector.ofFn fun l : Fin 25 ↦ laneK input l,
    pc, fp, keccakFlagWord f, om, o9, oout, Vector.ofFn fun j ↦ cnt j, rbc⟩

section Row

variable {κ : ℕ} (mem : MemoryImage κ) (pc fp : K) (om : Vector K 9) (o9 oout : K)
  (f : KeccakFlags) (cnt : ℕ → K) (rbc : K)

/-- The row's input lanes are its input state. -/
theorem keccakRowOf_lanes :
    (keccakRowOf mem pc fp om o9 oout f cnt rbc).lanes = keccakInputAt mem fp om o9 f.input := by
  refine state_ext fun l hl ↦ ?_
  rw [KeccakRow.lanes, lane_ofFn _ hl]
  simp [keccakRowOf, laneK]

/-- **The row's words are its lanes'**. -/
theorem keccakRowOf_valid : KeccakRowValid (keccakRowOf mem pc fp om o9 oout f cnt rbc) := by
  rw [KeccakRowValid, keccakRowOf_lanes]
  exact ⟨fun w ↦ by simp [keccakRowOf], fun i ↦ by simp [keccakRowOf]⟩

end Row

/-- **The row of a step that executes is bound to the image**: if the `KECCAK` at `(pc, fp)`
executes, its row's flag word is its flags' and every read and write the row names holds of the
image. -/
theorem keccakRowOf_bound {κ : ℕ} {mem : MemoryImage κ} {pc fp : K} {om : Vector K 9} {o9 oout : K}
    {f : KeccakFlags} {r' : Registers K}
    (h : executeWith mem.read ⟨pc, fp⟩ (.keccak om o9 oout f) = some r')
    (cnt : ℕ → K) (rbc : K) :
    KeccakBound mem (keccakRowOf mem pc fp om o9 oout f cnt rbc) := by
  obtain ⟨cells, input, hc, hi, hw, -⟩ := executeWith_keccak_iff.mp h
  have hin : keccakInputAt mem fp om o9 f.input = input := by
    simp [keccakInputAt, (readCells_eq_some_iff _ _ _ _).mpr hc, hi]
  refine ⟨f, rfl, fun c ↦ ?_, fun k hk ↦ ?_⟩
  · rw [keccakRowOf_lanes, hin]
    show mem.read (fp * keccakInputCellOffset om o9 c) = _
    rw [← Core.Value.Keccak.keccakInput_eq_some_iff_stateWord.mp hi c]
    exact hc c
  · rw [keccakRowOf_lanes, hin]
    exact hw k hk

end LeanVM.Arithmetization

end
