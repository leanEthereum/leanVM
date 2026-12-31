/-
  LeanVM.Arithmetization.Completeness.KeccakRow

  The `KECCAK` row of a step: its columns from the image and the instruction, and its bindings
  when the step executes.
-/

module

public import LeanVM.Arithmetization.Tables.Keccak
public import LeanVM.Semantics.Lemmas

@[expose] public section

/-!
# The `KECCAK` row of a step

`keccakRowOf` builds the honest prover's row (`LeanVM.Prover.rowIn`) of a `KECCAK` at `(pc, fp)` over
the image: the input state of the thirteen words read (`readCells`, `keccakInput`), the output words
of its permutation and its run words. Its words are its lanes' (`keccakRowOf_valid`), and when the step executes (`executeWith`) the row is bound to the
image (`keccakRowOf_bound`, then `keccak_holds_of` gives every read the circuit makes).
-/

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

/-- The thirteen words a `KECCAK` with these operands at `fp` reads over the image, all `0` where a
read fails. -/
noncomputable def keccakCellsAt {κ : ℕ} (mem : MemoryImage κ) (fp : K) (om : Vector K 9) (ocap : K) :
    Fin 13 → E :=
  (readCells mem.read fp (keccakInputCellOffset om ocap)).getD fun _ ↦ 0

/-- The input state of a `KECCAK` step (`keccakInput`), the zero state where it fails. -/
noncomputable def keccakInputAt {κ : ℕ} (mem : MemoryImage κ) (fp : K) (om : Vector K 9) (ocap : K)
    (read : KeccakLayout) : KeccakState :=
  (keccakInput read (keccakCellsAt mem fp om ocap)).getD (Vector.replicate 25 0)

/-- **The `KECCAK` row** of the step at `(pc, fp)` over the image with these operands and flags,
the read counts `cnt` and the bytecode count `rbc`. -/
noncomputable def keccakRowOf {κ : ℕ} (mem : MemoryImage κ) (pc fp : K) (om : Vector K 9)
    (ocap oout : K) (f : KeccakFlags) (cnt : Vector K 26) (rbc : K) : KeccakRow K :=
  let input := keccakInputAt mem fp om ocap f.read
  ⟨Vector.ofFn fun w : Fin 63 ↦ outputWordK (keccakF1600 input) w,
    Vector.ofFn fun v : Fin 60 ↦ runWordK input (keccakFlagWord f) v,
    Vector.ofFn fun l : Fin 25 ↦ laneK input l,
    pc, fp, keccakFlagWord f, Vector.ofFn om, ocap, oout, cnt, rbc⟩

section Row

variable {κ : ℕ} (mem : MemoryImage κ) (pc fp : K) (om : Vector K 9) (ocap oout : K)
  (f : KeccakFlags) (cnt : Vector K 26) (rbc : K)

/-- The row's input lanes are its input state. -/
theorem keccakRowOf_lanes :
    (keccakRowOf mem pc fp om ocap oout f cnt rbc).lanes = keccakInputAt mem fp om ocap f.read := by
  refine state_ext fun l hl ↦ ?_
  rw [KeccakRow.lanes, lane_ofFn _ hl]
  simp [keccakRowOf, laneK]

/-- **The row's words are its lanes'**. -/
theorem keccakRowOf_valid : KeccakRowValid (keccakRowOf mem pc fp om ocap oout f cnt rbc) := by
  rw [KeccakRowValid, keccakRowOf_lanes]
  exact ⟨fun w ↦ by simp [keccakRowOf], fun i ↦ by simp [keccakRowOf]⟩

end Row

/-- **What a `KECCAK` step that executes reads and writes**: its words, its input, and the words its
write mode writes of the output. -/
theorem keccak_exec_facts {read : K → Option E} {pc fp : K} {om : Vector K 9} {ocap oout : K}
    {f : KeccakFlags} {r' : Registers K}
    (h : executeWith read ⟨pc, fp⟩ (.keccak om ocap oout f) = some r') :
    ∃ cells input, readCells read fp (keccakInputCellOffset om ocap) = some cells ∧
      keccakInput f.read cells = some input ∧ r' = Registers.next ⟨pc, fp⟩ ∧
      ∀ k < f.write.ranges.length, read (fp * (g ^ k * oout)) =
        some ((keccakWritten f.write (keccakF1600 input)).getD k 0) := by
  simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at h
  obtain ⟨cells, hc, input, hi, u, hg, rfl⟩ := h
  refine ⟨cells, input, hc, hi, rfl, fun k hk ↦ ?_⟩
  have hle := keccakWrite_length_le f.write
  exact guard_eq_some hg ⟨k, by omega⟩ (by simpa [keccakWritten] using hk)

/-- **The row of a step that executes is bound to the image**: if the `KECCAK` at `(pc, fp)`
executes, its row's flag word is its flags' and every read and write the row names holds of the
image. -/
theorem keccakRowOf_bound {κ : ℕ} {mem : MemoryImage κ} {pc fp : K} {om : Vector K 9} {ocap oout : K}
    {f : KeccakFlags} {r' : Registers K}
    (h : executeWith mem.read ⟨pc, fp⟩ (.keccak om ocap oout f) = some r')
    (cnt : Vector K 26) (rbc : K) :
    KeccakBound mem (keccakRowOf mem pc fp om ocap oout f cnt rbc) := by
  obtain ⟨cells, input, hc, hi, -, hw⟩ := keccak_exec_facts h
  have hat : keccakCellsAt mem fp om ocap = cells := by simp [keccakCellsAt, hc]
  have hin : keccakInputAt mem fp om ocap f.read = input := by simp [keccakInputAt, hat, hi]
  have hom : (Vector.ofFn om).get = om := funext fun c ↦ by
    show (Vector.ofFn om)[c.val] = om c
    simp
  refine ⟨f, rfl, fun c ↦ ?_, fun k hk ↦ ?_⟩
  · rw [keccakRowOf_lanes, hin]
    show mem.read (fp * keccakInputCellOffset (Vector.ofFn om).get ocap c) = _
    rw [hom, ← keccakInput_eq_some_iff.mp hi c]
    exact (readCells_eq_some_iff _ _ _ _).mp hc c
  · rw [keccakRowOf_lanes, hin]
    exact hw k hk

end LeanVM.Arithmetization

end
