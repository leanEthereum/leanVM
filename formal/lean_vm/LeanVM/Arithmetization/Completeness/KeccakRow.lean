/-
  LeanVM.Arithmetization.Completeness.KeccakRow

  The `KECCAK` row of a step: its columns from the image, the instruction and the hinted value,
  and its bindings when the step executes.
-/

module

public import LeanVM.Arithmetization.Completeness.KeccakStream
public import LeanVM.Arithmetization.Tables.Keccak
public import LeanVM.Semantics.Lemmas
import LeanVM.Parameters.Field
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# The `KECCAK` row of a step

A `KECCAK` table row holds more than the state and the instruction: through its input lanes, the
hinted value. `keccakRowOf` builds the honest prover's row (`LeanVM.Prover.keccakRowAt`) of a
`KECCAK` at `(pc, fp)` over the image with the hinted value `v`: the thirteen cells read
(`readCells`), their input (`keccakInput`), the output words of its permutation, the input words,
and the fill limbs read off the cells and the output cells (`keccakFills`). Its words are its
lanes' (`keccakRowOf_valid`), and when the step executes with the hinted value `v`
(`executeWith`) the row is bound to the image (`keccakRowOf_bound`, then `keccak_holds_of` gives
every read the circuit makes).
-/

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

/-- The thirteen cells of a `KECCAK` with these operands and flags at `fp` over the image, a cell
the flags leave unread `0`, all `0` where a read fails. -/
noncomputable def keccakCellsAt {κ : ℕ} (mem : MemoryImage κ) (fp : K) (om : Vector K 6)
    (orun ob8 ocap : K) (f : KeccakFlags) : Fin 13 → E :=
  (readCells mem.read fp (keccakCellOffset om orun ob8 ocap) f.unread).getD fun _ ↦ 0

/-- The word at an address, as its limbs read back, `0` where there is none. -/
noncomputable def cellAt {κ : ℕ} (mem : MemoryImage κ) (a : K) : E :=
  E.ofLimbs (mem.limbsAt a)[0] (mem.limbsAt a)[1]

/-- The input state of a `KECCAK` step with the hinted value `v` (`keccakInput`), the zero state
where it fails. -/
noncomputable def keccakInputAt {κ : ℕ} (mem : MemoryImage κ) (fp : K) (om : Vector K 6)
    (orun ob8 ocap imm : K) (f : KeccakFlags) (v : Vector UInt8 18) : KeccakState :=
  (keccakInput f (keccakCellsAt mem fp om orun ob8 ocap f) imm v.toList).getD
    (Vector.replicate 25 0)

/-- The fill limbs of a `KECCAK` row (`keccakFills`), off its cells and its output cells. -/
noncomputable def keccakFillsAt {κ : ℕ} (mem : MemoryImage κ) (fp : K) (om : Vector K 6)
    (orun ob8 ocap oout : K) (f : KeccakFlags) : K × K :=
  LeanVM.Prover.keccakFills f (keccakCellsAt mem fp om orun ob8 ocap f) (cellAt mem (fp * oout))
    (cellAt mem (fp * (g * oout)))

/-- **The `KECCAK` row** of the step at `(pc, fp)` over the image with these operands, flags and
immediate, with the hinted value `v`, the read counts `cnt` and the bytecode count `rbc`. -/
noncomputable def keccakRowOf {κ : ℕ} (mem : MemoryImage κ) (pc fp : K) (om : Vector K 6)
    (orun ob8 ocap oout imm : K) (f : KeccakFlags) (v : Vector UInt8 18) (cnt : Vector K 26)
    (rbc : K) : KeccakRow K :=
  ⟨pc, fp, keccakFlagWord f, (keccakFillsAt mem fp om orun ob8 ocap oout f).2, om, orun, ob8, ocap,
    oout, imm, (keccakFillsAt mem fp om orun ob8 ocap oout f).1,
    Vector.ofFn fun l : Fin 25 ↦ laneK (keccakInputAt mem fp om orun ob8 ocap imm f v) l,
    Vector.ofFn fun w : Fin 35 ↦
      outputWordK (keccakF1600 (keccakInputAt mem fp om orun ob8 ocap imm f v)) w,
    Vector.ofFn fun i : Fin 41 ↦ inputWordK (keccakInputAt mem fp om orun ob8 ocap imm f v)
      (keccakFlagWord f) (keccakFillsAt mem fp om orun ob8 ocap oout f).2 i, cnt, rbc⟩

/-- Output word `w` past the output words is `0`. -/
theorem outputWordK_of_le (S : KeccakState) {w : ℕ} (hw : 35 ≤ w) : outputWordK S w = 0 := by
  unfold outputWordK outputWords
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [keccakOutputWords, windowOffsets]; omega)]
  rfl

/-- Input word `v` past the input words is `0`. -/
theorem inputWordK_of_le (L : KeccakState) (F fill1 : K) {v : ℕ} (hv : 41 ≤ v) :
    inputWordK L F fill1 v = 0 := by
  unfold inputWordK inputWords
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [keccakInputWords, keccakFlagCount]; omega)]
  rfl

/-- A row whose input lanes are a state's has that state as its lanes. -/
theorem KeccakRow.lanes_of_lin {r : KeccakRow K} {X : KeccakState}
    (h : ∀ l (hl : l < 25), r.lin[l] = laneK X l) : r.lanes = X := by
  rw [← laneState_stateLanes X]
  unfold KeccakRow.lanes laneState
  congr 1
  funext l
  rw [Fin.getElem_fin, h l l.isLt]
  rfl

section Row

variable {κ : ℕ} (mem : MemoryImage κ) (pc fp : K) (om : Vector K 6) (orun ob8 ocap oout imm : K)
  (f : KeccakFlags) (v : Vector UInt8 18) (cnt : Vector K 26) (rbc : K)

/-- The row's input lanes are its input state. -/
theorem keccakRowOf_lanes :
    (keccakRowOf mem pc fp om orun ob8 ocap oout imm f v cnt rbc).lanes =
      keccakInputAt mem fp om orun ob8 ocap imm f v :=
  KeccakRow.lanes_of_lin fun l hl ↦ by simp [keccakRowOf]

/-- **The row's words are its lanes'**. -/
theorem keccakRowOf_valid :
    KeccakRowValid (keccakRowOf mem pc fp om orun ob8 ocap oout imm f v cnt rbc) := by
  rw [KeccakRowValid, keccakRowOf_lanes]
  exact ⟨fun w ↦ by simp [keccakRowOf], fun i ↦ by simp [keccakRowOf]⟩

/-- The row's input words are its input's. -/
theorem keccakRowOf_inwCol :
    (keccakRowOf mem pc fp om orun ob8 ocap oout imm f v cnt rbc).inwCol =
      inputWordK (keccakInputAt mem fp om orun ob8 ocap imm f v) (keccakFlagWord f)
        (keccakFillsAt mem fp om orun ob8 ocap oout f).2 := by
  funext i
  by_cases hi : i < 41
  · simp [KeccakRow.inwCol, keccakRowOf, hi]
  · simp only [KeccakRow.inwCol, hi, ↓reduceDIte]
    exact (inputWordK_of_le _ _ _ (by omega)).symm

/-- The row's output words are its permutation's. -/
theorem keccakRowOf_outCol :
    (keccakRowOf mem pc fp om orun ob8 ocap oout imm f v cnt rbc).outCol =
      outputWordK (keccakF1600 (keccakInputAt mem fp om orun ob8 ocap imm f v)) := by
  funext w
  by_cases hw : w < 35
  · simp [KeccakRow.outCol, keccakRowOf, hw]
  · simp only [KeccakRow.outCol, hw, ↓reduceDIte]
    exact (outputWordK_of_le _ (by omega)).symm

end Row

/-- **What a `KECCAK` step that executes reads and writes**: its cells, its input with the hinted
value, and the output cells its flags name. -/
theorem keccak_exec_facts {read : K → Option E} {free : Registers K → Vector UInt8 18}
    {pc fp : K} {om : Vector K 6} {orun ob8 ocap oout imm : K} {f : KeccakFlags}
    {r' : Registers K}
    (h : executeWith read free ⟨pc, fp⟩ (.keccak om orun ob8 ocap oout imm f) = some r') :
    ∃ cells input, readCells read fp (keccakCellOffset om orun ob8 ocap) f.unread = some cells ∧
      keccakInput f cells imm (free ⟨pc, fp⟩).toList = some input ∧
      r' = Registers.next ⟨pc, fp⟩ ∧
      (f.st = true → ∀ c : Fin 13,
        read (fp * (g ^ c.val * oout)) = some (cellsOfState (keccakF1600 input) f.outOdd c)) ∧
      (∀ c, f.st = false → f.sw = some c → ∃ a b, read (fp * oout) = some a ∧
        read (fp * (g * oout)) = some b ∧ streamWindow c a b = outputValue (keccakF1600 input)) ∧
      (f.st = false → f.sw = none → f.w0 = true →
        read (fp * oout) = some (firstOutputCell (keccakF1600 input))) ∧
      (f.st = false → f.sw = none → f.w1 = true →
        read (fp * (g * oout)) = some (secondOutputCell f.trunc (keccakF1600 input))) := by
  simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨cells, hc, input, hi, h⟩ := h
  refine ⟨cells, input, hc, hi, ?_⟩
  generalize keccakF1600 input = O at h ⊢
  cases hst : f.st <;> cases hs : f.sw <;> cases hw0 : f.w0 <;> cases hw1 : f.w1 <;>
    simp_all [Option.bind_eq_some_iff] <;>
    aesop

/-- Under a stream write the cell that holds no lane reads zero (`keccakInput`'s guard). -/
theorem keccakInput_sw_limb {f : KeccakFlags} {cells : Fin 13 → E} {imm : K} {v : List UInt8}
    {input : KeccakState} (hs : f.sw.isSome = true) (h : keccakInput f cells imm v = some input) :
    (cells 0).limb 0 = 0 := by
  by_contra hne
  simp [keccakInput, hs, hne] at h

/-- An output's stream words are its value's windows. -/
theorem outputWordK_streamWords (S : KeccakState) {w : ℕ} (hw : w ∈ streamWords) :
    outputWordK S w = K.ofLane (valueWindow (outputValue S) (streamOffset w)) := by
  simp only [streamWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  have hs : streamOffset w ∈ ([-6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16] : List ℤ) := by
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [outputWordK_eq S (by omega), valueWindow_outputValue S hs]
  congr 2
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The input words of `fill1`'s low `2`, `4` and `6` bytes. -/
theorem inputWordK_fill (L : KeccakState) (F fill1 : K) {i : ℕ} (hi : i < 3) :
    inputWordK L F fill1 (iwFillLo + i) =
      K.ofLane (fill1.lane &&& LeanVM.Prover.lowBytes (2 * (i + 1))) := by
  obtain ⟨f0, f1, f2⟩ := inputWordK_fills L F fill1
  interval_cases i
  · rw [Nat.add_zero, f0]; rfl
  · rw [f1]; rfl
  · rw [f2]; rfl

/-- **The row of a step that executes is bound to the image**: if the `KECCAK` at `(pc, fp)`
executes with hinted values `free` that give it `v`, its row's flag word is its flags' and every
read and write the row names holds of the image. -/
theorem keccakRowOf_bound {κ : ℕ} {mem : MemoryImage κ} {free : Registers K → Vector UInt8 18}
    {pc fp : K} {om : Vector K 6} {orun ob8 ocap oout imm : K} {f : KeccakFlags}
    {r' : Registers K} {v : Vector UInt8 18}
    (h : executeWith mem.read free ⟨pc, fp⟩ (.keccak om orun ob8 ocap oout imm f) = some r')
    (hv : free ⟨pc, fp⟩ = v) (cnt : Vector K 26) (rbc : K) :
    KeccakBound mem (keccakRowOf mem pc fp om orun ob8 ocap oout imm f v cnt rbc) := by
  obtain ⟨cells, input, hc, hi, -, hst, hsw, hw0, hw1⟩ := keccak_exec_facts h
  rw [hv] at hi
  have hread := (readCells_eq_some_iff _ _ _ _ _).mp hc
  have hat : keccakCellsAt mem fp om orun ob8 ocap f = cells := by simp [keccakCellsAt, hc]
  have hin : keccakInputAt mem fp om orun ob8 ocap imm f v = input := by
    simp [keccakInputAt, hat, hi]
  have hF : keccakFillsAt mem fp om orun ob8 ocap oout f = LeanVM.Prover.keccakFills f cells
      (cellAt mem (fp * oout)) (cellAt mem (fp * (g * oout))) := by
    rw [keccakFillsAt, hat]
  have hlanes := keccakRowOf_lanes mem pc fp om orun ob8 ocap oout imm f v cnt rbc
  have hW := keccakRowOf_inwCol mem pc fp om orun ob8 ocap oout imm f v cnt rbc
  have hO := keccakRowOf_outCol mem pc fp om orun ob8 ocap oout imm f v cnt rbc
  rw [hin] at hlanes hW hO
  have e : (keccakRowOf mem pc fp om orun ob8 ocap oout imm f v cnt rbc).fp = fp ∧
      (keccakRowOf mem pc fp om orun ob8 ocap oout imm f v cnt rbc).om = om ∧
      (keccakRowOf mem pc fp om orun ob8 ocap oout imm f v cnt rbc).orun = orun ∧
      (keccakRowOf mem pc fp om orun ob8 ocap oout imm f v cnt rbc).ob8 = ob8 ∧
      (keccakRowOf mem pc fp om orun ob8 ocap oout imm f v cnt rbc).ocap = ocap ∧
      (keccakRowOf mem pc fp om orun ob8 ocap oout imm f v cnt rbc).oout = oout ∧
      (keccakRowOf mem pc fp om orun ob8 ocap oout imm f v cnt rbc).imm = imm ∧
      (keccakRowOf mem pc fp om orun ob8 ocap oout imm f v cnt rbc).fword = keccakFlagWord f ∧
      (keccakRowOf mem pc fp om orun ob8 ocap oout imm f v cnt rbc).fill0 =
        (keccakFillsAt mem fp om orun ob8 ocap oout f).1 ∧
      (keccakRowOf mem pc fp om orun ob8 ocap oout imm f v cnt rbc).fill1 =
        (keccakFillsAt mem fp om orun ob8 ocap oout f).2 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  generalize keccakFillsAt mem fp om orun ob8 ocap oout f = F at hF hW e
  generalize keccakRowOf mem pc fp om orun ob8 ocap oout imm f v cnt rbc = r at *
  obtain ⟨rfp, rom, rorun, rob8, rocap, roout, rimm, rword, rfill0, rfill1⟩ := e
  have hskip : ∀ c, f.unread c = true → cells c = 0 := fun c hk ↦ by simpa [hk] using hread c
  have hfill0 : f.odd = true → (cells 0).limb 0 = F.1 + if f.sw.isSome then F.1 else 0 := by
    intro ho
    cases hs : f.sw with
    | none => simp [hF, LeanVM.Prover.keccakFills, hs, ho]
    | some c =>
      simp [keccakInput_sw_limb (by simp [hs]) hi, CharTwo.add_self_eq_zero]
  have hfill8 : f.odd = false → (cells 8).limb 1 = F.1 := by
    intro ho
    cases hs : f.sw with
    | none => simp [hF, LeanVM.Prover.keccakFills, hs, ho]
    | some c =>
      have := KeccakFlagBits.sw_odd f.valid
      simp_all
  have hcells := rowCells_of_keccakInput f cells imm _ input F.1 F.2 hskip hfill0 hfill8 hi
  refine ⟨f, rword, ⟨fun c hu ↦ ?_, fun c hcw ↦ ?_⟩⟩
  · have e1 := hread c
    simp only [hu, Bool.false_eq_true, ↓reduceIte] at e1
    rw [rfp, rom, rorun, rob8, rocap, e1, hcells c, rowCellsU_apply, hu, hlanes, hW, rfill0, rimm]
    rfl
  · rw [rfp, roout, rfill0, rfill1, hO, hW]
    cases hs : f.st
    · have hc01 : (c.val = 0 ∧ f.w0 = true) ∨ (c.val = 1 ∧ f.w1 = true) := by
        simpa [KeccakFlagBits.writes, hs] using hcw
      cases hsw' : f.sw with
      | none =>
        obtain ⟨h0, h1⟩ := writeCell_first f (keccakF1600 input)
          (inputWordK input (keccakFlagWord f) F.2) F.1 F.2 hs hsw'
        rcases hc01 with ⟨hc0, hb⟩ | ⟨hc1, hb⟩
        · obtain rfl : c = 0 := Fin.ext hc0
          show mem.read (fp * (g ^ 0 * oout)) = _
          rw [h0, pow_zero, one_mul]
          exact hw0 hs hsw' hb
        · obtain rfl : c = 1 := Fin.ext hc1
          show mem.read (fp * (g ^ 1 * oout)) = _
          rw [h1, pow_one]
          exact hw1 hs hsw' hb
      | some sc =>
        obtain ⟨a, b, ha, hb, hab⟩ := hsw sc hs hsw'
        have hfills : LeanVM.Prover.keccakFills f cells a b = (F.1, F.2) := by
          rw [← MemoryImage.ofLimbs_limbsAt ha, ← MemoryImage.ofLimbs_limbsAt hb]
          exact hF.symm
        obtain ⟨h0, h1⟩ := streamCells_eq f cells sc hsw' a b (outputWordK (keccakF1600 input))
          (inputWordK input (keccakFlagWord f) F.2) F.1 F.2 hfills
          (fun w hw ↦ by rw [hab, outputWordK_streamWords _ hw])
          (fun i hi ↦ inputWordK_fill _ _ _ hi)
        rcases hc01 with ⟨hc0, -⟩ | ⟨hc1, -⟩
        · obtain rfl : c = 0 := Fin.ext hc0
          show mem.read (fp * (g ^ 0 * oout)) = _
          rw [← h0, pow_zero, one_mul]
          exact ha
        · obtain rfl : c = 1 := Fin.ext hc1
          show mem.read (fp * (g ^ 1 * oout)) = _
          rw [← h1, pow_one]
          exact hb
    · rw [writeCell_st f (keccakF1600 input) _ F.1 F.2 hs c]
      exact hst hs c

end LeanVM.Arithmetization

end
