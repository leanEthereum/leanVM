/-
  LeanVM.Arithmetization.Completeness.KeccakRow

  The `KECCAK` row of a step: its columns from the image and the instruction, and its bindings
  when the step executes.
-/

module

public import LeanVM.Arithmetization.Completeness.KeccakPlace
public import LeanVM.Arithmetization.Tables.Keccak
public import LeanVM.Semantics.Lemmas
import LeanVM.Parameters.Field
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# The `KECCAK` row of a step

`keccakRowOf` builds the honest prover's row (`LeanVM.Prover.keccakRowAt`) of a `KECCAK` at
`(pc, fp)` over the image: the seventeen cells read (`readCells`), their input (`keccakInput`), the
output words of its permutation, the input words, and the fill limbs read off the cells and the
output cells (`keccakFills`). Its words are its lanes' (`keccakRowOf_valid`), and when the step
executes (`executeWith`) the row is bound to the image (`keccakRowOf_bound`, then
`keccak_holds_of` gives every read the circuit makes).
-/

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

/-- The seventeen cells of a `KECCAK` with these operands at `fp` over the image, all `0` where a
read fails. -/
noncomputable def keccakCellsAt {κ : ℕ} (mem : MemoryImage κ) (fp : K) (om : Fin 4 → K)
    (otail ob8 ocap : K) (ox : Fin 2 → K) : Fin 17 → E :=
  (readCells mem.read fp (keccakInputCellOffset om otail ob8 ocap ox)).getD fun _ ↦ 0

/-- The word at an address, as its limbs read back, `0` where there is none. -/
noncomputable def cellAt {κ : ℕ} (mem : MemoryImage κ) (a : K) : E :=
  E.ofLimbs (mem.limbsAt a)[0] (mem.limbsAt a)[1] (mem.limbsAt a)[2]

/-- The input state of a `KECCAK` step (`keccakInput`), the zero state where it fails. -/
noncomputable def keccakInputAt {κ : ℕ} (mem : MemoryImage κ) (fp : K) (om : Fin 4 → K)
    (otail ob8 ocap : K) (ox : Fin 2 → K) (f : KeccakFlags) : KeccakState :=
  (keccakInput f (keccakCellsAt mem fp om otail ob8 ocap ox)).getD (Vector.replicate 25 0)

/-- The fill limbs `(fill, fill0, fill1)` of a `KECCAK` row (`keccakFills`), off its cells and its
output cells. -/
noncomputable def keccakFillsAt {κ : ℕ} (mem : MemoryImage κ) (fp : K) (om : Fin 4 → K)
    (otail ob8 ocap oout : K) (ox : Fin 2 → K) (f : KeccakFlags) : K × K × K :=
  LeanVM.Prover.keccakFills f (keccakCellsAt mem fp om otail ob8 ocap ox) (cellAt mem (fp * oout))
    (cellAt mem (fp * (g * oout)))

/-- **The `KECCAK` row** of the step at `(pc, fp)` over the image with these operands and flags,
the read counts `cnt` and the bytecode count `rbc`. -/
noncomputable def keccakRowOf {κ : ℕ} (mem : MemoryImage κ) (pc fp : K) (om : Fin 4 → K)
    (otail ob8 ocap oout : K) (ox : Fin 2 → K) (f : KeccakFlags) (cnt : Vector K 30) (rbc : K) :
    KeccakRow K :=
  ⟨pc, fp, keccakFlagWord f, (keccakFillsAt mem fp om otail ob8 ocap oout ox f).2.2,
    #v[om 0, om 1, om 2, om 3], otail, ob8, ocap, oout, #v[ox 0, ox 1], (keccakFillsAt mem fp om otail ob8 ocap oout ox f).1,
    (keccakFillsAt mem fp om otail ob8 ocap oout ox f).2.1,
    Vector.ofFn fun l : Fin 25 ↦ laneK (keccakInputAt mem fp om otail ob8 ocap ox f) l,
    Vector.ofFn fun w : Fin 35 ↦
      outputWordK (keccakF1600 (keccakInputAt mem fp om otail ob8 ocap ox f)) w,
    Vector.ofFn fun i : Fin 21 ↦ inputWordK (keccakInputAt mem fp om otail ob8 ocap ox f)
      (keccakFlagWord f) (keccakFillsAt mem fp om otail ob8 ocap oout ox f).2.2 i, cnt, rbc⟩

/-- Output word `w` past the output words is `0`. -/
theorem outputWordK_of_le (S : KeccakState) {w : ℕ} (hw : 35 ≤ w) : outputWordK S w = 0 := by
  unfold outputWordK outputWords
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [keccakOutputWords, windowOffsets]; omega)]
  rfl

/-- Input word `v` past the input words is `0`. -/
theorem inputWordK_of_le (L : KeccakState) (F fill1 : K) {v : ℕ} (hv : 21 ≤ v) :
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

variable {κ : ℕ} (mem : MemoryImage κ) (pc fp : K) (om : Fin 4 → K) (otail ob8 ocap oout : K)
  (ox : Fin 2 → K) (f : KeccakFlags) (cnt : Vector K 30) (rbc : K)

/-- The row's input lanes are its input state. -/
theorem keccakRowOf_lanes :
    (keccakRowOf mem pc fp om otail ob8 ocap oout ox f cnt rbc).lanes =
      keccakInputAt mem fp om otail ob8 ocap ox f :=
  KeccakRow.lanes_of_lin fun l hl ↦ by simp [keccakRowOf]

/-- **The row's words are its lanes'**. -/
theorem keccakRowOf_valid :
    KeccakRowValid (keccakRowOf mem pc fp om otail ob8 ocap oout ox f cnt rbc) := by
  rw [KeccakRowValid, keccakRowOf_lanes]
  exact ⟨fun w ↦ by simp [keccakRowOf], fun i ↦ by simp [keccakRowOf]⟩

/-- The row's input words are its input's. -/
theorem keccakRowOf_inwCol :
    (keccakRowOf mem pc fp om otail ob8 ocap oout ox f cnt rbc).inwCol =
      inputWordK (keccakInputAt mem fp om otail ob8 ocap ox f) (keccakFlagWord f)
        (keccakFillsAt mem fp om otail ob8 ocap oout ox f).2.2 := by
  funext i
  by_cases hi : i < 21
  · simp [KeccakRow.inwCol, keccakRowOf, hi]
  · simp only [KeccakRow.inwCol, hi, ↓reduceDIte]
    exact (inputWordK_of_le _ _ _ (by omega)).symm

/-- The row's output words are its permutation's. -/
theorem keccakRowOf_outCol :
    (keccakRowOf mem pc fp om otail ob8 ocap oout ox f cnt rbc).outCol =
      outputWordK (keccakF1600 (keccakInputAt mem fp om otail ob8 ocap ox f)) := by
  funext w
  by_cases hw : w < 35
  · simp [KeccakRow.outCol, keccakRowOf, hw]
  · simp only [KeccakRow.outCol, hw, ↓reduceDIte]
    exact (outputWordK_of_le _ (by omega)).symm

end Row

/-- **What a `KECCAK` step that executes reads and writes**: its cells, its input, and the output
cells its flags name: under a placed write the two cells holding the output's value at its byte,
otherwise the first `written` cells of the output. -/
theorem keccak_exec_facts {read : K → Option E} {pc fp : K} {om : Fin 4 → K}
    {otail ob8 ocap oout : K} {ox : Fin 2 → K} {f : KeccakFlags} {r' : Registers K}
    (h : executeWith read ⟨pc, fp⟩ (.keccak om otail ob8 ocap oout ox f) = some r') :
    ∃ cells input, readCells read fp (keccakInputCellOffset om otail ob8 ocap ox) = some cells ∧
      keccakInput f cells = some input ∧ r' = Registers.next ⟨pc, fp⟩ ∧
      (∀ c, f.place = some c → ∃ a b, read (fp * oout) = some a ∧
        read (fp * (g * oout)) = some b ∧ a.limb 2 = 0 ∧ b.limb 2 = 0 ∧
        placedBytes c a b = outputValue (keccakF1600 input)) ∧
      (f.place = none → ∀ c : Fin 13, c.val < f.written →
        read (fp * (g ^ c.val * oout)) = some (cellsOfState (keccakF1600 input) f.outOdd c)) := by
  simp only [executeWith, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨cells, hc, input, hi, h⟩ := h
  refine ⟨cells, input, hc, hi, ?_⟩
  generalize keccakF1600 input = O at h ⊢
  cases hp : f.place with
  | none =>
    simp only [hp, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨u, hg, rfl⟩ := h
    exact ⟨rfl, fun _ h ↦ absurd h (by simp), fun _ ↦ guard_eq_some hg⟩
  | some c =>
    simp only [hp, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a, ha, b, hb, u, hg, rfl⟩ := h
    obtain ⟨h2a, h2b, hpb⟩ := guard_eq_some hg
    exact ⟨rfl, fun c' hc' ↦ ⟨a, b, ha, hb, h2a, h2b, by cases hc'; exact hpb⟩,
      fun h ↦ absurd h (by simp)⟩

/-- The read limb's fill of a row is the read limb that holds no lane. -/
theorem keccakFills_fst (f : KeccakFlags) (cells : Fin 17 → E) (a b : E) :
    (LeanVM.Prover.keccakFills f cells a b).1 =
      if f.odd then (cells 0).limb 0 else (cells 8).limb 1 := by
  unfold LeanVM.Prover.keccakFills
  cases f.place <;> rfl

/-- An output's placed write's words are its value's windows. -/
theorem outputWordK_placeWords (S : KeccakState) {w : ℕ} (hw : w ∈ placeWords) :
    outputWordK S w = K.ofLane (valueWindow (outputValue S) (placeOffset w)) := by
  simp only [placeWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  have hs : placeOffset w ∈ ([-6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16] : List ℤ) := by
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
executes, its row's flag word is its flags' and every read and write the row names holds of the
image. -/
theorem keccakRowOf_bound {κ : ℕ} {mem : MemoryImage κ} {pc fp : K} {om : Fin 4 → K}
    {otail ob8 ocap oout : K} {ox : Fin 2 → K} {f : KeccakFlags} {r' : Registers K}
    (h : executeWith mem.read ⟨pc, fp⟩ (.keccak om otail ob8 ocap oout ox f) = some r')
    (cnt : Vector K 30) (rbc : K) :
    KeccakBound mem (keccakRowOf mem pc fp om otail ob8 ocap oout ox f cnt rbc) := by
  obtain ⟨cells, input, hc, hi, -, hpl, hst⟩ := keccak_exec_facts h
  have hread := (readCells_eq_some_iff _ _ _ _).mp hc
  have hat : keccakCellsAt mem fp om otail ob8 ocap ox = cells := by simp [keccakCellsAt, hc]
  have hin : keccakInputAt mem fp om otail ob8 ocap ox f = input := by
    simp [keccakInputAt, hat, hi]
  have hF : keccakFillsAt mem fp om otail ob8 ocap oout ox f = LeanVM.Prover.keccakFills f cells
      (cellAt mem (fp * oout)) (cellAt mem (fp * (g * oout))) := by
    rw [keccakFillsAt, hat]
  have hlanes := keccakRowOf_lanes mem pc fp om otail ob8 ocap oout ox f cnt rbc
  have hW := keccakRowOf_inwCol mem pc fp om otail ob8 ocap oout ox f cnt rbc
  have hO := keccakRowOf_outCol mem pc fp om otail ob8 ocap oout ox f cnt rbc
  rw [hin] at hlanes hW hO
  have e : (keccakRowOf mem pc fp om otail ob8 ocap oout ox f cnt rbc).fp = fp ∧
      (keccakRowOf mem pc fp om otail ob8 ocap oout ox f cnt rbc).om.get = om ∧
      (keccakRowOf mem pc fp om otail ob8 ocap oout ox f cnt rbc).otail = otail ∧
      (keccakRowOf mem pc fp om otail ob8 ocap oout ox f cnt rbc).ob8 = ob8 ∧
      (keccakRowOf mem pc fp om otail ob8 ocap oout ox f cnt rbc).ocap = ocap ∧
      (keccakRowOf mem pc fp om otail ob8 ocap oout ox f cnt rbc).oout = oout ∧
      (keccakRowOf mem pc fp om otail ob8 ocap oout ox f cnt rbc).ox.get = ox ∧
      (keccakRowOf mem pc fp om otail ob8 ocap oout ox f cnt rbc).fword = keccakFlagWord f ∧
      (keccakRowOf mem pc fp om otail ob8 ocap oout ox f cnt rbc).fill =
        (keccakFillsAt mem fp om otail ob8 ocap oout ox f).1 ∧
      (keccakRowOf mem pc fp om otail ob8 ocap oout ox f cnt rbc).fill0 =
        (keccakFillsAt mem fp om otail ob8 ocap oout ox f).2.1 ∧
      (keccakRowOf mem pc fp om otail ob8 ocap oout ox f cnt rbc).fill1 =
        (keccakFillsAt mem fp om otail ob8 ocap oout ox f).2.2 :=
    ⟨rfl, funext fun i ↦ by fin_cases i <;> rfl, rfl, rfl, rfl, rfl,
      funext fun i ↦ by fin_cases i <;> rfl, rfl, rfl, rfl, rfl⟩
  generalize keccakFillsAt mem fp om otail ob8 ocap oout ox f = F at hF hW e
  generalize keccakRowOf mem pc fp om otail ob8 ocap oout ox f cnt rbc = r at *
  obtain ⟨fl, fl0, fl1⟩ := F
  obtain ⟨rfp, rom, rotail, rob8, rocap, roout, rox, rword, rfill, rfill0, rfill1⟩ := e
  have hfl : fl = if f.odd then (cells 0).limb 0 else (cells 8).limb 1 := by
    rw [← keccakFills_fst f cells (cellAt mem (fp * oout)) (cellAt mem (fp * (g * oout))), ← hF]
  have hcells := rowCells_of_keccakInput f cells input fl fl1 (fun ho ↦ by simp [hfl, ho])
    (fun ho ↦ by simp [hfl, ho]) hi
  refine ⟨f, rword, ⟨fun c ↦ ?_, fun c hcw ↦ ?_⟩⟩
  · rw [rfp, rom, rotail, rob8, rocap, rox, hread c, hcells c, hlanes, hW, rfill]
  · rw [rfp, roout, rfill0, rfill1, hO, hW]
    cases hp : f.place with
    | none =>
      rw [writeCell_state f.toKeccakFlagBits (keccakF1600 input) _ fl0 fl1 hp c]
      exact hst hp c ((KeccakFlagBits.writes_iff _ c).mp hcw)
    | some pc' =>
      obtain ⟨a, b, ha, hb, ha2, hb2, hab⟩ := hpl pc' hp
      have hfills : LeanVM.Prover.keccakFills f cells a b = (fl, fl0, fl1) := by
        rw [← MemoryImage.ofLimbs_limbsAt ha, ← MemoryImage.ofLimbs_limbsAt hb]
        exact hF.symm
      obtain ⟨h0, h1⟩ := placedCells_eq f cells pc' hp a b (outputWordK (keccakF1600 input))
        (inputWordK input (keccakFlagWord f) fl1) fl fl0 fl1 hfills
        (fun w hw ↦ by rw [hab, outputWordK_placeWords _ hw])
        (fun i hi ↦ inputWordK_fill _ _ _ hi) ha2 hb2
      obtain ⟨htwo, -, hall⟩ := KeccakFlagBits.place_facts f.valid hp
      have hc2 : c.val < 2 := by
        have h2 : f.written = 2 := by simp [KeccakFlagBits.written, hall, htwo]
        have := (KeccakFlagBits.writes_iff _ c).mp hcw
        omega
      rcases (show c.val = 0 ∨ c.val = 1 by omega) with hc0 | hc1
      · obtain rfl : c = 0 := Fin.ext hc0
        show mem.read (fp * (g ^ 0 * oout)) = _
        rw [pow_zero, one_mul, ← h0]
        exact ha
      · obtain rfl : c = 1 := Fin.ext hc1
        show mem.read (fp * (g ^ 1 * oout)) = _
        rw [pow_one, ← h1]
        exact hb

end LeanVM.Arithmetization

end
