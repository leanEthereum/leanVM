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

/-- The cells a `KECCAK` step writes from `[o_out]`, as the image holds them: the first `written` of
the flags. -/
noncomputable def keccakOutsAt {κ : ℕ} (mem : MemoryImage κ) (fp oout : K) (f : KeccakFlags) :
    List E :=
  (List.range f.written).map fun k ↦ cellAt mem (fp * (g ^ k * oout))

/-- The fills `(fill, fill_b, part_b, part_a, fill_a)` of a `KECCAK` row (`keccakFills`), off its
cells and the cells it writes. -/
noncomputable def keccakFillsAt {κ : ℕ} (mem : MemoryImage κ) (fp : K) (om : Fin 4 → K)
    (otail ob8 ocap oout : K) (ox : Fin 2 → K) (f : KeccakFlags) : K × K × K × K × K :=
  LeanVM.Prover.keccakFills f (keccakCellsAt mem fp om otail ob8 ocap ox) (keccakOutsAt mem fp oout f)

/-- **The `KECCAK` row** of the step at `(pc, fp)` over the image with these operands and flags,
the read counts `cnt` and the bytecode count `rbc`. -/
noncomputable def keccakRowOf {κ : ℕ} (mem : MemoryImage κ) (pc fp : K) (om : Fin 4 → K)
    (otail ob8 ocap oout : K) (ox : Fin 2 → K) (f : KeccakFlags) (cnt : Vector K 30) (rbc : K) :
    KeccakRow K :=
  let F := keccakFillsAt mem fp om otail ob8 ocap oout ox f
  ⟨pc, fp, keccakFlagWord f, F.2.2.1, F.2.2.2.1, #v[om 0, om 1, om 2, om 3], otail, ob8, ocap, oout,
    #v[ox 0, ox 1], F.1, F.2.1, F.2.2.2.2,
    Vector.ofFn fun l : Fin 25 ↦ laneK (keccakInputAt mem fp om otail ob8 ocap ox f) l,
    Vector.ofFn fun w : Fin 36 ↦
      outputWordK (keccakF1600 (keccakInputAt mem fp om otail ob8 ocap ox f)) w,
    Vector.ofFn fun i : Fin 27 ↦ inputWordK (keccakInputAt mem fp om otail ob8 ocap ox f)
      (keccakFlagWord f) F.2.2.1 F.2.2.2.1 i, cnt, rbc⟩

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
        (keccakFillsAt mem fp om otail ob8 ocap oout ox f).2.2.1
        (keccakFillsAt mem fp om otail ob8 ocap oout ox f).2.2.2.1 := by
  funext i
  by_cases hi : i < 27
  · simp [KeccakRow.inwCol, keccakRowOf, hi]
  · simp only [KeccakRow.inwCol, hi, ↓reduceDIte]
    exact (inputWordK_of_le _ _ _ _ (by omega)).symm

/-- The row's output words are its permutation's. -/
theorem keccakRowOf_outCol :
    (keccakRowOf mem pc fp om otail ob8 ocap oout ox f cnt rbc).outCol =
      outputWordK (keccakF1600 (keccakInputAt mem fp om otail ob8 ocap ox f)) := by
  funext w
  by_cases hw : w < 36
  · simp [KeccakRow.outCol, keccakRowOf, hw]
  · simp only [KeccakRow.outCol, hw, ↓reduceDIte]
    exact (outputWordK_of_le _ (by omega)).symm

end Row

/-- A `mapM` that succeeds read each element, the results in order. -/
theorem mapM_eq_some_getElem {α β : Type} (f : α → Option β) {xs : List α} {l : List β}
    (h : xs.mapM f = some l) :
    ∃ hl : l.length = xs.length, ∀ (i : ℕ) (hi : i < xs.length), f xs[i] = some (l[i]'(hl ▸ hi)) := by
  induction xs generalizing l with
  | nil => simp_all
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    cases hb : f x with
    | none => simp [hb] at h
    | some b =>
    cases hr : xs.mapM f with
    | none => simp [hb, hr] at h
    | some bs =>
    simp [hb, hr] at h
    subst h
    obtain ⟨hl, hget⟩ := ih hr
    refine ⟨by simp [hl], fun i hi ↦ ?_⟩
    cases i with
    | zero => simpa using hb
    | succ i => simpa using hget i (by simpa using hi)

/-- **What a `KECCAK` step that executes reads and writes**: its cells, its input, and the output
cells its flags name: under a placed write the `placedCells` cells holding the output's value at
its byte, otherwise the first `written` cells of the output. -/
theorem keccak_exec_facts {read : K → Option E} {pc fp : K} {om : Fin 4 → K}
    {otail ob8 ocap oout : K} {ox : Fin 2 → K} {f : KeccakFlags} {r' : Registers K}
    (h : executeWith read ⟨pc, fp⟩ (.keccak om otail ob8 ocap oout ox f) = some r') :
    ∃ cells input, readCells read fp (keccakInputCellOffset om otail ob8 ocap ox) = some cells ∧
      keccakInput f cells = some input ∧ r' = Registers.next ⟨pc, fp⟩ ∧
      (∀ c, f.place = some c → ∃ written : List E,
        (List.range (placedCells c)).mapM (fun k ↦ read (fp * (g ^ k * oout))) = some written ∧
        (∀ x ∈ written, x.limb 2 = 0) ∧ placedBytes c written = outputValue (keccakF1600 input)) ∧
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
    obtain ⟨written, hw, u, hg, rfl⟩ := h
    have hg' : (∀ x ∈ written, x.limb 2 = 0) ∧ placedBytes c written = outputValue O := by
      by_contra hn
      simp [guard, hn] at hg
    obtain ⟨h2, hpb⟩ := hg'
    exact ⟨rfl, fun c' hc' ↦ ⟨written, by cases hc'; exact hw, h2, by cases hc'; exact hpb⟩,
      fun h ↦ absurd h (by simp)⟩

/-- The read limb's fill of a row is the read limb that holds no lane. -/
theorem keccakFills_fst (f : KeccakFlags) (cells : Fin 17 → E) (outs : List E) :
    (LeanVM.Prover.keccakFills f cells outs).1 =
      if f.odd then (cells 0).limb 0 else (cells 8).limb 1 := by
  unfold LeanVM.Prover.keccakFills
  cases f.place <;> rfl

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
  have hF : keccakFillsAt mem fp om otail ob8 ocap oout ox f =
      LeanVM.Prover.keccakFills f cells (keccakOutsAt mem fp oout f) := by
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
      (keccakRowOf mem pc fp om otail ob8 ocap oout ox f cnt rbc).fillB =
        (keccakFillsAt mem fp om otail ob8 ocap oout ox f).2.1 ∧
      (keccakRowOf mem pc fp om otail ob8 ocap oout ox f cnt rbc).partB =
        (keccakFillsAt mem fp om otail ob8 ocap oout ox f).2.2.1 ∧
      (keccakRowOf mem pc fp om otail ob8 ocap oout ox f cnt rbc).partA =
        (keccakFillsAt mem fp om otail ob8 ocap oout ox f).2.2.2.1 ∧
      (keccakRowOf mem pc fp om otail ob8 ocap oout ox f cnt rbc).fillA =
        (keccakFillsAt mem fp om otail ob8 ocap oout ox f).2.2.2.2 :=
    ⟨rfl, funext fun i ↦ by fin_cases i <;> rfl, rfl, rfl, rfl, rfl,
      funext fun i ↦ by fin_cases i <;> rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  generalize keccakFillsAt mem fp om otail ob8 ocap oout ox f = F at hF hW e
  generalize keccakRowOf mem pc fp om otail ob8 ocap oout ox f cnt rbc = r at *
  obtain ⟨fl, fb, pb, pa, fa⟩ := F
  obtain ⟨rfp, rom, rotail, rob8, rocap, roout, rox, rword, rfill, rfillB, rpartB, rpartA,
    rfillA⟩ := e
  simp only at rfill rfillB rpartB rpartA rfillA hW
  have hfl : fl = if f.odd then (cells 0).limb 0 else (cells 8).limb 1 := by
    rw [← keccakFills_fst f cells (keccakOutsAt mem fp oout f), ← hF]
  have hcells := rowCells_of_keccakInput f cells input fl pb pa (fun ho ↦ by simp [hfl, ho])
    (fun ho ↦ by simp [hfl, ho]) hi
  refine ⟨f, rword, ⟨fun c ↦ ?_, fun c hcw ↦ ?_⟩⟩
  · rw [rfp, rom, rotail, rob8, rocap, rox, hread c, hcells c, hlanes, hW, rfill]
  · rw [rfp, roout, rfillB, rfillA, rpartA, hO, hW]
    cases hp : f.place with
    | none =>
      rw [writeCell_state f.toKeccakFlagBits (keccakF1600 input) _ fb fa pa hp c]
      exact hst hp c ((KeccakFlagBits.writes_iff f.valid c).mp hcw)
    | some pc' =>
      obtain ⟨written, hw, h2, hpb⟩ := hpl pc' hp
      obtain ⟨hlen, hget⟩ := mapM_eq_some_getElem _ hw
      simp only [List.length_range] at hlen hget
      have hwr : f.written = placedCells pc' := by simp [KeccakFlagBits.written, hp]
      have hcw' := (KeccakFlagBits.writes_iff f.valid c).mp hcw
      rw [hwr] at hcw'
      have houts : keccakOutsAt mem fp oout f = written := by
        refine List.ext_getElem (by simp [keccakOutsAt, hwr, hlen]) fun k hk hk' ↦ ?_
        have hg := hget k (by simp [keccakOutsAt, hwr] at hk; omega)
        simp only [List.getElem_range] at hg
        simp only [keccakOutsAt, List.getElem_map, List.getElem_range, cellAt]
        exact (MemoryImage.ofLimbs_limbsAt hg)
      rw [houts] at hF
      rcases hpf : LeanVM.Prover.placeFills (2 * pc'.val)
        (LeanVM.Arithmetization.cellLaneList written) with ⟨fb', pb', pa', fa'⟩
      simp only [LeanVM.Prover.keccakFills, hp] at hF
      rw [show (written.flatMap fun x ↦ [(x.limb 0).lane, (x.limb 1).lane]) = cellLaneList written
        from rfl, hpf] at hF
      simp only [Prod.mk.injEq] at hF
      obtain ⟨-, rfl, rfl, rfl, rfl⟩ := hF
      have hce := writtenCell_eq hp (keccakF1600 input) input (keccakFlagWord f) hlen h2 hpb hpf
        (c := c.val) hcw'
      rw [← hce]
      have := hget c.val hcw'
      simpa [List.getD_eq_getElem?_getD, hlen, hcw'] using this

end LeanVM.Arithmetization

end
