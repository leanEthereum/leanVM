/-
  LeanVM.Arithmetization.Completeness.KeccakRow

  The `KECCAK` row of a step at its position in the `KECCAK` table: its columns from the image, the
  instruction, the position, the state the row before it leaves and the hinted value, and its
  bindings when the step holds there.
-/

module

public import LeanVM.Arithmetization.Completeness.KeccakStream
public import LeanVM.Semantics.Lemmas
import LeanVM.Parameters.Field
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.IntervalCases

@[expose] public section

/-!
# The `KECCAK` row of a step

A `KECCAK` table row holds more than the state and the instruction: its position `p` (the column
`idx = g^p`), the previous row's output words (`prev`) and, through its input lanes, the hinted
value. `keccakRowOf` builds the honest prover's row (`LeanVM.Prover.keccakRowAt`) of a `KECCAK` at
`(pc, fp)` over the image, at position `p`, after the state `prev`, with the hinted value `v`: the
nine message cells read, their input (`keccakInput`), the output words of its permutation, the
previous state's words, the input words, and the fill limbs read off the message and the output
cells (`keccakFills`). Its words are its lanes' (`keccakRowOf_valid`), and when the step holds
there (`keccakRow?` succeeds) the row is bound to the image (`keccakRowOf_bound`, then
`keccak_holds_of` gives every read the circuit makes).
-/

namespace LeanVM.Arithmetization

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

/-- The nine message cells of a `KECCAK` with these operands and flags at `fp` over the image, a
cell the flags skip `0`, all `0` where a read fails. -/
noncomputable def keccakCellsAt {κ : ℕ} (mem : MemoryImage κ) (fp : K) (om : Vector K 6)
    (orun ob8 : K) (f : KeccakFlags) : Fin 9 → E :=
  (readMessage mem.read fp (keccakMessageOffset om orun ob8) f.skips).getD fun _ ↦ 0

/-- The word at an address, as its limbs read back, `0` where there is none. -/
noncomputable def cellAt {κ : ℕ} (mem : MemoryImage κ) (a : K) : E :=
  E.ofLimbs (mem.limbsAt a)[0] (mem.limbsAt a)[1]

/-- The input state of a `KECCAK` step (`keccakInput`), the zero state where it fails. -/
noncomputable def keccakInputAt {κ : ℕ} (mem : MemoryImage κ) (fp : K) (om : Vector K 6)
    (orun ob8 imm : K) (f : KeccakFlags) (prev : KeccakState) (v : Vector UInt8 18) :
    KeccakState :=
  (keccakInput f (keccakCellsAt mem fp om orun ob8 f) imm prev v.toList).getD zeroState

/-- The fill limbs of a `KECCAK` row (`keccakFills`), off its message and its output cells. -/
noncomputable def keccakFillsAt {κ : ℕ} (mem : MemoryImage κ) (fp : K) (om : Vector K 6)
    (orun ob8 oout : K) (f : KeccakFlags) : K × K :=
  LeanVM.Prover.keccakFills f (keccakCellsAt mem fp om orun ob8 f) (cellAt mem (fp * oout))
    (cellAt mem (fp * (g * oout)))

/-- **The `KECCAK` row** of the step at `(pc, fp)` over the image with these operands, flags and
immediate, at position `p` after the state `prev`, with the hinted value `v`, the read counts
`cnt` and the bytecode count `rbc`. -/
noncomputable def keccakRowOf {κ : ℕ} (mem : MemoryImage κ) (pc fp : K) (om : Vector K 6)
    (orun ob8 otok oout imm : K) (f : KeccakFlags) (p : ℕ) (prev : KeccakState)
    (v : Vector UInt8 18) (cnt : Vector K 13) (rbc : K) : KeccakRow K :=
  ⟨pc, fp, keccakFlagWord f, (keccakFillsAt mem fp om orun ob8 oout f).2, om, orun, ob8, otok,
    oout, imm, (keccakFillsAt mem fp om orun ob8 oout f).1,
    Vector.ofFn fun l : Fin 25 ↦ laneK (keccakInputAt mem fp om orun ob8 imm f prev v) l,
    Vector.ofFn fun w : Fin 35 ↦
      outputWordK (keccakF1600 (keccakInputAt mem fp om orun ob8 imm f prev v)) w,
    Vector.ofFn fun j : Fin 29 ↦ prevWordK prev j, g ^ p,
    Vector.ofFn fun i : Fin 39 ↦ inputWordK (keccakInputAt mem fp om orun ob8 imm f prev v)
      (keccakFlagWord f) (keccakFillsAt mem fp om orun ob8 oout f).2 i, cnt, rbc⟩

section Row

variable {κ : ℕ} (mem : MemoryImage κ) (pc fp : K) (om : Vector K 6) (orun ob8 otok oout imm : K)
  (f : KeccakFlags) (p : ℕ) (prev : KeccakState) (v : Vector UInt8 18) (cnt : Vector K 13) (rbc : K)

/-- The row's input lane `l` is its input state's. -/
theorem keccakRowOf_lin {l : ℕ} (hl : l < 25) :
    (keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v cnt rbc).lin[l] =
      laneK (keccakInputAt mem fp om orun ob8 imm f prev v) l := by
  rw [show (keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v cnt rbc).lin =
    Vector.ofFn fun l : Fin 25 ↦ laneK (keccakInputAt mem fp om orun ob8 imm f prev v) l from rfl,
    Vector.getElem_ofFn]

/-- A row whose input lanes are a state's has that state as its lanes. -/
theorem KeccakRow.lanes_of_lin {r : KeccakRow K} {X : KeccakState}
    (h : ∀ l (hl : l < 25), r.lin[l] = laneK X l) : r.lanes = X := by
  rw [← laneState_stateLanes X]
  unfold KeccakRow.lanes laneState
  congr 1
  funext l
  rw [Fin.getElem_fin, h l l.isLt]
  rfl

/-- The row's input lanes are its input state. -/
theorem keccakRowOf_lanes :
    (keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v cnt rbc).lanes =
      keccakInputAt mem fp om orun ob8 imm f prev v :=
  KeccakRow.lanes_of_lin fun _ hl ↦ keccakRowOf_lin mem pc fp om orun ob8 otok oout imm f p prev v
    cnt rbc hl

/-- **The row's words are its lanes'**. -/
theorem keccakRowOf_valid :
    KeccakRowValid (keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v cnt rbc) := by
  rw [KeccakRowValid, keccakRowOf_lanes]
  exact ⟨fun w ↦ by simp [keccakRowOf], fun i ↦ by simp [keccakRowOf]⟩

/-- The row's previous word `j` is the previous state's, below `29`. -/
theorem keccakRowOf_prevCol {j : ℕ} (hj : j < 29) :
    (keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v cnt rbc).prevCol j =
      prevWordK prev j := by
  simp [KeccakRow.prevCol, keccakRowOf, hj]

/-- The row's input word `i` is its input's, below `39`. -/
theorem keccakRowOf_inwCol {i : ℕ} (hi : i < 39) :
    (keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v cnt rbc).inwCol i =
      inputWordK (keccakInputAt mem fp om orun ob8 imm f prev v) (keccakFlagWord f)
        (keccakFillsAt mem fp om orun ob8 oout f).2 i := by
  simp [KeccakRow.inwCol, keccakRowOf, hi]

/-- The row's output word `w` is its permutation's, below `35`. -/
theorem keccakRowOf_outCol {w : ℕ} (hw : w < 35) :
    (keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v cnt rbc).outCol w =
      outputWordK (keccakF1600 (keccakInputAt mem fp om orun ob8 imm f prev v)) w := by
  simp [KeccakRow.outCol, keccakRowOf, hw]

end Row

/-- A limb of a row's cell reads only the previous words below `29`. -/
theorem rowLimb_congr (f : KeccakFlagBits) (L : KeccakState) {P P' : ℕ → K} (fill0 : K)
    (hP : ∀ j < 29, P j = P' j) (o : Option ℕ) (ho : ∀ l, o = some l → l < 29) :
    rowLimb f L P fill0 o = rowLimb f L P' fill0 o := by
  cases o with
  | none => rfl
  | some l => simp only [rowLimb, hP l (ho l rfl)]

/-- The terms the flags add to a cell read only the previous words below `29` and the input words
below `39`. -/
theorem cellExtra_congr (f : KeccakFlagBits) (L : KeccakState) {P P' W W' : ℕ → K}
    (fill0 imm : K) (hP : ∀ j < 29, P j = P' j) (hW : ∀ i < 39, W i = W' i) (c h : ℕ) :
    cellExtra f L P W fill0 imm c h = cellExtra f L P' W' fill0 imm c h := by
  have p0 := hP 0 (by decide)
  have p1 := hP 1 (by decide)
  have p25 := hP 25 (by decide)
  have p26 := hP 26 (by decide)
  have p27 := hP 27 (by decide)
  have p28 := hP 28 (by decide)
  have w2 := hW iwLo16In2 (by decide)
  have w3 := hW iwUswIn3 (by decide)
  have w4 := hW iwVswIn4 (by decide)
  have w7 := hW iwLo16In7 (by decide)
  have wm := hW iwMidIn7 (by decide)
  have w9 := hW iwLo32In9 (by decide)
  unfold cellExtra
  split <;> simp only [p0, p1, p25, p26, p27, p28, w2, w3, w4, w7, wm, w9]

theorem cellLanes_lt (odd : Bool) {c : ℕ} (hc : c < 9) :
    (∀ l, (cellLanes odd c).1 = some l → l < 29) ∧ ∀ l, (cellLanes odd c).2 = some l → l < 29 := by
  unfold cellLanes
  split_ifs <;> simp <;> omega

/-- A row's cells read only the previous words below `29` and the input words below `39`. -/
theorem rowCells_congr (f : KeccakFlagBits) (L : KeccakState) {P P' W W' : ℕ → K} (fill0 imm : K)
    (hP : ∀ j < 29, P j = P' j) (hW : ∀ i < 39, W i = W' i) (c : Fin 9) :
    rowCells f L P W fill0 imm c = rowCells f L P' W' fill0 imm c := by
  have hl := cellLanes_lt f.odd c.isLt
  unfold rowCells
  rw [rowLimb_congr f L fill0 hP _ hl.1, rowLimb_congr f L fill0 hP _ hl.2,
    cellExtra_congr f L fill0 imm hP hW, cellExtra_congr f L fill0 imm hP hW]

/-- The writes of flags without a stream write: the output's lanes `0…3`, under `trunc` the piece
then zero. -/
theorem writeLimbs_none {f : KeccakFlagBits} (hs : f.sw = none) (O W : ℕ → K) (fill0 fill1 : K) :
    writeLimbs f O W fill0 fill1 =
      #v[O 0, O 1, if f.trunc then O 25 else O 2, if f.trunc then 0 else O 3] := by
  simp [writeLimbs, hs]

/-- The writes of a stream write at byte `2c`. -/
theorem writeLimbs_some {f : KeccakFlagBits} {c : Fin 8} (hs : f.sw = some c) (O W : ℕ → K)
    (fill0 fill1 : K) : writeLimbs f O W fill0 fill1 = streamLimbs O W fill0 fill1 c := by
  simp [writeLimbs, hs]

/-- **What a step that holds reads and writes**: its cells, its input, its output, and the reads and
writes its flags name (`keccakRow?`). -/
theorem keccakRow?_facts {prog : LeanIsaProgram} {read : K → Option E} {p : ℕ}
    {prev out : KeccakState} {v : Vector UInt8 18} {pc fp : K} {om : Vector K 6}
    {orun ob8 otok oout imm : K} {f : KeccakFlags}
    (hf : prog.fetch pc = some (.keccak om orun ob8 otok oout imm f))
    (h : keccakRow? prog read p prev v ⟨pc, fp⟩ = some out) :
    ∃ cells input, readMessage read fp (keccakMessageOffset om orun ob8) f.skips = some cells ∧
      keccakInput f cells imm prev v.toList = some input ∧ out = keccakF1600 input ∧
      (f.linked = true → read (fp * otok) = some (ofK (addressOfIndex p))) ∧
      (∀ c, f.sw = some c → (cells 0).limb 0 = 0 ∧ ∃ a b, read (fp * oout) = some a ∧
        read (fp * (g * oout)) = some b ∧ streamWindow c a b = outputValue out) ∧
      (f.sw = none → f.w0 = true → read (fp * oout) = some (firstOutputCell out)) ∧
      (f.sw = none → f.w1 = true →
        read (fp * (g * oout)) = some (secondOutputCell f.trunc out)) ∧
      (f.more = true → read (fp * (g ^ 2 * oout)) = some (ofK (addressOfIndex (p + 1)))) := by
  unfold keccakRow? at h
  simp only [hf] at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨cells, hc, input, hi, h⟩ := h
  refine ⟨cells, input, hc, hi, ?_⟩
  generalize keccakF1600 input = O at h ⊢
  cases hl : f.linked <;> cases hs : f.sw <;> cases hw0 : f.w0 <;> cases hw1 : f.w1 <;>
    cases hm : f.more <;>
    simp_all [Option.bind_eq_some_iff] <;>
    aesop

/-- An output's stream words are its value's windows. -/
theorem outputWordK_streamWords (S : KeccakState) {w : ℕ} (hw : w ∈ streamWords) :
    outputWordK S w = K.ofLane (valueWindow (outputValue S) (streamOffset w)) := by
  simp only [streamWords, List.mem_cons, List.not_mem_nil, or_false] at hw
  have hs : streamOffset w ∈ ([-6, -4, -2, 0, 2, 4, 6, 8, 10, 12, 14, 16] : List ℤ) := by
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [outputWordK_eq S (by omega), valueWindow_outputValue S hs]
  congr 2
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Input words `35` to `37` are `fill1`'s low `2`, `4` and `6` bytes. -/
theorem inputWordK_fill (L : KeccakState) (F fill1 : K) {i : ℕ} (hi : i < 3) :
    inputWordK L F fill1 (35 + i) =
      K.ofLane (fill1.lane &&& LeanVM.Prover.lowBytes (2 * (i + 1))) := by
  rw [inputWordK_eq L F fill1 (by omega)]
  congr 1
  interval_cases i <;> simp [inputWordWindows, iwFillLo, iwMidIn7, iwVswIn4, iwUswIn3, iwLo32In9,
    iwLo16In7, iwLo16In2, keccakFlagCount, flagSlot, fillSlot, wordOf, LeanVM.Prover.lowBytes]

/-- **The row of a step that holds is bound to the image**, and its permutation is the step's
output: if the `KECCAK` at `(pc, fp)` holds at position `p` after `prev` with the hinted value `v`
(`keccakRow?`), its row's flag word is its flags' and every read and write the row names holds of
the image. -/
theorem keccakRowOf_bound {κ : ℕ} {prog : LeanIsaProgram} {mem : MemoryImage κ} {pc fp : K}
    {om : Vector K 6} {orun ob8 otok oout imm : K} {f : KeccakFlags} {p : ℕ}
    {prev out : KeccakState} {v : Vector UInt8 18}
    (hf : prog.fetch pc = some (.keccak om orun ob8 otok oout imm f))
    (h : keccakRow? prog mem.read p prev v ⟨pc, fp⟩ = some out) (cnt : Vector K 13) (rbc : K) :
    KeccakBound mem (keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v cnt rbc) ∧
      keccakF1600 (keccakInputAt mem fp om orun ob8 imm f prev v) = out := by
  obtain ⟨cells, input, hc, hi, rfl, htok, hsw, hw0, hw1, hmore⟩ := keccakRow?_facts hf h
  have hread := (readMessage_eq_some_iff _ _ _ _ _).mp hc
  have hat : keccakCellsAt mem fp om orun ob8 f = cells := by simp [keccakCellsAt, hc]
  have hin : keccakInputAt mem fp om orun ob8 imm f prev v = input := by
    simp [keccakInputAt, hat, hi]
  refine ⟨?_, by rw [hin]⟩
  have hF : keccakFillsAt mem fp om orun ob8 oout f = LeanVM.Prover.keccakFills f cells
      (cellAt mem (fp * oout)) (cellAt mem (fp * (g * oout))) := by
    rw [keccakFillsAt, hat]
  generalize hFv : keccakFillsAt mem fp om orun ob8 oout f = F at hF
  have hskip : ∀ c, f.skips c = true → cells c = 0 := fun c hk ↦ by simpa [hk] using hread c
  have hfill0 : f.odd = true → (cells 0).limb 0 = F.1 + if f.sw.isSome then F.1 else 0 := by
    intro ho
    cases hs : f.sw with
    | none => simp [hF, LeanVM.Prover.keccakFills, hs, ho]
    | some c => simp [(hsw c hs).1, CharTwo.add_self_eq_zero]
  have hfill8 : f.odd = false → (cells 8).limb 1 = F.1 := by
    intro ho
    cases hs : f.sw with
    | none => simp [hF, LeanVM.Prover.keccakFills, hs, ho]
    | some c =>
      have := KeccakFlagBits.sw_odd f.valid
      simp_all
  obtain ⟨hA, hB, hC⟩ := rowCells_of_keccakInput f cells imm prev v.toList input F.1 F.2 hskip
    hfill0 hfill8 hi
  have hlanes := keccakRowOf_lanes mem pc fp om orun ob8 otok oout imm f p prev v cnt rbc
  rw [hin] at hlanes
  have hP := fun j (hj : j < 29) ↦
    keccakRowOf_prevCol mem pc fp om orun ob8 otok oout imm f p prev v cnt rbc hj
  have hW := fun i (hi : i < 39) ↦
    keccakRowOf_inwCol mem pc fp om orun ob8 otok oout imm f p prev v cnt rbc hi
  have hO := fun w (hw : w < 35) ↦
    keccakRowOf_outCol mem pc fp om orun ob8 otok oout imm f p prev v cnt rbc hw
  rw [hin, hFv] at hW
  rw [hin] at hO
  have hlin : ∀ l (hl : l < 25),
      (keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v cnt rbc).lin[l] = laneK input l :=
    fun l hl ↦ by simp [keccakRowOf, hin]
  have e : (keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v cnt rbc).fp = fp ∧
      (keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v cnt rbc).om = om ∧
      (keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v cnt rbc).orun = orun ∧
      (keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v cnt rbc).ob8 = ob8 ∧
      (keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v cnt rbc).otok = otok ∧
      (keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v cnt rbc).oout = oout ∧
      (keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v cnt rbc).imm = imm ∧
      (keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v cnt rbc).idx = g ^ p ∧
      (keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v cnt rbc).fword =
        keccakFlagWord f ∧
      (keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v cnt rbc).fill0 = F.1 ∧
      (keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v cnt rbc).fill1 = F.2 := by
    rw [← hFv]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  generalize keccakRowOf mem pc fp om orun ob8 otok oout imm f p prev v cnt rbc = r at *
  obtain ⟨rfp, rom, rorun, rob8, rotok, roout, rimm, ridx, rword, rfill0, rfill1⟩ := e
  refine ⟨f, rword, ⟨fun c hsk ↦ ?_, fun l hl h17 ↦ ?_, fun hn ↦ ?_, fun hl ↦ ?_, fun hw ↦ ?_,
    fun hw ↦ ?_, fun hm ↦ ?_⟩⟩
  · have e1 := hread c
    simp only [hsk, Bool.false_eq_true, ↓reduceIte] at e1
    rw [rfp, rom, rorun, rob8, e1, hA c, rowCellsM_apply, hsk, hlanes, rfill0, rimm]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact congrArg some (rowCells_congr _ _ _ _ (fun j hj ↦ (hP j hj).symm)
      (fun i hi ↦ (hW i hi).symm) c)
  · rw [hlin l hl, hP l (by omega), (prevWordK_table prev).1 l hl]
    unfold laneK
    rw [hB l h17 hl]
    cases f.cont <;> rfl
  · rw [hW _ (by decide), hP 25 (by decide), (inputWordK_table _ _ _).2.1,
      (prevWordK_table prev).2.1, hC hn]
  · rw [rfp, rotok, ridx, htok hl]
    rfl
  · rw [rfp, roout, rfill0, rfill1]
    cases hs : f.sw with
    | none =>
      rw [writeLimbs_none hs, hw0 hs hw]
      simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
        List.getElem_cons_succ]
      rw [hO 0 (by decide), hO 1 (by decide), outputWordK_lane _ (by decide),
        outputWordK_lane _ (by decide)]
      rfl
    | some c =>
      obtain ⟨-, a, b, ha, hb, hv⟩ := hsw c hs
      have hfills : LeanVM.Prover.keccakFills f cells a b = (F.1, F.2) := by
        rw [← MemoryImage.ofLimbs_limbsAt ha, ← MemoryImage.ofLimbs_limbsAt hb]
        exact hF.symm
      obtain ⟨h1, -⟩ := streamCells_eq f cells c hs a b r.outCol r.inwCol F.1 F.2 hfills
        (fun w hw ↦ by
          rw [hv, hO w (by simp [streamWords] at hw; omega), outputWordK_streamWords _ hw])
        (fun i hi ↦ by rw [hW _ (by omega), inputWordK_fill _ _ _ hi])
      rw [writeLimbs_some hs, ha, ← h1]
  · rw [rfp, roout, rfill0, rfill1]
    cases hs : f.sw with
    | none =>
      rw [writeLimbs_none hs, hw1 hs hw]
      simp only [Vector.getElem_mk, List.getElem_toArray, List.getElem_cons_zero,
        List.getElem_cons_succ]
      by_cases ht : f.trunc = true
      · simp only [ht, ↓reduceIte, secondOutputCell]
        rw [hO 25 (by decide), outputWordK_piece]
        rfl
      · simp only [ht, Bool.false_eq_true, ↓reduceIte, secondOutputCell]
        rw [hO 2 (by decide), hO 3 (by decide), outputWordK_lane _ (by decide),
          outputWordK_lane _ (by decide)]
        rfl
    | some c =>
      obtain ⟨-, a, b, ha, hb, hv⟩ := hsw c hs
      have hfills : LeanVM.Prover.keccakFills f cells a b = (F.1, F.2) := by
        rw [← MemoryImage.ofLimbs_limbsAt ha, ← MemoryImage.ofLimbs_limbsAt hb]
        exact hF.symm
      obtain ⟨-, h2⟩ := streamCells_eq f cells c hs a b r.outCol r.inwCol F.1 F.2 hfills
        (fun w hw ↦ by
          rw [hv, hO w (by simp [streamWords] at hw; omega), outputWordK_streamWords _ hw])
        (fun i hi ↦ by rw [hW _ (by omega), inputWordK_fill _ _ _ hi])
      rw [writeLimbs_some hs, hb, ← h2]
  · rw [rfp, roout, ridx, hmore hm]
    simp [ofK, addressOfIndex, pow_succ']

end LeanVM.Arithmetization

end
