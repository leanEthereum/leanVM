/-
  LeanVM.Facts.KeccakWords

  A `KECCAK` step word by word: the bytes that each word read and written holds in the layouts, the rows of the
  statement's two tables of byte counts.
-/

module

public import Spec.LeanIsa
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.GetD
import Batteries.Data.List.Lemmas

/-!
# The words of a `KECCAK`

The statement's layouts are numbers, the rows of `keccakInputLayouts` and `keccakOutputLayouts`, and so are the proofs'.
Every fact about a layout here is read off the tables by `decide`:

* the rows that a parameter names: `KeccakOutputLayout.asInput i`, `i < 7`, the output layout as in input layout `i`;
  `KeccakInputLayout.from2 p` and `KeccakOutputLayout.from9 p`, `p < 5`, the input layout `2 + p` and the output layout
  `9 + p`, whose word `0` holds `firstWordBytes p` bytes;
* the bytes `[a, b)` that each word holds: `KeccakInputLayout.range` and `KeccakOutputLayout.ranges`, the tables' prefix
  sums, and `stateWord`, the word of a state that holds a range;
* `flatMap_wordRun`: words laid end to end hold a string's first bytes, in order;
* a `KECCAK` step on twelve words `Fin 12 → E`: `readCells` at the offsets `keccakInputCellOffset`, their input
  `keccakInput` and the words written `keccakWritten`, the statement's `stateOfWords` and `wordsOfBytes` at a layout's
  sizes. `executeWith_keccak_iff` states when the step succeeds.
-/

namespace LeanVM.Semantics

open LeanVM.Parameters LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## The rows that a parameter names -/

/-- The bytes that output layouts `8` to `13` write. -/
def keccakValueBytes : Nat := 20

/-- The number of bytes that word `0` holds in input layout `2 + p` and in output layout `9 + p`. -/
def firstWordBytes (p : Fin 5) : Nat := 2 + 4 * p.val

/-- Input layout `2 + p`. -/
def KeccakInputLayout.from2 (p : Fin 5) : KeccakInputLayout := ⟨2 + p.val, by omega⟩

/-- The output layout as in input layout `i < 7`: the words written are those read in `i`. Input layout `7`, which only
starts a hash, has none. -/
def KeccakOutputLayout.asInput (i : KeccakInputLayout) : KeccakOutputLayout := ⟨i.val, by omega⟩

/-- Output layout `9 + p`. -/
def KeccakOutputLayout.from9 (p : Fin 5) : KeccakOutputLayout := ⟨9 + p.val, by omega⟩

/-- Every input layout, in the order of the table. -/
def KeccakInputLayout.all : List KeccakInputLayout := List.finRange 8

/-- Every output layout, in the order of the table. -/
def KeccakOutputLayout.all : List KeccakOutputLayout := List.finRange 14

/-! ## The bytes of each word -/

/-- The bytes `[a, b)` that word `c < 12` of a state holds in an input layout. -/
def KeccakInputLayout.range (l : KeccakInputLayout) (c : Nat) : Nat × Nat := wordRun l.sizes c

/-- The bytes `[a, b)` of the output state that each word written holds, from `[o_out]` on. -/
def KeccakOutputLayout.ranges (w : KeccakOutputLayout) : List (Nat × Nat) :=
  (List.range w.sizes.length).map (wordRun w.sizes)

theorem KeccakInputLayout.range_0 : ∀ c < 9, KeccakInputLayout.range 0 c = (16 * c, min (16 * c + 16) 136) := by decide

theorem KeccakInputLayout.range_1 : ∀ c < 9, KeccakInputLayout.range 1 c = (16 * c - 8, 16 * c + 8) := by decide

/-- Words `9` to `11`, three lanes each but the last, two, the same in every input layout. -/
theorem KeccakInputLayout.range_last (l : KeccakInputLayout) :
    ∀ c < 12, 9 ≤ c → l.range c = (24 * c - 80, min (24 * c - 56) 200) := by
  revert l; decide

/-- **The bounds of a word's range**: at most `24` bytes of the state, the first `136` for words `0` to `8`. -/
theorem KeccakInputLayout.range_le (l : KeccakInputLayout) : ∀ c < 12, (l.range c).1 ≤ (l.range c).2 ∧
    (l.range c).2 ≤ (l.range c).1 + 24 ∧ (l.range c).2 ≤ 200 ∧ (c < 9 → (l.range c).2 ≤ 136) := by
  revert l; decide

/-- The number of bytes that word `c` of a state holds in an input layout. -/
def KeccakInputLayout.size (l : KeccakInputLayout) (c : Nat) : Nat := (l.range c).2 - (l.range c).1

theorem KeccakInputLayout.sizes_eq (l : KeccakInputLayout) :
    l.sizes = (List.finRange 12).map fun c : Fin 12 ↦ l.size c := by
  revert l; decide

/-- Words `0` to `8` hold the state's first `136` bytes, the twelve words its `200`. -/
theorem KeccakInputLayout.sum_sizes (l : KeccakInputLayout) :
    (l.sizes.take 9).sum = 136 ∧ (l.sizes.take 12).sum = 200 := by
  revert l; decide

/-- **Words laid end to end hold a string's first bytes**, in order: the runs of the first `n` words. -/
theorem flatMap_wordRun {α : Type} (sizes : List Nat) (bs : List α) (n : Nat) :
    ((List.range n).flatMap fun k ↦ (bs.take (wordRun sizes k).2).drop (wordRun sizes k).1) =
      bs.take (sizes.take n).sum := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (sizes.take n).sum ≤ (sizes.take (n + 1)).sum := by simp [List.take_add_one]
    have e : bs.take (sizes.take n).sum = (bs.take (sizes.take (n + 1)).sum).take (sizes.take n).sum := by
      rw [List.take_take, Nat.min_eq_left h]
    rw [List.range_succ, List.flatMap_append, ih, List.flatMap_cons, List.flatMap_nil, List.append_nil, wordRun, e,
      List.take_append_drop]

theorem KeccakOutputLayout.ranges_asInput {l : KeccakInputLayout} (hl : l.val < 7) :
    (KeccakOutputLayout.asInput l).ranges = (List.range 12).map l.range := by
  revert l; decide

theorem KeccakOutputLayout.ranges_from9 (p : Fin 5) :
    (KeccakOutputLayout.from9 p).ranges = [(0, firstWordBytes p), (firstWordBytes p, keccakValueBytes)] := by
  revert p; decide

/-- The number of words an output layout has. -/
def KeccakOutputLayout.words (w : KeccakOutputLayout) : Nat := w.sizes.length

theorem KeccakOutputLayout.words_asInput {l : KeccakInputLayout} (hl : l.val < 7) :
    (KeccakOutputLayout.asInput l).words = 12 := by
  revert l; decide

@[simp] theorem KeccakOutputLayout.words_0 : KeccakOutputLayout.words 0 = 12 := by decide

@[simp] theorem KeccakOutputLayout.words_1 : KeccakOutputLayout.words 1 = 12 := by decide

@[simp] theorem KeccakOutputLayout.words_7 : KeccakOutputLayout.words 7 = 2 := by decide

@[simp] theorem KeccakOutputLayout.words_8 : KeccakOutputLayout.words 8 = 1 := by decide

@[simp] theorem KeccakOutputLayout.words_from9 (p : Fin 5) : (KeccakOutputLayout.from9 p).words = 2 := by
  revert p; decide

theorem KeccakOutputLayout.words_le (w : KeccakOutputLayout) : w.words ≤ 12 := by revert w; decide

theorem KeccakOutputLayout.length_ranges (w : KeccakOutputLayout) : w.ranges.length = w.words := by
  simp [KeccakOutputLayout.ranges, KeccakOutputLayout.words]

/-! ## The step, on twelve words -/

/-- A state's bytes, lane by lane. -/
theorem stateBytes_eq_flatMap_lane (S : KeccakState) :
    stateBytes S = (List.range 25).flatMap fun l ↦ wordBytes (Keccak.lane S l) := by
  have h : S.toList = (List.range 25).map (Keccak.lane S) :=
    List.ext_getElem (by simp) fun l _ h2 ↦ by
      have hl : l < 25 := by simpa using h2
      simp [Keccak.lane, Array.getD_eq_getD_getElem?, hl]
  rw [stateBytes, h, List.flatMap_map]

/-- The word that holds `[a, b)` of `bytes`, at most `24` bytes. -/
def wordOfBytes (bytes : List UInt8) (a b : Nat) : E := E.ofBytes ((bytes.take b).drop a)

/-- **Word `c < 12` of a state** in the input layout `l`. -/
def stateWord (l : KeccakInputLayout) (S : KeccakState) (c : Nat) : E :=
  wordOfBytes (stateBytes S) (l.range c).1 (l.range c).2

/-- **`wordsOfBytes`, word by word**: word `k` holds the bytes that `wordRun` gives. -/
theorem wordsOfBytes_eq_map (sizes : List Nat) (bytes : List UInt8) : wordsOfBytes sizes bytes =
    (List.range sizes.length).map fun k ↦ wordOfBytes bytes (wordRun sizes k).1 (wordRun sizes k).2 := by
  induction sizes generalizing bytes with
  | nil => rfl
  | cons size sizes ih =>
    rw [wordsOfBytes, ih, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg₂ List.cons (by simp [wordOfBytes, wordRun]) (List.map_congr_left fun k _ ↦ ?_)
    simp only [wordOfBytes, wordRun, Function.comp_apply, List.take_succ_cons, List.sum_cons, List.take_drop,
      List.drop_drop]

/-- **The words a `KECCAK` writes** of its output state in an output layout, from `[o_out]` on. -/
def keccakWritten (j : KeccakOutputLayout) (output : KeccakState) : List E :=
  wordsOfBytes j.sizes (stateBytes output)

theorem wordsOfBytes_sizes (j : KeccakOutputLayout) (output : KeccakState) :
    wordsOfBytes j.sizes (stateBytes output) = keccakWritten j output := rfl

/-- The word written `k` holds the bytes `j.ranges[k]` of the output. -/
theorem keccakWritten_eq_map (j : KeccakOutputLayout) (output : KeccakState) :
    keccakWritten j output = j.ranges.map fun r ↦ wordOfBytes (stateBytes output) r.1 r.2 := by
  rw [keccakWritten, wordsOfBytes_eq_map, KeccakOutputLayout.ranges, List.map_map]
  rfl

theorem length_keccakWritten (j : KeccakOutputLayout) (output : KeccakState) :
    (keccakWritten j output).length = j.words := by
  rw [keccakWritten_eq_map, List.length_map, j.length_ranges]

/-- The offset of read word `c`: `o_c` for `c < 9`, then `g^(c - 9) · o_9`. -/
def keccakInputCellOffset (os : Vector K 9) (o9 : K) (c : Fin 12) : K :=
  if h : c.val < 9 then os[c.val] else g ^ (c.val - 9) * o9

theorem keccakReadOffsets_eq (os : Vector K 9) (o9 : K) :
    keccakReadOffsets os o9 = (List.finRange 12).map (keccakInputCellOffset os o9) := by
  refine List.ext_getElem (by simp [keccakReadOffsets]) fun c h _ ↦ ?_
  have hc : c < 12 := by simpa [keccakReadOffsets] using h
  by_cases h9 : c < 9
  · simp [keccakReadOffsets, keccakInputCellOffset, h9]
  · simp [keccakReadOffsets, keccakInputCellOffset, List.getElem_append, h9]

/-- Read the twelve words at the frame-relative offsets `offset c`; `none` if a read fails. -/
def readCells (read : K → Option E) (fp : K) (offset : Fin 12 → K) : Option (Fin 12 → E) :=
  (List.finRange 12).foldr (fun c acc ↦ do
    let v ← read (fp * offset c)
    let rest ← acc
    pure fun c' ↦ if c' = c then v else rest c') (some fun _ ↦ 0)

/-- `readCells`' fold over a list of cells reads each cell of the list; every cell off the list is
zero. -/
private theorem readCellsFold_eq_some_iff {n : Nat} (read : K → Option E) (fp : K) (offset : Fin n → K)
    (l : List (Fin n)) (f : Fin n → E) :
    l.foldr (fun (c : Fin n) (acc : Option (Fin n → E)) ↦ do
        let v ← read (fp * offset c)
        let rest ← acc
        pure fun c' ↦ if c' = c then v else rest c') (some fun _ ↦ 0) = some f ↔
      (∀ c ∈ l, read (fp * offset c) = some (f c)) ∧ ∀ c ∉ l, f c = 0 := by
  induction l generalizing f with
  | nil =>
    simp only [List.foldr_nil, Option.some.injEq, List.not_mem_nil, false_imp_iff, implies_true,
      not_false_eq_true, forall_const, true_and]
    exact ⟨fun h c ↦ by rw [← h], fun h ↦ funext fun c ↦ (h c).symm⟩
  | cons c l ih =>
    simp only [List.foldr_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff,
      Option.some.injEq, List.mem_cons, forall_eq_or_imp, not_or, and_imp]
    constructor
    · rintro ⟨v, hv, rest, hrest, rfl⟩
      obtain ⟨hl, hz⟩ := (ih rest).mp hrest
      refine ⟨⟨by simpa using hv, fun c' hc' ↦ ?_⟩, fun c' hne hc' ↦ ?_⟩
      · by_cases h : c' = c
        · subst h; simpa using hv
        · simpa [h] using hl c' hc'
      · simp [hne, hz c' hc']
    · rintro ⟨⟨hc, hl⟩, hz⟩
      refine ⟨f c, hc, fun c' ↦ if c' ∈ l then f c' else 0, (ih _).mpr ⟨fun c' hc' ↦ ?_,
        fun c' hc' ↦ by simp [hc']⟩, funext fun c' ↦ ?_⟩
      · simpa [hc'] using hl c' hc'
      · by_cases h : c' = c
        · subst h; simp
        · by_cases hm : c' ∈ l
          · simp [h, hm]
          · simp [h, hm, hz c' h hm]

/-- **Reading the twelve words** succeeds with `f` exactly when each word reads its value. -/
theorem readCells_eq_some_iff (read : K → Option E) (fp : K) (offset : Fin 12 → K) (f : Fin 12 → E) :
    readCells read fp offset = some f ↔ ∀ c, read (fp * offset c) = some (f c) := by
  unfold readCells
  exact (readCellsFold_eq_some_iff read fp offset _ f).trans (by simp)

/-- **The words that the statement's step reads** are `readCells`'s. -/
theorem mapM_keccakReadOffsets (read : K → Option E) (fp : K) (os : Vector K 9) (o9 : K) :
    ((keccakReadOffsets os o9).mapM fun o ↦ read (fp * o)) =
      (readCells read fp (keccakInputCellOffset os o9)).map List.ofFn := by
  refine Option.ext fun words ↦ ?_
  rw [keccakReadOffsets_eq, List.mapM_map, List.mapM_eq_some_iff_forall₂, List.forall₂_iff_get, Option.map_eq_some_iff]
  simp only [readCells_eq_some_iff, List.length_finRange]
  constructor
  · rintro ⟨hl, h⟩
    exact ⟨fun c ↦ words[c.val]'(hl ▸ c.isLt), fun c ↦ by simpa using h c.val c.isLt (hl ▸ c.isLt),
      List.ext_getElem (by simpa using hl) fun _ _ _ ↦ by rw [List.getElem_ofFn]⟩
  · rintro ⟨cells, hc, rfl⟩
    exact ⟨by simp, fun c h _ ↦ by simpa [-List.ofFn_succ] using hc ⟨c, h⟩⟩

/-- **The input state of a `KECCAK`** in the input layout `i`: the state that the twelve words `cells` hold, laid end
to end; `none` if a byte of a word past those it holds is not zero. -/
def keccakInput (i : KeccakInputLayout) (cells : Fin 12 → E) : Option KeccakState :=
  stateOfWords i.sizes (List.ofFn cells)

theorem stateOfWords_ofFn (i : KeccakInputLayout) (cells : Fin 12 → E) :
    stateOfWords i.sizes (List.ofFn cells) = keccakInput i cells := rfl

/-- `keccakInput`, word by word. -/
theorem keccakInput_eq (i : KeccakInputLayout) (cells : Fin 12 → E) : keccakInput i cells =
    if ∀ c, ((cells c).toBytes.drop (i.size c)).all (· == 0) = true then
      some (Vector.ofFn fun l ↦
        littleEndianLane ((List.finRange 12).flatMap fun c ↦ (cells c).toBytes.take (i.size c)) l)
    else none := by
  have h : ((List.ofFn cells).map E.toBytes).zip i.sizes =
      (List.finRange 12).map fun c : Fin 12 ↦ ((cells c).toBytes, i.size c) := by
    rw [i.sizes_eq, List.ofFn_eq_map, List.map_map, List.zip_map']
    rfl
  simp only [keccakInput, stateOfWords, h, List.forall_mem_map, List.flatMap_map, List.mem_finRange, true_imp_iff]
  unfold guard
  split <;> rfl

/-- The state that a list of twelve words holds. -/
theorem stateOfWords_getD (i : KeccakInputLayout) {words : List E} (h : words.length = 12) :
    stateOfWords i.sizes words = keccakInput i fun c ↦ words.getD c.val 0 := by
  refine congrArg (stateOfWords _) (List.ext_getElem (by simp [h]) fun c h1 h2 ↦ ?_)
  rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h1]

/-- **A `KECCAK` step**, on the twelve words read. -/
theorem executeWith_keccak (read : K → Option E) (r : Registers K) (os : Vector K 9) (o9 oout : K)
    (f : KeccakFlags) : executeWith read r (.keccak os o9 oout f) = (do
      let cells ← readCells read r.fp (keccakInputCellOffset os o9)
      let input ← keccakInput f.input cells
      let written := keccakWritten f.output (keccakF1600 input)
      guard (∀ k : Fin 12, k.val < written.length →
        read (r.fp * (g ^ k.val * oout)) = some (written.getD k.val 0))
      pure r.next) := by
  have hw : ∀ output, (∀ word ∈ (keccakWritten f.output output).zipIdx,
      read (r.fp * (g ^ word.2 * oout)) = some word.1) ↔
      ∀ k : Fin 12, k.val < (keccakWritten f.output output).length →
        read (r.fp * (g ^ k.val * oout)) = some ((keccakWritten f.output output).getD k.val 0) := by
    intro output
    have h12 : (keccakWritten f.output output).length ≤ 12 := by
      rw [length_keccakWritten]
      exact f.output.words_le
    constructor
    · intro h k hk
      rw [List.getD_eq_getElem _ _ hk]
      exact h (_, k.val) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hk))
    · rintro h ⟨w, k⟩ hk
      have hk := List.mem_zipIdx_iff_getElem?.mp hk
      obtain ⟨hl, rfl⟩ : ∃ hl : k < _, (keccakWritten f.output output)[k] = w := List.getElem?_eq_some_iff.mp hk
      have := h ⟨k, by omega⟩ hl
      rwa [List.getD_eq_getElem _ _ hl] at this
  simp only [executeWith, mapM_keccakReadOffsets, wordsOfBytes_sizes, hw]
  cases readCells read r.fp (keccakInputCellOffset os o9) <;> rfl

/-- **When a `KECCAK` steps**: the twelve words it reads hold an input, and the words of its output layout are the
output's. -/
theorem executeWith_keccak_iff {read : K → Option E} {r r' : Registers K} {os : Vector K 9} {o9 oout : K}
    {f : KeccakFlags} : executeWith read r (.keccak os o9 oout f) = some r' ↔
      ∃ cells input, (∀ c, read (r.fp * keccakInputCellOffset os o9 c) = some (cells c)) ∧
        keccakInput f.input cells = some input ∧
        (∀ k < f.output.words, read (r.fp * (g ^ k * oout)) =
          some ((keccakWritten f.output (keccakF1600 input)).getD k 0)) ∧ r' = r.next := by
  have hg {p : Prop} [Decidable p] {u : Unit} : (guard p : Option Unit) = some u ↔ p := by
    unfold guard
    split <;> simp_all
  simp only [executeWith_keccak, Option.bind_eq_bind, Option.bind_eq_some_iff, readCells_eq_some_iff, hg,
    length_keccakWritten, Option.pure_def, Option.some.injEq]
  constructor
  · rintro ⟨cells, hc, input, hi, _, hw, rfl⟩
    exact ⟨cells, input, hc, hi, fun k hk ↦ hw ⟨k, hk.trans_le f.output.words_le⟩ hk, rfl⟩
  · rintro ⟨cells, input, hc, hi, hw, rfl⟩
    exact ⟨cells, hc, input, hi, (), fun k hk ↦ hw k hk, rfl⟩

end

end LeanVM.Semantics
