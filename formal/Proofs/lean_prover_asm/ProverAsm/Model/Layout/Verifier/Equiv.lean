module

public import ProverAsm.Model.Layout.Verifier.Tables
public import ProverAsm.Heavy
-- `heavy_decide` in development mode compiles the tables at elaboration.
public meta import ProverAsm.Model.Layout.Verifier.Tables

/-!
# The verifier's tables and words are the specification's

The prover's calls into `verifier::layout` and `verifier::keccak` (`Tables.lean`, `Words.lean`)
against `Spec/Verifier/Layout.lean`:

- `tablesRs_eq`: `layout::tables()` is `tables`, table by table: the opcode, the columns, the padding
  row (`Table.padding`) and the flushes, each form the specification's with its terms in the
  `BTreeMap`'s key order (`FormRs.ofForm`, whose value is the form's, `FormRs.evaluate_ofForm`);
  `tablesFlushesRs_eq`: the coordinates the prover's `tables::flushes` makes of them;
- `globalColumnBasesRs_eq`, `tableLogFloorsRs_eq`, `tableWidthsRs_eq`, `gpowRs_eq` and the
  separators: the constants;
- `outputWordsRs_eq`, `inputWordsRs_eq`: a step's words, for every state, and the windows, words and
  lookups they read, on every index the Rust reads.

The tables are concrete: `heavy_decide` compares them (compiled in development mode, by the
kernel at night). The words hold for every state: their windows are compared on every
word by `decide`, and the rest is the same fold.
-/

@[expose] public section

namespace ProverAsm.Model.Layout.Verifier

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Verifier

/-! ## The field constants -/

/-- `E::GEN` is `gen`. -/
theorem eGen_eq : eGen = gen := rfl

/-- **`layout::gpow` is `gpow`.** -/
theorem gpowRs_eq : gpowRs = gpow := rfl

/-- The separators `SEP_STATE`, `SEP_MEM`, `SEP_BYTECODE`, `SEP_CONSTRAINT` are `g^0` to `g^3`. -/
theorem sepStateRs_eq : sepStateRs = sepState := rfl
theorem sepMemRs_eq : sepMemRs = sepMem := rfl
theorem sepBytecodeRs_eq : sepBytecodeRs = sepBytecode := by heavy_decide
theorem sepConstraintRs_eq : sepConstraintRs = sepConstraint := by heavy_decide

/-! ## The words -/

/-- `output_word_windows` is `outputWordWindows` on each of the output words. -/
theorem outputWordWindowsRs_eq : ∀ w < keccakOutputWords, outputWordWindowsRs w = outputWordWindows w := by
  decide

/-- `input_word_windows` is `inputWordWindows` on each of the input words. -/
theorem inputWordWindowsRs_eq : ∀ v < keccakInputWords, inputWordWindowsRs v = inputWordWindows v := by
  decide

/-- `window_word` is `windowWord` on each offset it is called at: the value's limbs and the
window offsets (the Rust's loop runs past the array on any other). -/
theorem windowWordRs_eq : ∀ s ∈ [0, 8, 16] ++ windowOffsets, windowWordRs s = windowWord s := by
  decide

/-- `value_word` is `valueWord` on each run it is called at, the values' runs (the Rust's loop runs
past the array on any other). -/
theorem valueWordRs_eq : ∀ r ∈ valueWords, valueWordRs r.1 r.2.1 r.2.2 = valueWord r.1 r.2.1 r.2.2 := by
  decide

/-- The word counts and slots. -/
theorem outputWordsCountRs_eq : outputWordsCountRs = keccakOutputWords := rfl
theorem inputWordsCountRs_eq : inputWordsCountRs = keccakInputWords := by decide
theorem flagSlotRs_eq : flagSlotRs = flagSlot := by decide
theorem partBSlotRs_eq : partBSlotRs = partBSlot := by decide
theorem partASlotRs_eq : partASlotRs = partASlot := by decide

/-- `word_of` is `wordOf`. -/
theorem wordOfRs_eq : wordOfRs = wordOf := rfl

/-- A lane read `output[l]` is `Keccak.lane`. -/
private theorem getD_eq_lane (a : Vector UInt64 25) (l : Nat) : a[l]?.getD 0 = Keccak.lane a l := by
  simp [Keccak.lane, Array.getD_eq_getD_getElem?]

/-- **`output_words` is `outputWords`**, on every state. -/
theorem outputWordsRs_eq (output : Vector UInt64 25) : outputWordsRs output = outputWords output := by
  unfold outputWordsRs outputWords
  rw [outputWordsCountRs_eq]
  refine List.map_congr_left fun w hw ↦ ?_
  rw [outputWordWindowsRs_eq w (List.mem_range.mp hw), wordOfRs_eq]
  simp only [getD_eq_lane]

/-- **`input_words` is `inputWords`**, on every row. -/
theorem inputWordsRs_eq (lanes : Vector UInt64 25) (flags partB partA : UInt64) :
    inputWordsRs lanes flags partB partA = inputWords lanes flags partB partA := by
  unfold inputWordsRs inputWords
  rw [inputWordsCountRs_eq]
  refine List.map_congr_left fun v hv ↦ ?_
  rw [inputWordWindowsRs_eq v (List.mem_range.mp hv), wordOfRs_eq]
  simp only [getD_eq_lane, flagSlotRs_eq, partBSlotRs_eq, partASlotRs_eq]

/-! ## The tables

Each table's flushes, columns and padding row, compared by `heavy_decide`; the `KECCAK` table's
flushes in chunks of four tuples, each chunk a check of its own, which bounds the kernel's memory
(the whole at once passes `7.5` GB). -/

/-- Flushes are equal when their pushes and their pulls are. -/
theorem FlushesRs.ext' {a b : FlushesRs} (hpush : a.push = b.push) (hpull : a.pull = b.pull) :
    a = b := by
  cases a; cases b; simp only at hpush hpull; rw [hpush, hpull]

theorem flushesXorRs_eq : flushesArithRs opXorRs false = FlushesRs.ofFlushes (flushesArith opXor false) := by
  heavy_decide

theorem flushesMulRs_eq : flushesArithRs opMulRs true = FlushesRs.ofFlushes (flushesArith opMul true) := by
  heavy_decide

theorem flushesSetRs_eq : flushesSetRs = FlushesRs.ofFlushes flushesSet := by heavy_decide

theorem flushesDerefRs_eq : flushesDerefRs = FlushesRs.ofFlushes flushesDeref := by heavy_decide

theorem flushesJumpRs_eq : flushesJumpRs = FlushesRs.ofFlushes flushesJump := by heavy_decide

/-- Tuples `4i` to `4i + 3`. -/
def chunk {α : Type} (l : List α) (i : Nat) : List α := (l.drop (4 * i)).take 4

/-- A list is its first `k` chunks, then what follows them. -/
private theorem eq_chunks_append {α : Type} (m : List α) :
    ∀ k, m = (List.range k).flatMap (chunk m) ++ m.drop (4 * k)
  | 0 => by simp
  | k + 1 => by
    have hdrop : m.drop (4 * (k + 1)) = (m.drop (4 * k)).drop 4 := by
      rw [List.drop_drop, Nat.mul_succ]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc, chunk,
      hdrop, List.take_append_drop]
    exact eq_chunks_append m k

/-- Two lists of at most `32` elements are equal when their eight chunks are. -/
private theorem eq_of_chunks {α : Type} {l l' : List α} (hl : l.length ≤ 32) (hl' : l'.length ≤ 32)
    (h : ∀ i < 8, chunk l i = chunk l' i) : l = l' := by
  have hd : ∀ m : List α, m.length ≤ 32 → m = (List.range 8).flatMap (chunk m) := by
    intro m hm
    have := eq_chunks_append m 8
    rwa [List.drop_eq_nil_of_le (by omega), List.append_nil] at this
  rw [hd l hl, hd l' hl']
  exact List.flatMap_congr fun i hi ↦ h i (List.mem_range.mp hi)

private theorem keccakPush0 :
    chunk flushesKeccakRs.push 0 = chunk (FlushesRs.ofFlushes flushesKeccak).push 0 := by
  heavy_decide

private theorem keccakPush1 :
    chunk flushesKeccakRs.push 1 = chunk (FlushesRs.ofFlushes flushesKeccak).push 1 := by
  heavy_decide

private theorem keccakPush2 :
    chunk flushesKeccakRs.push 2 = chunk (FlushesRs.ofFlushes flushesKeccak).push 2 := by
  heavy_decide

private theorem keccakPush3 :
    chunk flushesKeccakRs.push 3 = chunk (FlushesRs.ofFlushes flushesKeccak).push 3 := by
  heavy_decide

private theorem keccakPush4 :
    chunk flushesKeccakRs.push 4 = chunk (FlushesRs.ofFlushes flushesKeccak).push 4 := by
  heavy_decide

private theorem keccakPush5 :
    chunk flushesKeccakRs.push 5 = chunk (FlushesRs.ofFlushes flushesKeccak).push 5 := by
  heavy_decide

private theorem keccakPush6 :
    chunk flushesKeccakRs.push 6 = chunk (FlushesRs.ofFlushes flushesKeccak).push 6 := by
  heavy_decide

private theorem keccakPush7 :
    chunk flushesKeccakRs.push 7 = chunk (FlushesRs.ofFlushes flushesKeccak).push 7 := by
  heavy_decide

private theorem keccakPull0 :
    chunk flushesKeccakRs.pull 0 = chunk (FlushesRs.ofFlushes flushesKeccak).pull 0 := by
  heavy_decide

private theorem keccakPull1 :
    chunk flushesKeccakRs.pull 1 = chunk (FlushesRs.ofFlushes flushesKeccak).pull 1 := by
  heavy_decide

private theorem keccakPull2 :
    chunk flushesKeccakRs.pull 2 = chunk (FlushesRs.ofFlushes flushesKeccak).pull 2 := by
  heavy_decide

private theorem keccakPull3 :
    chunk flushesKeccakRs.pull 3 = chunk (FlushesRs.ofFlushes flushesKeccak).pull 3 := by
  heavy_decide

private theorem keccakPull4 :
    chunk flushesKeccakRs.pull 4 = chunk (FlushesRs.ofFlushes flushesKeccak).pull 4 := by
  heavy_decide

private theorem keccakPull5 :
    chunk flushesKeccakRs.pull 5 = chunk (FlushesRs.ofFlushes flushesKeccak).pull 5 := by
  heavy_decide

private theorem keccakPull6 :
    chunk flushesKeccakRs.pull 6 = chunk (FlushesRs.ofFlushes flushesKeccak).pull 6 := by
  heavy_decide

private theorem keccakPull7 :
    chunk flushesKeccakRs.pull 7 = chunk (FlushesRs.ofFlushes flushesKeccak).pull 7 := by
  heavy_decide

private theorem keccakPush_length : flushesKeccakRs.push.length = 32 := by heavy_decide
private theorem keccakOfPush_length : (FlushesRs.ofFlushes flushesKeccak).push.length = 32 := by
  heavy_decide
private theorem keccakPull_length : flushesKeccakRs.pull.length = 32 := by heavy_decide
private theorem keccakOfPull_length : (FlushesRs.ofFlushes flushesKeccak).pull.length = 32 := by
  heavy_decide

theorem flushesKeccakRs_eq : flushesKeccakRs = FlushesRs.ofFlushes flushesKeccak := by
  refine FlushesRs.ext'
    (eq_of_chunks (by rw [keccakPush_length]) (by rw [keccakOfPush_length]) fun i hi ↦ ?_)
    (eq_of_chunks (by rw [keccakPull_length]) (by rw [keccakOfPull_length]) fun i hi ↦ ?_)
  · match i, hi with
    | 0, _ => exact keccakPush0
    | 1, _ => exact keccakPush1
    | 2, _ => exact keccakPush2
    | 3, _ => exact keccakPush3
    | 4, _ => exact keccakPush4
    | 5, _ => exact keccakPush5
    | 6, _ => exact keccakPush6
    | 7, _ => exact keccakPush7
  · match i, hi with
    | 0, _ => exact keccakPull0
    | 1, _ => exact keccakPull1
    | 2, _ => exact keccakPull2
    | 3, _ => exact keccakPull3
    | 4, _ => exact keccakPull4
    | 5, _ => exact keccakPull5
    | 6, _ => exact keccakPull6
    | 7, _ => exact keccakPull7

theorem keccakColumnsRs_eq : keccakColumnsRs = keccakColumns := by heavy_decide

/-- The `KECCAK` padding row: the output words of the zero state permuted, from `KECCAK_OUT`. -/
theorem keccakPaddingRs_eq :
    keccakPaddingRs = Table.padding ⟨opKeccak, keccakColumns, flushesKeccak⟩ := by
  heavy_decide

/-- The other tables' padding rows are zero. -/
theorem paddingRs_eq :
    [List.replicate arithColumnsRs.length 0, List.replicate arithColumnsRs.length 0,
      List.replicate setColumnsRs.length 0, List.replicate derefColumnsRs.length 0,
      List.replicate jumpColumnsRs.length 0] =
    [Table.padding ⟨opXor, arithColumns, flushesArith opXor false⟩,
      Table.padding ⟨opMul, arithColumns, flushesArith opMul true⟩,
      Table.padding ⟨opSet, setColumns, flushesSet⟩,
      Table.padding ⟨opDeref, derefColumns, flushesDeref⟩,
      Table.padding ⟨opJump, jumpColumns, flushesJump⟩] := by
  heavy_decide

/-- **`layout::tables()` is `tables`**: each table's opcode, columns, padding row and flushes, each
flush form the specification's with its terms in key order. -/
theorem tablesRs_eq : tablesRs = tables.map TableRs.ofTable := by
  have hpad := paddingRs_eq
  simp only [List.cons.injEq, and_true] at hpad
  obtain ⟨h0, -, h2, h3, h4⟩ := hpad
  simp only [tablesRs, tables, List.map_cons, List.map_nil, TableRs.ofTable, List.cons.injEq,
    TableRs.mk.injEq, flushesXorRs_eq, flushesMulRs_eq, flushesSetRs_eq, flushesDerefRs_eq,
    flushesJumpRs_eq, flushesKeccakRs_eq, keccakColumnsRs_eq, ← keccakPaddingRs_eq, h0, h2, h3,
    h4, and_true]
  decide

/-- `tables::flushes` on the Rust's tables: each form made a coordinate (`coordOf`, `tables::coord`)
from its terms in key order, as `Form::terms` yields them. -/
def tablesFlushesRs : List (List (List Coord) × List (List Coord)) :=
  tablesRs.map fun t ↦
    (t.flushes.push.map (·.map fun f ↦ coordOf ⟨f.terms⟩),
      t.flushes.pull.map (·.map fun f ↦ coordOf ⟨f.terms⟩))

/-- **The prover's coordinates are the specification's forms, sorted**: `tables::flushes` makes
each of `tables`' forms a coordinate from its terms in key order, whose value is the form's
(`value_coordOf_ofForm`). -/
theorem tablesFlushesRs_eq : tablesFlushesRs = tables.map fun t ↦
    (t.flushes.push.map (·.map fun f ↦ coordOf ⟨(FormRs.ofForm f).terms⟩),
      t.flushes.pull.map (·.map fun f ↦ coordOf ⟨(FormRs.ofForm f).terms⟩)) := by
  simp only [tablesFlushesRs, tablesRs_eq, List.map_map, Function.comp_def, TableRs.ofTable,
    FlushesRs.ofFlushes]

/-- `TABLE_WIDTHS` is `tableWidths`. -/
theorem tableWidthsRs_eq : tableWidthsRs = tableWidths := by
  heavy_decide

/-- **`GLOBAL_COLUMN_BASES` is `globalColumnBases`.** -/
theorem globalColumnBasesRs_eq : globalColumnBasesRs = globalColumnBases := by
  heavy_decide

/-- **`TABLE_LOG_FLOORS` is `tableLogFloors`.** -/
theorem tableLogFloorsRs_eq : tableLogFloorsRs = tableLogFloors := rfl

end ProverAsm.Model.Layout.Verifier

end
