/-
  LeanVM.Facts.KeccakWords

  The names that the proofs and the guest give to the layouts and the write modes of a `KECCAK`, the rows of the
  statement's two tables of byte counts, and what a `KECCAK` step reads and writes word by word.
-/

module

public import Spec.LeanIsa
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD

/-!
# The words of a `KECCAK`

The statement names a layout by its row in `keccakLayouts` and a write mode by its row in `keccakWrites`. Here:

* the rows' names, `KeccakLayout.even`, `.odd`, `.head`, `.packed p` and `KeccakWrite.state l`, `.two`, `.value`,
  `.cut p`, which `cases` splits into (`KeccakLayout.byName`, `KeccakWrite.byName`);
* the bytes `[a, b)` that each word holds: `KeccakLayout.range` and `KeccakWrite.ranges`, the tables' prefix sums, with
  their closed forms (`range_even`, `range_odd`, `range_capacity`, `ranges_state`, …), their bounds
  (`KeccakLayout.range_le`), and `stateWord`, the word of a state that holds a range;
* `flatMap_wordRun`: words laid end to end hold a string's first bytes, in order;
* a `KECCAK` step on thirteen words `Fin 13 → E`: `readCells` at the offsets `keccakInputCellOffset`, their input
  `keccakInput`, the words written `keccakWritten`. `executeWith_keccak` states the step with them, and the other
  definitions of the statement that run a `KECCAK` go through `mapM_keccakReadOffsets`, `stateOfWords_ofFn` and
  `wordsOfBytes_sizes`.
-/

namespace LeanVM.Semantics

open LeanVM.Parameters LeanVM.Protocol.KeccakHash

@[expose] public section

/-! ## The rows' names -/

/-- The bytes of a value: an output's first `20`. -/
def keccakValueBytes : Nat := 20

/-- The number of bytes that word `0` holds, `s` in the layout packed `s` and `t` under the write mode cut `t`. -/
def packOffset (p : Fin 5) : Nat := 2 + 4 * p.val

@[match_pattern] def KeccakLayout.even : KeccakLayout := 0
@[match_pattern] def KeccakLayout.odd : KeccakLayout := 1
@[match_pattern] def KeccakLayout.head : KeccakLayout := 2
/-- Packed `s`, `s = packOffset p`. -/
def KeccakLayout.packed (p : Fin 5) : KeccakLayout := ⟨3 + p.val, by omega⟩

/-- The layouts that a state is written in: all of them. -/
abbrev KeccakOutLayout : Type := KeccakLayout

@[match_pattern] abbrev KeccakOutLayout.even : KeccakOutLayout := KeccakLayout.even
@[match_pattern] abbrev KeccakOutLayout.odd : KeccakOutLayout := KeccakLayout.odd
@[match_pattern] abbrev KeccakOutLayout.head : KeccakOutLayout := KeccakLayout.head
abbrev KeccakOutLayout.packed (p : Fin 5) : KeccakOutLayout := KeccakLayout.packed p

def KeccakOutLayout.layout (out : KeccakOutLayout) : KeccakLayout := out

/-- The whole state, in the layout `out`. -/
def KeccakWrite.state (out : KeccakOutLayout) : KeccakWrite := ⟨out.val, by omega⟩
/-- The first `32` bytes, in two words. -/
@[match_pattern] def KeccakWrite.two : KeccakWrite := 8
/-- The first `20` bytes, in one word. -/
@[match_pattern] def KeccakWrite.value : KeccakWrite := 9
/-- The first `20` bytes, cut at byte `packOffset p` into two words. -/
def KeccakWrite.cut (p : Fin 5) : KeccakWrite := ⟨10 + p.val, by omega⟩

/-- `cases` on a layout, by the rows' names. -/
@[elab_as_elim, cases_eliminator] theorem KeccakLayout.byName {motive : KeccakLayout → Prop} (even : motive .even)
    (odd : motive .odd) (head : motive .head) (packed : ∀ p, motive (.packed p)) : ∀ l, motive l
  | 0 => even
  | 1 => odd
  | 2 => head
  | 3 => packed 0
  | 4 => packed 1
  | 5 => packed 2
  | 6 => packed 3
  | 7 => packed 4

/-- `cases` on a write mode, by the rows' names. -/
@[elab_as_elim, cases_eliminator] theorem KeccakWrite.byName {motive : KeccakWrite → Prop}
    (state : ∀ out, motive (.state out)) (two : motive .two) (value : motive .value) (cut : ∀ p, motive (.cut p)) :
    ∀ w, motive w
  | 0 => state .even
  | 1 => state .odd
  | 2 => state .head
  | 3 => state (.packed 0)
  | 4 => state (.packed 1)
  | 5 => state (.packed 2)
  | 6 => state (.packed 3)
  | 7 => state (.packed 4)
  | 8 => two
  | 9 => value
  | 10 => cut 0
  | 11 => cut 1
  | 12 => cut 2
  | 13 => cut 3
  | 14 => cut 4

/-- Every layout, in the order of the table. -/
def KeccakLayout.all : List KeccakLayout := List.finRange 8

/-- Every write mode, in the order of the table. -/
def KeccakWrite.all : List KeccakWrite := List.finRange 15

/-! ## The bytes of each word -/

/-- The bytes `[a, b)` that word `c < 13` of a state holds in a layout. -/
def KeccakLayout.range (l : KeccakLayout) (c : Nat) : Nat × Nat := wordRun l.sizes c

/-- The bytes `[a, b)` of the output state that each word written holds, from `[o_out]` on. -/
def KeccakWrite.ranges (w : KeccakWrite) : List (Nat × Nat) := (List.range w.sizes.length).map (wordRun w.sizes)

theorem KeccakLayout.range_even : ∀ c < 9, KeccakLayout.range .even c = (16 * c, min (16 * c + 16) 136) := by decide

theorem KeccakLayout.range_odd : ∀ c < 9, KeccakLayout.range .odd c = (16 * c - 8, 16 * c + 8) := by decide

/-- Capacity word `c - 9`, in every layout. -/
theorem KeccakLayout.range_capacity (l : KeccakLayout) : ∀ c < 13, 9 ≤ c → l.range c = (16 * c - 8, 16 * c + 8) := by
  revert l; decide

/-- **The bounds of a word's range**: at most `20` bytes of the state, a message word's in the rate. -/
theorem KeccakLayout.range_le (l : KeccakLayout) : ∀ c < 13, (l.range c).1 ≤ (l.range c).2 ∧
    (l.range c).2 ≤ (l.range c).1 + 20 ∧ (l.range c).2 ≤ 200 ∧ (c < 9 → (l.range c).2 ≤ 136) := by
  revert l; decide

/-- The number of bytes that word `c` of a state holds in a layout. -/
def KeccakLayout.size (l : KeccakLayout) (c : Nat) : Nat := (l.range c).2 - (l.range c).1

theorem KeccakLayout.sizes_eq (l : KeccakLayout) : l.sizes = (List.finRange 13).map fun c : Fin 13 ↦ l.size c := by
  revert l; decide

/-- The nine message words hold the `136` bytes of the rate, the thirteen words the state's `200`. -/
theorem KeccakLayout.sum_sizes (l : KeccakLayout) : (l.sizes.take 9).sum = 136 ∧ (l.sizes.take 13).sum = 200 := by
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

theorem KeccakWrite.ranges_state (out : KeccakOutLayout) :
    (KeccakWrite.state out).ranges = (List.range 13).map out.layout.range := by
  revert out; decide

theorem KeccakWrite.ranges_two : KeccakWrite.two.ranges = [(0, 16), (16, 32)] := by decide

theorem KeccakWrite.ranges_value : KeccakWrite.value.ranges = [(0, keccakValueBytes)] := by decide

theorem KeccakWrite.ranges_cut (p : Fin 5) :
    (KeccakWrite.cut p).ranges = [(0, packOffset p), (packOffset p, keccakValueBytes)] := by
  revert p; decide

/-- The number of words a write mode writes from `[o_out]` on. -/
def KeccakWrite.words (w : KeccakWrite) : Nat := w.sizes.length

@[simp] theorem KeccakWrite.words_state (out : KeccakOutLayout) : (KeccakWrite.state out).words = 13 := by
  revert out; decide

@[simp] theorem KeccakWrite.words_two : KeccakWrite.two.words = 2 := by decide

@[simp] theorem KeccakWrite.words_value : KeccakWrite.value.words = 1 := by decide

@[simp] theorem KeccakWrite.words_cut (p : Fin 5) : (KeccakWrite.cut p).words = 2 := by revert p; decide

theorem KeccakWrite.words_le (w : KeccakWrite) : w.words ≤ 13 := by revert w; decide

theorem KeccakWrite.length_ranges (w : KeccakWrite) : w.ranges.length = w.words := by
  simp [KeccakWrite.ranges, KeccakWrite.words]

/-! ## The step, on thirteen words -/

/-- The word that holds `[a, b)` of `bytes`, at most `24` bytes. -/
def wordOfBytes (bytes : List UInt8) (a b : Nat) : E := E.ofBytes ((bytes.take b).drop a)

/-- **Word `c < 13` of a state**, its rate in the layout `l`. -/
def stateWord (l : KeccakLayout) (S : KeccakState) (c : Nat) : E :=
  wordOfBytes (stateBytes S) (l.range c).1 (l.range c).2

/-- **The words a `KECCAK` writes** of its output state under a write mode, from `[o_out]` on. -/
def keccakWritten (write : KeccakWrite) (output : KeccakState) : List E :=
  write.ranges.map fun (a, b) ↦ wordOfBytes (stateBytes output) a b

theorem length_keccakWritten (write : KeccakWrite) (output : KeccakState) :
    (keccakWritten write output).length = write.words := by
  rw [keccakWritten, List.length_map, write.length_ranges]

theorem wordsOfBytes_sizes (write : KeccakWrite) (output : KeccakState) :
    wordsOfBytes write.sizes (stateBytes output) = keccakWritten write output := by
  rw [keccakWritten, KeccakWrite.ranges, List.map_map]
  rfl

/-- The offset of read word `c`: `o_c` for the message word `c < 9`, then `g^k · o_cap` for the capacity word
`k = c − 9`. -/
def keccakInputCellOffset (om : Vector K 9) (ocap : K) (c : Fin 13) : K :=
  if h : c.val < 9 then om[c.val] else g ^ (c.val - 9) * ocap

theorem keccakReadOffsets_eq (om : Vector K 9) (ocap : K) :
    keccakReadOffsets om ocap = (List.finRange 13).map (keccakInputCellOffset om ocap) := by
  refine List.ext_getElem (by simp [keccakReadOffsets]) fun c h _ ↦ ?_
  have hc : c < 13 := by simpa [keccakReadOffsets] using h
  by_cases h9 : c < 9
  · simp [keccakReadOffsets, keccakInputCellOffset, h9]
  · simp [keccakReadOffsets, keccakInputCellOffset, List.getElem_append, h9]

/-- Read the thirteen words at the frame-relative offsets `offset c`; `none` if a read fails. -/
def readCells (read : K → Option E) (fp : K) (offset : Fin 13 → K) : Option (Fin 13 → E) :=
  (List.finRange 13).foldr (fun c acc ↦ do
    let v ← read (fp * offset c)
    let rest ← acc
    pure fun c' ↦ if c' = c then v else rest c') (some fun _ ↦ 0)

/-- **The words that the statement's step reads** are `readCells`'s. -/
theorem mapM_keccakReadOffsets (read : K → Option E) (fp : K) (om : Vector K 9) (ocap : K) :
    ((keccakReadOffsets om ocap).mapM fun o ↦ read (fp * o)) =
      (readCells read fp (keccakInputCellOffset om ocap)).map List.ofFn := by
  have key : ∀ l : List (Fin 13), l.Nodup →
      (l.mapM fun c ↦ read (fp * keccakInputCellOffset om ocap c)) =
        (l.foldr (fun c acc ↦ do
          let v ← read (fp * keccakInputCellOffset om ocap c)
          let rest ← acc
          pure fun c' ↦ if c' = c then v else rest c') (some fun _ : Fin 13 ↦ (0 : E))).map (l.map ·) := by
    intro l
    induction l with
    | nil => intro; rfl
    | cons c l ih =>
      intro h
      obtain ⟨hc, hl⟩ := List.nodup_cons.mp h
      rw [List.mapM_cons, List.foldr_cons, ih hl]
      cases read (fp * keccakInputCellOffset om ocap c) with
      | none => rfl
      | some v =>
        cases List.foldr _ _ l with
        | none => rfl
        | some rest =>
          simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.map_cons, ite_true,
            Option.some.injEq, List.cons.injEq, true_and]
          exact List.map_congr_left fun c' h' ↦ (ite_eq_right fun e : c' = c ↦ hc (e ▸ h')).symm
  rw [keccakReadOffsets_eq, List.mapM_map]
  refine (key _ (List.nodup_finRange 13)).trans ?_
  exact congrArg (Option.map · _) (funext fun _ ↦ List.ofFn_eq_map.symm)

/-- **The input state of a `KECCAK`** that reads its message in the layout `read`: the state that the thirteen words
`cells` hold, its bytes the first `b − a` of each word, one word after the other; `none` if another byte of a word is
not zero. -/
def keccakInput (read : KeccakLayout) (cells : Fin 13 → E) : Option KeccakState := do
  let size := fun (c : Fin 13) ↦ (read.range c).2 - (read.range c).1
  guard (∀ c, ((cells c).toBytes.drop (size c)).all (· == 0) = true)
  let bytes := (List.finRange 13).flatMap fun c ↦ (cells c).toBytes.take (size c)
  pure (Vector.ofFn fun l ↦ littleEndianLane bytes l)

theorem stateOfWords_ofFn (read : KeccakLayout) (cells : Fin 13 → E) :
    stateOfWords read.sizes (List.ofFn cells) = keccakInput read cells := by
  have h : ((List.ofFn cells).map E.toBytes).zip read.sizes =
      (List.finRange 13).map fun c : Fin 13 ↦ ((cells c).toBytes, (read.range c).2 - (read.range c).1) := by
    rw [read.sizes_eq, List.ofFn_eq_map, List.map_map, List.zip_map']
    rfl
  simp only [stateOfWords, keccakInput, h, List.forall_mem_map, List.flatMap_map, List.mem_finRange, true_imp_iff]

/-- `stateOfWords_ofFn`, on a list of thirteen words. -/
theorem stateOfWords_getD (read : KeccakLayout) {words : List E} (h : words.length = 13) :
    stateOfWords read.sizes words = keccakInput read fun c ↦ words.getD c.val 0 := by
  rw [← stateOfWords_ofFn]
  refine congrArg _ (List.ext_getElem (by simp [h]) fun c h1 h2 ↦ ?_)
  rw [List.getElem_ofFn, List.getD_eq_getElem _ _ h1]

/-- **A `KECCAK` step**, on the thirteen words read. -/
theorem executeWith_keccak (read : K → Option E) (r : Registers K) (om : Vector K 9) (ocap oout : K)
    (f : KeccakFlags) : executeWith read r (.keccak om ocap oout f) = (do
      let cells ← readCells read r.fp (keccakInputCellOffset om ocap)
      let input ← keccakInput f.read cells
      let written := keccakWritten f.write (keccakF1600 input)
      guard (∀ k : Fin 13, k.val < written.length →
        read (r.fp * (g ^ k.val * oout)) = some (written.getD k.val 0))
      pure r.next) := by
  have hw : ∀ output, (∀ word ∈ (keccakWritten f.write output).zipIdx,
      read (r.fp * (g ^ word.2 * oout)) = some word.1) ↔
      ∀ k : Fin 13, k.val < (keccakWritten f.write output).length →
        read (r.fp * (g ^ k.val * oout)) = some ((keccakWritten f.write output).getD k.val 0) := by
    intro output
    have h13 : (keccakWritten f.write output).length ≤ 13 := by
      rw [length_keccakWritten]
      exact f.write.words_le
    constructor
    · intro h k hk
      rw [List.getD_eq_getElem _ _ hk]
      exact h (_, k.val) (List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hk))
    · rintro h ⟨w, k⟩ hk
      have hk := List.mem_zipIdx_iff_getElem?.mp hk
      obtain ⟨hl, rfl⟩ : ∃ hl : k < _, (keccakWritten f.write output)[k] = w := List.getElem?_eq_some_iff.mp hk
      have := h ⟨k, by omega⟩ hl
      rwa [List.getD_eq_getElem _ _ hl] at this
  simp only [executeWith, mapM_keccakReadOffsets, wordsOfBytes_sizes, hw]
  cases readCells read r.fp (keccakInputCellOffset om ocap) with
  | none => rfl
  | some cells => simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, stateOfWords_ofFn]

end

end LeanVM.Semantics
