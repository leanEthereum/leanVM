module

public import ProverAsm.Bus.X64.LayoutOf.Tail.Callees
public import ProverAsm.Bus.X64.LayoutTables.Heap
import ProverAsm.Heavy

/-!
# `layout_of` from directive 305 on: its values in memory

- `TableE`, `PairE`: a `Table`, and the pushes and pulls of a table as tuples of coordinates;
- `arrAt_get`: an element of an array; `tables_buf`: the buffer of `tables()`' result;
- `rows_from`: what `from_iter` reads, from the header's three words;
- `word_of`: a word read back as a ghost.
-/

namespace ProverAsm.Bus.X64.LayoutOf.Tail

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Model.Layout
open ProverAsm.Statement.Commit (off UsizeAt)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Bus.X64.LayoutTables (FormssAt FormssShape FormsShape TableAt TableShape TablesAt TablesShape Buf
  VecHdrAt FlushesAt)
open ProverAsm.Bus.X64.LayoutOf.Body (Blk Same inRegions_append off_off)
open ProverAsm.Bus.X64.LayoutOf.Fn
open ProverAsm.Model.Layout.Verifier (FormRs TableRs tablesRs)

@[expose] public section

/-- A `Table` with its heap blocks. -/
def TableE : Elem TableRs := fun d a t hb ↦ ∃ s, TableAt d a t s ∧ s.blocks = hb

/-- A list of tuples. -/
abbrev Css := List (List Coord)

/-- The pushes and the pulls of a table: two `Vec<Vec<Coord>>`. -/
def PairE : Elem (Css × Css) := fun d a x hb ↦
  ∃ h1 h2, hb = h1 ++ h2 ∧ VecE TupE 24 d a x.1 h1 ∧ VecE TupE 24 d (off a 24) x.2 h2

/-- The six pairs. -/
def prs : List (Css × Css) := tablesRs.map fun t ↦ (coordsRs t.flushes.push, coordsRs t.flushes.pull)

/-- `d'` has the bytes of `d` on the blocks `bl`. -/
def Agr (bl : List Blk) (d d' : DataMem) : Prop := ∀ a, InRegions bl a → d'.get? a = d.get? a

end

public section

variable {α : Type} {E : Elem α} {s n : Nat} {d d' : DataMem} {a p : BitVec 64} {hb : List Blk}

theorem tableE_movable : Movable TableE 104 := fun _ _ _ _ _ _ ⟨s, h, e⟩ hs hx ↦ ⟨s, h.move hs (e ▸ hx), e⟩

theorem tupE_movable : Movable TupE 24 := vecE_movable coordE_movable

theorem pairE_movable : Movable PairE 48 := fun _ _ _ _ _ _ ⟨h1, h2, e, h3, h4⟩ hs hx ↦ by
  subst e
  exact ⟨h1, h2, rfl, vecE_movable tupE_movable _ _ _ _ _ _ h3 (fun i hi ↦ hs i (by omega)) fun y hy ↦
    hx y (inRegions_append.mpr (.inl hy)), vecE_movable tupE_movable _ _ _ _ _ _ h4 (hs.shift (by omega)) fun y hy ↦
      hx y (inRegions_append.mpr (.inr hy))⟩

/-- **An element of an array.** -/
theorem arrAt_get {xs : List α} (h : ArrAt E s d p xs hb) (hn : n < xs.length) :
    ∃ h1 hx h2, hb = h1 ++ (hx ++ h2) ∧ ArrAt E s d p (xs.take n) h1 ∧ E d (off p (s * n)) xs[n] hx ∧
      ArrAt E s d (off p (s * (n + 1))) (xs.drop (n + 1)) h2 := by
  rw [← List.take_append_drop n xs] at h
  obtain ⟨h1, h2, rfl, h3, h4⟩ := arrAt_append.mp h
  rw [List.drop_eq_getElem_cons hn] at h4
  obtain ⟨h5, h6, rfl, h7, h8⟩ := h4
  have hl : (xs.take n).length = n := by rw [List.length_take]; omega
  rw [hl] at h7 h8
  rw [off_off, show s * n + s = s * (n + 1) by rw [Nat.mul_succ]] at h8
  exact ⟨h1, h5, h6, rfl, h3, h7, h8⟩

theorem arrAt_snoc {xs : List α} {hb' : List Blk} (h : ArrAt E s d p (xs.take n) hb) (hn : n < xs.length)
    (hx : E d (off p (s * n)) xs[n] hb') : ArrAt E s d p (xs.take (n + 1)) (hb ++ hb') := by
  rw [List.take_add_one, List.getElem?_eq_getElem hn]
  refine arrAt_append.mpr ⟨_, _, rfl, h, ?_⟩
  rw [List.length_take, Nat.min_eq_left (Nat.le_of_lt hn)]
  exact arrAt_one hx

theorem tables_arr : ∀ (ts : List TableRs) (ss : List TableShape) {a : BitVec 64}, ss.length = ts.length →
    (∀ i (h : i < ts.length) (h' : i < ss.length), TableAt d (off a (104 * i)) ts[i] ss[i]) →
    ArrAt TableE 104 d a ts (ss.flatMap TableShape.blocks)
  | [], [], _, _, _ => rfl
  | t :: ts, s :: ss, a, hl, h => by
    refine ⟨s.blocks, ss.flatMap TableShape.blocks, by rw [List.flatMap_cons], ?_, tables_arr ts ss (by
      simpa using hl) fun i h1 h2 ↦ ?_⟩
    · have := h 0 (Nat.succ_pos _) (Nat.succ_pos _)
      rw [show off a (104 * 0) = a from BitVec.add_zero a] at this
      exact ⟨s, this, rfl⟩
    · have := h (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
      rw [off_off, show 104 + 104 * i = 104 * (i + 1) by omega]
      exact this
  | [], _ :: _, _, hl, _ => nomatch hl
  | _ :: _, [], _, hl, _ => nomatch hl

theorem tables_len : tablesRs.length = 6 := rfl

theorem prs_len : prs.length = 6 := by rw [prs, List.length_map, tables_len]

/-- **The buffer of `tables()`' result.** -/
theorem tables_buf {sh : TablesShape} (h : TablesAt d a tablesRs sh) : ∃ hT, HdrAt d a sh.buf.cap sh.buf.ptr 6 ∧
    HdrOk sh.buf.cap sh.buf.ptr 6 ∧ ArrAt TableE 104 d sh.buf.ptr tablesRs hT ∧
    sh.blocks.Perm (hT ++ [(sh.buf.ptr, 104 * sh.buf.cap)]) := by
  obtain ⟨⟨h1, h2, h3, h4⟩, h5, h6⟩ := h
  rw [tables_len] at h3 h4
  refine ⟨sh.tables.flatMap TableShape.blocks, ⟨h1, h2, h3⟩, h4, tables_arr _ _ h5 h6, ?_⟩
  unfold TablesShape.blocks Buf.block
  rw [ite_eq_right (by omega)]
  exact List.perm_append_comm

/-- The two headers of a table's flushes and what `from_iter` reads. -/
theorem table_flushes {t : TableRs} (h : TableE d a t hb) : ∃ s1 s2 : FormssShape,
    FormssAt d (off a 48) t.flushes.push s1 ∧ FormssAt d (off a 72) t.flushes.pull s2 ∧
    (∀ b ∈ s1.blocks, b ∈ hb) ∧ ∀ b ∈ s2.blocks, b ∈ hb := by
  obtain ⟨s, ⟨-, -, -, ⟨h1, h2⟩, -⟩, rfl⟩ := h
  rw [off_off] at h2
  refine ⟨s.flushes.push, s.flushes.pull, h1, h2, fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · exact List.mem_append_right _ (List.mem_append_left _ hb)
  · exact List.mem_append_right _ (List.mem_append_right _ hb)

/-- **A list of tuples of forms with its header's words elsewhere the same.** -/
theorem formss_words {fss : List (List FormRs)} {sh : FormssShape} (h : FormssAt d a fss sh)
    (h0 : UsizeAt d' a sh.buf.cap) (h1 : UsizeAt d' (off a 8) sh.buf.ptr.toNat) (h2 : UsizeAt d' (off a 16) fss.length)
    (hb : Agr sh.blocks d d') : FormssAt d' a fss sh := by
  obtain ⟨hv, hl, hr⟩ := h
  exact ⟨⟨h0, h1, h2, hv.2.2.2⟩, hl, fun i hi hi' ↦ (hr i hi hi').move (LayoutTables.Same.of_agree
    (LayoutTables.Agree.mono hb fun r hr ↦ List.mem_append_left _ hr) fun _ hj ↦ Buf.inElem hv.2.2.2.1 hi hj)
    (LayoutTables.Agree.mono hb fun r hr ↦ List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨_, List.getElem_mem hi', hr⟩))⟩

/-- A word of the memory as a value. -/
theorem word_of {o v : Nat} (h : UsizeAt d (off a o) v) : (word d (a + BitVec.ofNat 64 o)).toNat = v := by
  rw [show a + BitVec.ofNat 64 o = off a o from rfl, ProverAsm.Bus.X64.word_of_usizeAt h, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt h.1]

/-- Two words with the same value have the same bytes. -/
theorem same_word {v : Nat} (h : UsizeAt d a v) (h' : UsizeAt d' a v) : Same d d' a a 8 := fun i hi ↦
  (ProverAsm.Bus.X64.bytes_of_usizeAt h' i hi).trans (ProverAsm.Bus.X64.bytes_of_usizeAt h i hi).symm

end

#guard_axioms arrAt_get
#guard_axioms tables_buf
#guard_axioms formss_words

end ProverAsm.Bus.X64.LayoutOf.Tail
