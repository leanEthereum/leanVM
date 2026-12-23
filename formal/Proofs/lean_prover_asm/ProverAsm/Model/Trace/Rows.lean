module

/-!
# The trace's row buffer

`Rows<T>` of `crates/prover/lean_vm_core/src/cpu/trace.rs`: rows in chunks of `chunk = 2^14`, so
that the buffer grows without moving what it holds, with the `Row` trait its `append` reads.

`Rows.Holds r l` says that `r` holds the rows `l`: `len` is their number and chunk `c` holds rows
`c·chunk` to `c·chunk + chunk - 1` of `l` (`ChunksOf`). Each operation is proved on that view:
`push` appends a row (`Holds.push`), `get` reads one (`Holds.get`), `modify` (`get_mut`) changes one
(`Holds.modify`), and `append`, one task per source chunk on the pool run here in order, appends
each part's rows with their bytecode counts advanced by the part's offsets (`Holds.append`).
`Holds r l` gives `r.toList = l` (`Holds.toList_eq`).
-/

namespace ProverAsm.Model.Trace

@[expose] public section

/-! ## The definitions, as in the Rust -/

/-- `CHUNK_LOG`. -/
def chunkLog : Nat := 14

/-- `CHUNK`: the rows a chunk holds. -/
def chunk : Nat := 2 ^ chunkLog

theorem chunk_eq : chunk = 16384 := rfl

/-- `Row`: a row's pc, its `bytecode_read` and its access counts by position, each read and set
(the trait's `&mut` accessors). -/
class Row (α : Type) where
  pc : α → UInt32
  bytecodeRead : α → UInt32
  setBytecodeRead : α → UInt32 → α
  count : α → Nat → UInt32
  setCount : α → Nat → UInt32 → α

/-- `*row.bytecode_read() += offsets[row.pc() as usize]`, the `u32` sum wrapping as a release
build's does; a pc past `offsets` (a panic in the Rust) adds `0`. -/
def Row.advance {α : Type} [Row α] (offsets : Array UInt32) (row : α) : α :=
  Row.setBytecodeRead row (Row.bytecodeRead row + offsets.getD (Row.pc row).toNat 0)

/-- `Rows<T>`: the chunks and the number of rows. -/
structure Rows (α : Type) where
  chunks : Array (Array α)
  len : Nat

namespace Rows

variable {α β : Type}

/-- `Rows::new`. -/
def new : Rows α := ⟨#[], 0⟩

/-- `Rows::push`: a new chunk when the last one is full or there is none, then the row on the last
chunk. -/
def push (r : Rows α) (row : α) : Rows α :=
  let chunks := if r.len &&& (chunk - 1) = 0 then r.chunks.push #[] else r.chunks
  ⟨chunks.modify (chunks.size - 1) (·.push row), r.len + 1⟩

/-- `Rows::get`. -/
def get [Inhabited α] (r : Rows α) (i : Nat) : α :=
  r.chunks[i >>> chunkLog]![i &&& (chunk - 1)]!

/-- `Rows::get_mut`, the row changed by `f`. -/
def modify (r : Rows α) (i : Nat) (f : α → α) : Rows α :=
  ⟨r.chunks.modify (i >>> chunkLog) (·.modify (i &&& (chunk - 1)) f), r.len⟩

/-- The rows, in order. -/
def toList (r : Rows α) : List α := r.chunks.toList.flatMap Array.toList

/-- `append`'s tasks from row `start`: each source chunk, its part's offsets and the row it goes
to; and `end`, one past the last row. -/
def tasks (start : Nat) (parts : List (β × Array UInt32)) (rows : β → Rows α) :
    Array (Array α × Array UInt32 × Nat) × Nat :=
  parts.foldl (fun acc q ↦ (rows q.1).chunks.foldl
    (fun (acc : Array (Array α × Array UInt32 × Nat) × Nat) ch ↦
      (acc.1.push (ch, q.2, acc.2), acc.2 + ch.size)) acc) (#[], start)

/-- The write of `row` to row `i` of the chunks' capacity (`dst[i >> CHUNK_LOG].add(i & (CHUNK - 1))
.write(row)`). -/
def write (dst : Array (Array α)) (i : Nat) (row : α) : Array (Array α) :=
  dst.modify (i >>> chunkLog) (·.set! (i &&& (chunk - 1)) row)

/-- One task: its chunk's rows, advanced, written from row `at` on. -/
def runTask [Row α] (dst : Array (Array α)) (t : Array α × Array UInt32 × Nat) :
    Array (Array α) :=
  (t.1.foldl (fun (acc : Array (Array α) × Nat) row ↦
    (write acc.1 acc.2 (Row.advance t.2.1 row), acc.2 + 1)) (dst, t.2.2)).1

/-- The capacity `append` writes into: the chunks resized to `stop.div_ceil(CHUNK)`
(`resize_with`), each chunk's rows then unwritten capacity (`default`) up to `chunk` rows. -/
def capacity [Inhabited α] (chunks : Array (Array α)) (stop : Nat) : Array (Array α) :=
  (chunks ++ Array.replicate ((stop + chunk - 1) / chunk - chunks.size) #[]).map
    fun (c : Array α) ↦ c ++ Array.replicate (chunk - c.size) default

/-- `Rows::append`: the parts' chunks as tasks; the chunks resized to `end.div_ceil(CHUNK)`; each
chunk's capacity, its rows then `chunk` rows of unwritten capacity (`default`); the tasks run in
order (`parallel::for_each`, its writes disjoint); each chunk from `len >> CHUNK_LOG` on set to its
rows below `end` (`set_len`), the others keeping their length. -/
def append [Row α] [Inhabited α] (self : Rows α) (parts : List (β × Array UInt32))
    (rows : β → Rows α) : Rows α :=
  let t := tasks self.len parts rows
  let chunks := self.chunks ++ Array.replicate ((t.2 + chunk - 1) / chunk - self.chunks.size) #[]
  let dst := t.1.foldl runTask (capacity self.chunks t.2)
  let skip := self.len >>> chunkLog
  ⟨dst.mapIdx fun c d ↦
    d.take (if c < skip then chunks[c]!.size else min (t.2 - c * chunk) chunk), t.2⟩

end Rows

/-! ## The view: the rows a buffer holds -/

theorem shiftRight_chunkLog (i : Nat) : i >>> chunkLog = i / chunk :=
  Nat.shiftRight_eq_div_pow i chunkLog

theorem and_chunk_sub_one (i : Nat) : i &&& (chunk - 1) = i % chunk :=
  Nat.and_two_pow_sub_one_eq_mod i chunkLog

/-- Rows `c·chunk` to `c·chunk + chunk - 1` of `l`. -/
def slice {α : Type} (l : List α) (c : Nat) : List α := (l.drop (c * chunk)).take chunk

/-- Chunk `c` of `cs` holds `slice l c`, and `cs` has a chunk per `chunk` rows of `l`, the last
one possibly partial. -/
structure ChunksOf {α : Type} (cs : Array (Array α)) (l : List α) : Prop where
  size_eq : cs.size = (l.length + chunk - 1) / chunk
  toList_eq : ∀ c (h : c < cs.size), cs[c].toList = slice l c

/-- `r` holds the rows `l`. -/
structure Rows.Holds {α : Type} (r : Rows α) (l : List α) : Prop where
  len_eq : r.len = l.length
  chunksOf : ChunksOf r.chunks l

namespace Rows

variable {α β : Type}

/-- Omega after `chunk`'s value. -/
local macro "chunk_omega" : tactic => `(tactic| (try simp only [chunk_eq] at *) <;> omega)

@[simp] theorem length_slice (l : List α) (c : Nat) :
    (slice l c).length = min chunk (l.length - c * chunk) := by
  simp [slice]

theorem getElem_slice (l : List α) (c j : Nat) (h : j < (slice l c).length) :
    (slice l c)[j] = l[c * chunk + j]'(by simp at h; chunk_omega) := by
  simp [slice]

/-- The slices of `l`, `n` of them covering it, are `l`. -/
theorem slice_append_of_le {l : List α} {c : Nat} (m : List α) (h : (c + 1) * chunk ≤ l.length) :
    slice (l ++ m) c = slice l c := by
  rw [slice, List.drop_append_of_le_length (by rw [Nat.succ_mul] at h; omega),
    List.take_append_of_le_length (by simp; rw [Nat.succ_mul] at h; omega), slice]

theorem slice_append_singleton {l : List α} {c : Nat} (x : α) (h1 : c * chunk ≤ l.length)
    (h2 : l.length < (c + 1) * chunk) : slice (l ++ [x]) c = slice l c ++ [x] := by
  rw [slice, List.drop_append_of_le_length h1, slice,
    List.take_of_length_le (by simp; rw [Nat.succ_mul] at h2; omega),
    List.take_of_length_le (by simp; rw [Nat.succ_mul] at h2; omega)]

theorem slice_modify (l : List α) (i c : Nat) (f : α → α) :
    slice (l.modify i f) c =
      if i / chunk = c then (slice l c).modify (i % chunk) f else slice l c := by
  by_cases hic : i / chunk = c
  · simp only [hic, ↓reduceIte]
    apply List.ext_getElem (by simp)
    intro j h1 h2
    simp only [getElem_slice, List.getElem_modify]
    split <;> (try split) <;> first | rfl | (exfalso; simp at h1; chunk_omega)
  · simp only [hic, ↓reduceIte]
    apply List.ext_getElem (by simp)
    intro j h1 h2
    simp only [getElem_slice, List.getElem_modify]
    split <;> (try split) <;> first | rfl | (exfalso; simp at h1; chunk_omega)

theorem flatMap_slice : ∀ (n : Nat) (l : List α), l.length ≤ n * chunk →
    (List.range n).flatMap (slice l) = l
  | 0, l, h => by simp at h; simp [h]
  | n + 1, l, h => by
    have hs : ∀ c, slice l (c + 1) = slice (l.drop chunk) c := by
      intro c; simp only [slice, List.drop_drop, Nat.succ_mul, Nat.add_comm]
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [Nat.succ_eq_add_one, hs]
    rw [flatMap_slice n (l.drop chunk) (by simp; rw [Nat.succ_mul] at h; omega)]
    simp [slice]

theorem Holds.toList_eq {r : Rows α} {l : List α} (h : r.Holds l) : r.toList = l := by
  have hm : r.chunks.toList.map Array.toList = (List.range r.chunks.size).map (slice l) := by
    apply List.ext_getElem (by simp)
    intro c h1 h2
    simp only [List.getElem_map, Array.getElem_toList, List.getElem_range]
    exact h.chunksOf.toList_eq c (by simpa using h1)
  have hn : l.length ≤ r.chunks.size * chunk := by rw [h.chunksOf.size_eq]; chunk_omega
  rw [toList, List.flatMap_def, hm, ← List.flatMap_def, flatMap_slice _ _ hn]

theorem holds_new : (new : Rows α).Holds [] :=
  ⟨rfl, ⟨by simp [new]; chunk_omega, fun c h ↦ by simp [new] at h⟩⟩

theorem Holds.push {r : Rows α} {l : List α} (h : r.Holds l) (x : α) :
    (r.push x).Holds (l ++ [x]) := by
  obtain ⟨hlen, hsize, hc⟩ := h
  refine ⟨by simp [Rows.push, hlen], ?_, ?_⟩
  · simp only [Rows.push, and_chunk_sub_one]
    split <;> simp [hsize, hlen] at * <;> chunk_omega
  · intro c hcs
    simp only [Rows.push, and_chunk_sub_one] at hcs ⊢
    by_cases hd : r.len % chunk = 0
    · simp only [ite_eq_left hd] at hcs ⊢
      simp only [Array.size_modify, Array.size_push] at hcs
      rw [Array.getElem_modify, Array.getElem_push]
      by_cases hc' : c < r.chunks.size
      · rw [ite_eq_right (by simp; omega), dite_eq_left hc', hc c hc', slice_append_of_le _ (by
          rw [hsize] at hc'; rw [Nat.succ_mul]; chunk_omega)]
      · have hcs' : c = r.chunks.size := by omega
        rw [ite_eq_left (by simp; omega), dite_eq_right hc']
        subst hcs'
        have he : r.chunks.size * chunk = l.length := by rw [hsize]; chunk_omega
        rw [slice, List.drop_append_of_le_length (by omega), he, List.drop_length,
          List.nil_append, List.take_of_length_le (by simp [chunk_eq])]
        rfl
    · simp only [ite_eq_right hd] at hcs ⊢
      simp only [Array.size_modify] at hcs
      have hpos : 0 < l.length := by
        rcases Nat.eq_zero_or_pos l.length with h0 | h0
        · rw [hlen, h0] at hd; simp at hd
        · exact h0
      rw [Array.getElem_modify]
      split
      · rename_i he
        subst he
        rw [Array.toList_push, hc _ hcs, slice_append_singleton x (by rw [hsize]; chunk_omega)
          (by rw [hsize, Nat.sub_add_cancel (by chunk_omega)]; chunk_omega)]
      · rw [hc _ hcs, slice_append_of_le _ (by rw [hsize] at hcs; chunk_omega)]

theorem Holds.get [Inhabited α] {r : Rows α} {l : List α} (h : r.Holds l) {i : Nat}
    (hi : i < l.length) : r.get i = l[i] := by
  have hc : i / chunk < r.chunks.size := by rw [h.chunksOf.size_eq]; chunk_omega
  have hl := h.chunksOf.toList_eq _ hc
  have hj : i % chunk < r.chunks[i / chunk].size := by
    rw [← Array.length_toList, hl, length_slice]; chunk_omega
  rw [Rows.get, shiftRight_chunkLog, and_chunk_sub_one, getElem!_pos r.chunks _ hc,
    getElem!_pos r.chunks[i / chunk] _ hj, ← Array.getElem_toList, List.getElem_of_eq hl, getElem_slice]
  simp only [Nat.div_add_mod']

theorem Holds.modify {r : Rows α} {l : List α} (h : r.Holds l) (i : Nat) (f : α → α) :
    (r.modify i f).Holds (l.modify i f) := by
  obtain ⟨hlen, hsize, hc⟩ := h
  refine ⟨by simp [Rows.modify, hlen], by simp [Rows.modify, hsize], fun c hcs ↦ ?_⟩
  simp only [Rows.modify, Array.size_modify] at hcs ⊢
  simp only [shiftRight_chunkLog, and_chunk_sub_one, Array.getElem_modify, slice_modify]
  split <;> simp only [Array.toList_modify, hc _ hcs]

/-! ### `append` -/

/-- The rows `xs` written from row `i` on, in order. -/
def writes (dst : Array (Array α)) : Nat → List α → Array (Array α)
  | _, [] => dst
  | i, x :: xs => writes (write dst i x) (i + 1) xs

theorem writes_append (dst : Array (Array α)) (i : Nat) (xs ys : List α) :
    writes dst i (xs ++ ys) = writes (writes dst i xs) (i + xs.length) ys := by
  induction xs generalizing dst i with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, writes, ih, List.length_cons]
    rw [Nat.add_assoc, Nat.add_comm 1]

theorem runTask_eq [Row α] (dst : Array (Array α)) (ch : Array α) (o : Array UInt32) (s : Nat) :
    runTask dst (ch, o, s) = writes dst s (ch.toList.map (Row.advance o)) := by
  simp only [runTask, ← Array.foldl_toList]
  generalize ch.toList = xs
  induction xs generalizing dst s with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, List.map_cons, writes]; exact ih _ _

/-- The rows `append` writes: each part's, advanced by its offsets. -/
def appended [Row α] (parts : List (β × Array UInt32)) (rows : β → Rows α) : List α :=
  parts.flatMap fun q ↦ (rows q.1).toList.map (Row.advance q.2)

/-- The tasks of the chunks `cs` with offsets `o`, pushed on `acc`, write their rows from
`acc.2` on. -/
theorem foldl_chunks [Row α] (o : Array UInt32) (cs : List (Array α))
    (acc : Array (Array α × Array UInt32 × Nat) × Nat) :
    let r := cs.foldl (fun (acc : Array (Array α × Array UInt32 × Nat) × Nat) ch ↦
      (acc.1.push (ch, o, acc.2), acc.2 + ch.size)) acc
    r.2 = acc.2 + ((cs.flatMap Array.toList).map (Row.advance o)).length ∧
    ∀ dst, r.1.foldl runTask dst =
      writes (acc.1.foldl runTask dst) acc.2 ((cs.flatMap Array.toList).map (Row.advance o)) := by
  induction cs generalizing acc with
  | nil => simp [writes]
  | cons ch cs ih =>
    obtain ⟨h1, h2⟩ := ih (acc.1.push (ch, o, acc.2), acc.2 + ch.size)
    simp only [List.foldl_cons]
    refine ⟨by rw [h1]; simp; omega, fun dst ↦ ?_⟩
    rw [h2, Array.foldl_push, runTask_eq, List.flatMap_cons, List.map_append, writes_append]
    simp

theorem tasks_spec [Row α] (start : Nat) (parts : List (β × Array UInt32)) (rows : β → Rows α) :
    (tasks start parts rows).2 = start + (appended parts rows).length ∧
    ∀ dst, (tasks start parts rows).1.foldl runTask dst = writes dst start (appended parts rows) := by
  suffices ∀ acc : Array (Array α × Array UInt32 × Nat) × Nat,
      let r := parts.foldl (fun acc q ↦ (rows q.1).chunks.foldl
        (fun (acc : Array (Array α × Array UInt32 × Nat) × Nat) ch ↦
          (acc.1.push (ch, q.2, acc.2), acc.2 + ch.size)) acc) acc
      r.2 = acc.2 + (appended parts rows).length ∧
      ∀ dst, r.1.foldl runTask dst = writes (acc.1.foldl runTask dst) acc.2 (appended parts rows) by
    exact this (#[], start)
  induction parts with
  | nil => simp [appended, writes]
  | cons q parts ih =>
    intro acc
    simp only [List.foldl_cons]
    rw [← Array.foldl_toList (xs := (rows q.1).chunks)]
    obtain ⟨h1, h2⟩ := foldl_chunks q.2 (rows q.1).chunks.toList acc
    obtain ⟨h3, h4⟩ := ih (List.foldl _ acc (rows q.1).chunks.toList)
    refine ⟨by rw [h3, h1]; simp [appended, toList]; omega, fun dst ↦ ?_⟩
    rw [h4, h2, h1, appended, appended, List.flatMap_cons, writes_append]
    rfl

theorem slice_set (l : List α) (i c : Nat) (x : α) :
    slice (l.set i x) c = if i / chunk = c then (slice l c).set (i % chunk) x else slice l c := by
  by_cases hic : i / chunk = c
  · simp only [hic, ↓reduceIte]
    apply List.ext_getElem (by simp)
    intro j h1 h2
    simp only [getElem_slice, List.getElem_set]
    split <;> (try split) <;> first | rfl | (exfalso; simp at h1; chunk_omega)
  · simp only [hic, ↓reduceIte]
    apply List.ext_getElem (by simp)
    intro j h1 h2
    simp only [getElem_slice, List.getElem_set]
    split <;> (try split) <;> first | rfl | (exfalso; simp at h1; chunk_omega)

theorem chunksOf_write {dst : Array (Array α)} {F : List α} (h : ChunksOf dst F) (i : Nat)
    (x : α) : ChunksOf (Rows.write dst i x) (F.set i x) := by
  refine ⟨by simp [Rows.write, h.size_eq], fun c hc ↦ ?_⟩
  simp only [Rows.write, Array.size_modify] at hc ⊢
  simp only [shiftRight_chunkLog, and_chunk_sub_one, Array.getElem_modify, slice_set]
  split <;> simp only [Array.toList_set!, h.toList_eq c hc]

theorem set_take_drop (F : List α) (s : Nat) (x : α) (xs : List α) (h : s + 1 + xs.length ≤ F.length) :
    (F.set s x).take (s + 1) ++ xs ++ (F.set s x).drop (s + 1 + xs.length) =
      F.take s ++ (x :: xs) ++ F.drop (s + (x :: xs).length) := by
  apply List.ext_getElem (by simp; omega)
  intro j h1 h2
  simp only [List.getElem_append, List.getElem_take, List.getElem_drop, List.getElem_set,
    List.length_append, List.length_take, List.length_set, List.length_cons, List.getElem_cons]
  repeat' split
  all_goals first | rfl | (exfalso; omega) | (congr 1; omega) | simp_all <;> omega

theorem chunksOf_writes {dst : Array (Array α)} {F : List α} (h : ChunksOf dst F) (s : Nat)
    (xs : List α) (hs : s + xs.length ≤ F.length) :
    ChunksOf (Rows.writes dst s xs) (F.take s ++ xs ++ F.drop (s + xs.length)) := by
  induction xs generalizing dst F s with
  | nil =>
    simp only [Rows.writes, List.append_nil, List.length_nil, Nat.add_zero, List.take_append_drop]
    exact h
  | cons x xs ih =>
    simp only [Rows.writes]
    rw [← set_take_drop F s x xs (by simp at hs; omega)]
    exact ih (chunksOf_write h s x) (s + 1) (by simp at hs ⊢; omega)

theorem Holds.append [Row α] [Inhabited α] {r : Rows α} {l : List α} (h : r.Holds l)
    (parts : List (β × Array UInt32)) (rows : β → Rows α) :
    (r.append parts rows).Holds (l ++ appended parts rows) := by
  obtain ⟨hlen, hsize, hc⟩ := h
  obtain ⟨hstop, hts⟩ := tasks_spec r.len parts rows
  simp only [Rows.append, capacity]
  generalize tasks r.len parts rows = t at hstop hts ⊢
  generalize appended parts rows = seq at hstop hts ⊢
  generalize hN : (t.2 + chunk - 1) / chunk = N
  have hNs : r.chunks.size ≤ N := by rw [hsize, ← hN, hstop, hlen]; chunk_omega
  have hNl : t.2 ≤ N * chunk := by rw [← hN]; chunk_omega
  have hlt : l.length ≤ t.2 := by rw [hstop, hlen]; omega
  -- the capacity holds `l`, then unwritten rows up to `N` chunks
  have h0 : ChunksOf (Array.map (fun c ↦ c ++ Array.replicate (chunk - c.size) default)
      (r.chunks ++ Array.replicate (N - r.chunks.size) #[]))
      (l ++ List.replicate (N * chunk - l.length) default) := by
    refine ⟨by simp; chunk_omega, fun c hc0 ↦ ?_⟩
    simp only [Array.size_map, Array.size_append, Array.size_replicate] at hc0
    rw [Array.getElem_map]
    by_cases hcs : c < r.chunks.size
    · rw [Array.getElem_append_left hcs, Array.toList_append, hc c hcs, Array.toList_replicate,
        ← Array.length_toList, hc c hcs]
      apply List.ext_getElem (by simp; chunk_omega)
      intro j h1 h2
      simp only [List.getElem_append, getElem_slice, List.getElem_replicate, length_slice]
      split <;> split <;> first | rfl | (exfalso; simp at h1 h2; chunk_omega)
    · rw [Array.getElem_append_right (by omega), Array.toList_append]
      simp only [Array.getElem_replicate, Array.toList_empty, Array.size_empty, Nat.sub_zero,
        Array.toList_replicate, List.nil_append]
      apply List.ext_getElem (by simp; chunk_omega)
      intro j h1 h2
      simp only [List.getElem_append, getElem_slice, List.getElem_replicate]
      split
      · exfalso; rw [hsize] at hcs; chunk_omega
      · rfl
  rw [hts]
  have h1 := chunksOf_writes h0 r.len seq (by simp; chunk_omega)
  have hF0 : (l ++ List.replicate (N * chunk - l.length) default).take r.len = l := by
    rw [hlen]; simp
  rw [hF0] at h1
  generalize Rows.writes _ r.len seq = dst at h1 ⊢
  refine ⟨by simp [hstop, hlen], by simp [h1.size_eq, hstop, hlen, ← hN]; chunk_omega,
    fun c hc1 ↦ ?_⟩
  simp only [Array.size_mapIdx] at hc1
  have hcN : c < N := by rw [h1.size_eq] at hc1; simp at hc1; chunk_omega
  have hn : (if c < r.len >>> chunkLog then
      (r.chunks ++ Array.replicate (N - r.chunks.size) #[])[c]!.size
      else min (t.2 - c * chunk) chunk) = min (t.2 - c * chunk) chunk := by
    rw [shiftRight_chunkLog]
    split
    · rename_i hcl
      have hcs : c < r.chunks.size := by rw [hsize]; chunk_omega
      rw [getElem!_pos _ c (by simp; omega), Array.getElem_append_left hcs,
        ← Array.length_toList, hc c hcs, length_slice]
      chunk_omega
    · rfl
  rw [Array.getElem_mapIdx, hn, Array.take_eq_extract, Array.toList_extract, h1.toList_eq c _]
  apply List.ext_getElem (by simp; chunk_omega)
  intro j h2 h3
  simp only [List.extract_eq_take_drop, List.drop_zero, List.getElem_take, getElem_slice]
  simp at h2 h3
  rw [List.getElem_append_left (by simp; chunk_omega)]

end Rows

end

end ProverAsm.Model.Trace
