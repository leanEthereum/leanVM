module

public import ProverAsm.Model.Trace.Rows
public import ProverAsm.Runtime.Sites.Cpu

/-!
# `Rows::append` on the pool is `append` in order

`Rows::append` hands its tasks to `parallel::for_each`, which runs them on the pool's workers in
any order that keeps each worker's tasks in order (`ProverAsm.Runtime.Reorder`). `Rows.append`
runs them one after the other. This module shows that both give the same rows, on the view of the
chunks' capacity as one row per index (`view`).

- Task `t` of `append` (`runTask`) writes its source chunk's rows, advanced, to the rows from its
  start `taskPos t`, `taskLen t` of them, and the next task starts where it stops (`tasks_consecutive`): on
  the view it is the schema's task, `mapRange taskPos (taskPos + taskLen)` writing row `i` as `rowAt i`, the
  appended rows' entry `i - start` (`view_runTask`).
- So every tiling and order of the tasks gives the view `append` gives in order
  (`append_pool`, from `traceAppend_deterministic`), on the capacity `append` writes into, which
  holds every row up to the last task's end (`cap_capacity`, `append_pool_capacity`).

The tasks are those of `tasks`, a list of blocks (each source chunk with its part's offsets) with
the row each starts at (`tasks_eq`, `tasksOf`).
-/

namespace ProverAsm.Model.Trace

open ProverAsm.Runtime (Claim Tiles Reorder runClaims loopEff mapRange Consecutive
  traceAppend_deterministic)

@[expose] public section

namespace Rows

variable {α β : Type}

/-! ## The tasks as a list of blocks -/

/-- The blocks of `append`: each part's source chunks, with the part's offsets. -/
def blocks (parts : List (β × Array UInt32)) (rows : β → Rows α) :
    List (Array α × Array UInt32) :=
  parts.flatMap fun q ↦ (rows q.1).chunks.toList.map (·, q.2)

/-- The blocks with the row each starts at, from `s`. -/
def tasksOf : Nat → List (Array α × Array UInt32) → List (Array α × Array UInt32 × Nat)
  | _, [] => []
  | s, (ch, o) :: bs => (ch, o, s) :: tasksOf (s + ch.size) bs

/-- The rows of the blocks: each chunk's, advanced by its offsets. -/
def seqOf [Row α] (bs : List (Array α × Array UInt32)) : List α :=
  bs.flatMap fun b ↦ b.1.toList.map (Row.advance b.2)

/-- The rows the blocks number. -/
def total (bs : List (Array α × Array UInt32)) : Nat := (bs.map (·.1.size)).sum

theorem length_seqOf [Row α] (bs : List (Array α × Array UInt32)) :
    (seqOf bs).length = total bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [seqOf, total] at ih ⊢

theorem appended_eq [Row α] (parts : List (β × Array UInt32)) (rows : β → Rows α) :
    appended parts rows = seqOf (blocks parts rows) := by
  simp [appended, seqOf, blocks, toList, List.flatMap_map, List.map_flatMap, List.flatMap_assoc]

private theorem foldl_inner (o : Array UInt32) (cs : List (Array α))
    (acc : Array (Array α × Array UInt32 × Nat)) (s : Nat) :
    cs.foldl (fun (acc : Array (Array α × Array UInt32 × Nat) × Nat) ch ↦
      (acc.1.push (ch, o, acc.2), acc.2 + ch.size)) (acc, s) =
      (acc ++ (tasksOf s (cs.map (·, o))).toArray, s + total (cs.map (·, o))) := by
  induction cs generalizing acc s with
  | nil => simp [tasksOf, total]
  | cons ch cs ih =>
    simp only [List.foldl_cons, ih, List.map_cons, tasksOf, total, List.sum_cons]
    refine Prod.ext ?_ ?_
    · simp
    · first | omega | (simp [total]; done) | (simp [total]; omega)

private theorem tasksOf_append (s : Nat) (bs bs' : List (Array α × Array UInt32)) :
    tasksOf s (bs ++ bs') = tasksOf s bs ++ tasksOf (s + total bs) bs' := by
  induction bs generalizing s with
  | nil => simp [tasksOf, total]
  | cons b bs ih =>
    obtain ⟨ch, o⟩ := b
    simp only [List.cons_append, tasksOf, ih, total, List.map_cons, List.sum_cons, List.cons.injEq,
      true_and]
    congr 2; omega

theorem blocks_cons (q : β × Array UInt32) (parts : List (β × Array UInt32)) (rows : β → Rows α) :
    blocks (q :: parts) rows = (rows q.1).chunks.toList.map (·, q.2) ++ blocks parts rows := by
  simp [blocks]

theorem total_append (bs bs' : List (Array α × Array UInt32)) :
    total (bs ++ bs') = total bs + total bs' := by simp [total]

/-- `tasks` is the blocks with their starts, and ends past them all. -/
theorem tasks_eq (start : Nat) (parts : List (β × Array UInt32)) (rows : β → Rows α) :
    tasks start parts rows =
      ((tasksOf start (blocks parts rows)).toArray, start + total (blocks parts rows)) := by
  suffices ∀ (acc : Array (Array α × Array UInt32 × Nat)) (s : Nat),
      parts.foldl (fun acc q ↦ (rows q.1).chunks.foldl
        (fun (acc : Array (Array α × Array UInt32 × Nat) × Nat) ch ↦
          (acc.1.push (ch, q.2, acc.2), acc.2 + ch.size)) acc) (acc, s) =
        (acc ++ (tasksOf s (blocks parts rows)).toArray, s + total (blocks parts rows)) by
    unfold tasks; simpa using this #[] start
  induction parts with
  | nil => simp [blocks, tasksOf, total]
  | cons q parts ih =>
    intro acc s
    simp only [List.foldl_cons]
    rw [← Array.foldl_toList, foldl_inner, ih, blocks_cons, tasksOf_append, total_append]
    refine Prod.ext ?_ ?_
    · simp [Array.append_assoc]
    · simp only; omega

/-! ## Each task's range and rows -/

/-- Task `t`'s start, `stop` past the last. -/
def taskPos (ts : List (Array α × Array UInt32 × Nat)) (stop t : Nat) : Nat :=
  (ts[t]?.map (·.2.2)).getD stop

/-- Task `t`'s rows, `0` past the last. -/
def taskLen (ts : List (Array α × Array UInt32 × Nat)) (t : Nat) : Nat :=
  (ts[t]?.map (·.1.size)).getD 0

/-- **The tasks' ranges follow each other**, from the start to past the last row. -/
theorem tasks_consecutive : ∀ (s : Nat) (bs : List (Array α × Array UInt32)),
    Consecutive (taskPos (tasksOf s bs) (s + total bs)) (taskLen (tasksOf s bs)) ∧
      taskPos (tasksOf s bs) (s + total bs) 0 = s ∧
      taskPos (tasksOf s bs) (s + total bs) (tasksOf s bs).length = s + total bs
  | s, [] => ⟨fun t ↦ by simp [taskPos, taskLen, tasksOf], by simp [taskPos, tasksOf, total],
      by simp [taskPos, tasksOf]⟩
  | s, (ch, o) :: bs => by
    obtain ⟨hc, h0, hn⟩ := tasks_consecutive (s + ch.size) bs
    have ht : s + total ((ch, o) :: bs) = s + ch.size + total bs := by
      simp [total]; omega
    rw [ht]
    refine ⟨fun t ↦ ?_, by simp [taskPos, tasksOf], by simp [taskPos, tasksOf]⟩
    cases t with
    | zero =>
      have := h0
      simp only [taskPos, tasksOf, List.getElem?_cons_zero, Option.map_some, Option.getD_some,
        List.getElem?_cons_succ, taskLen] at this ⊢
      omega
    | succ t =>
      have := hc t
      simpa [taskPos, taskLen, tasksOf] using this

theorem length_tasksOf (s : Nat) (bs : List (Array α × Array UInt32)) :
    (tasksOf s bs).length = bs.length := by
  induction bs generalizing s with
  | nil => rfl
  | cons b bs ih => obtain ⟨ch, o⟩ := b; simp [tasksOf, ih]

/-- Row `i` of the appended rows, by its index in the table: entry `i - start`. -/
def rowAt [Row α] [Inhabited α] (bs : List (Array α × Array UInt32)) (s i : Nat) : α :=
  (seqOf bs).getD (i - s) default

/-- Task `t`'s rows are the appended rows over its range. -/
theorem rowAt_task [Row α] [Inhabited α] : ∀ (s : Nat) (bs : List (Array α × Array UInt32))
    (t : Nat) (ht : t < (tasksOf s bs).length) (j : Nat) (hj : j < (tasksOf s bs)[t].1.size),
    rowAt bs s ((tasksOf s bs)[t].2.2 + j) =
      Row.advance (tasksOf s bs)[t].2.1 (tasksOf s bs)[t].1[j]
  | _, [], _, ht, _, _ => by simp [tasksOf] at ht
  | s, (ch, o) :: bs, 0, _, j, hj => by
    simp only [tasksOf, List.getElem_cons_zero] at hj ⊢
    simp only [rowAt, seqOf, List.flatMap_cons, Nat.add_sub_cancel_left]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hj)]
    simp [hj]
  | s, (ch, o) :: bs, t + 1, ht, j, hj => by
    simp only [tasksOf, List.length_cons, List.getElem_cons_succ] at ht hj ⊢
    have h := rowAt_task (s + ch.size) bs t (by omega) j hj
    have hge : s + ch.size ≤ (tasksOf (s + ch.size) bs)[t].2.2 := by
      have := (tasks_consecutive (s + ch.size) bs).1
      have h0 := (tasks_consecutive (s + ch.size) bs).2.1
      have hmono : ∀ t, taskPos (tasksOf (s + ch.size) bs) (s + ch.size + total bs) 0 ≤
          taskPos (tasksOf (s + ch.size) bs) (s + ch.size + total bs) t := by
        intro t; induction t with
        | zero => exact Nat.le_refl _
        | succ t ih => rw [this t]; omega
      have := hmono t
      rw [h0] at this
      simpa [taskPos, List.getElem?_eq_getElem (by omega : t < (tasksOf (s + ch.size) bs).length)]
        using this
    simp only [rowAt, seqOf, List.flatMap_cons] at h ⊢
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)] at ⊢
    rw [List.getD_eq_getElem?_getD] at h
    simp only [List.length_map, Array.length_toList] at ⊢
    rw [← h]
    congr 2
    omega

/-! ## The view of the capacity -/

/-- The chunks' capacity as one row per index. -/
def view [Inhabited α] (dst : Array (Array α)) (i : Nat) : α :=
  (dst.getD (i / chunk) #[]).getD (i % chunk) default

/-- The capacity holds `m` rows: enough chunks, each of `chunk` rows at least. -/
structure Cap (dst : Array (Array α)) (m : Nat) : Prop where
  size : m ≤ dst.size * chunk
  chunks : ∀ c (h : c < dst.size), chunk ≤ dst[c].size

theorem Cap.write {dst : Array (Array α)} {m : Nat} (h : Cap dst m) (i : Nat) (x : α) :
    Cap (Rows.write dst i x) m :=
  ⟨by simpa [Rows.write] using h.size, fun c hc ↦ by
    simp only [Rows.write, Array.size_modify] at hc
    simp only [Rows.write, Array.getElem_modify]
    split <;> simp [h.chunks c hc]⟩

theorem view_write [Inhabited α] {dst : Array (Array α)} {m : Nat} (h : Cap dst m) {i : Nat}
    (hi : i < m) (x : α) (j : Nat) :
    view (Rows.write dst i x) j = if j = i then x else view dst j := by
  have hc : i / chunk < dst.size := by
    have := h.size; rw [Nat.div_lt_iff_lt_mul (by decide)]; omega
  have hr : i % chunk < dst[i / chunk].size :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (h.chunks _ hc)
  simp only [view, Rows.write, shiftRight_chunkLog, and_chunk_sub_one]
  rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  by_cases hji : j = i
  · subst hji
    simp [Array.getElem?_eq_getElem hc, Array.set!_eq_setIfInBounds, hr]
  · rw [ite_eq_right hji]
    by_cases hjc : i / chunk = j / chunk
    · have hm : j % chunk ≠ i % chunk := fun hm ↦ hji (by
        rw [← Nat.div_add_mod j chunk, ← Nat.div_add_mod i chunk, hjc, hm])
      rw [← hjc]
      simp [Array.getElem?_eq_getElem hc, Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
        Ne.symm hm]
    · simp [hjc]

theorem view_writes [Inhabited α] : ∀ {dst : Array (Array α)} {m : Nat}, Cap dst m →
    ∀ (s : Nat) (xs : List α), s + xs.length ≤ m → ∀ j,
      view (Rows.writes dst s xs) j = if s ≤ j ∧ j < s + xs.length then xs.getD (j - s) default
        else view dst j
  | _, _, _, _, [], _, j => by simp only [Rows.writes, List.length_nil]; split <;> first | rfl | omega
  | dst, m, h, s, x :: xs, hs, j => by
    simp only [Rows.writes, List.length_cons] at hs ⊢
    rw [view_writes (h.write s x) (s + 1) xs (by omega) j, view_write h (by omega)]
    by_cases h1 : s + 1 ≤ j ∧ j < s + 1 + xs.length
    · rw [ite_eq_left h1, ite_eq_left ⟨by omega, by omega⟩,
        show j - s = (j - (s + 1)) + 1 by omega]
      simp
    · rw [ite_eq_right h1]
      by_cases hj : j = s
      · subst hj; simp
      · rw [ite_eq_right hj]
        by_cases h2 : s ≤ j ∧ j < s + (xs.length + 1)
        · exfalso; omega
        · rw [ite_eq_right h2]

/-! ## The pool -/

/-- **A task of `append` is the schema's task** on the view: task `t` writes its range from
`taskPos t`, `taskLen t` rows, row `i` as `rowAt i`. -/
theorem view_runTask [Row α] [Inhabited α] (s : Nat) (bs : List (Array α × Array UInt32))
    {dst : Array (Array α)} (h : Cap dst (s + total bs)) (t : Nat)
    (ht : t < (tasksOf s bs).length) :
    view (runTask dst (tasksOf s bs)[t]) =
      mapRange (taskPos (tasksOf s bs) (s + total bs))
        (fun t ↦ taskPos (tasksOf s bs) (s + total bs) t + taskLen (tasksOf s bs) t)
        (fun i _ ↦ rowAt bs s i) t (view dst) := by
  obtain ⟨hc, -, hn⟩ := tasks_consecutive s bs
  have hp : taskPos (tasksOf s bs) (s + total bs) t = (tasksOf s bs)[t].2.2 := by
    simp [taskPos, List.getElem?_eq_getElem ht]
  have hl : taskLen (tasksOf s bs) t = (tasksOf s bs)[t].1.size := by
    simp [taskLen, List.getElem?_eq_getElem ht]
  have hend : (tasksOf s bs)[t].2.2 + (tasksOf s bs)[t].1.size ≤ s + total bs := by
    have hle := hc.le (t := t) (t' := (tasksOf s bs).length) ht
    rw [hn, hp, hl] at hle
    exact hle
  have key := fun j hj ↦ rowAt_task s bs t ht j hj
  generalize hT : (tasksOf s bs)[t] = T at hp hl hend key
  obtain ⟨ch, o, at'⟩ := T
  funext j
  rw [runTask_eq, view_writes h _ _ (by simpa using hend)]
  simp only [mapRange, hp, hl, List.length_map, Array.length_toList]
  split
  · rename_i hj
    have := key (j - at') (by simp only; omega)
    simp only at this
    rw [show at' + (j - at') = j by omega] at this
    rw [this, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getElem?_toList,
      Array.getElem?_eq_getElem (by omega)]
    rfl
  · rfl

/-- **`append` on the pool is `append` in order.** Every tiling of `append`'s tasks among `T`
workers, in every order that keeps each worker's tasks in order, each task the schema's task
(`view_runTask`), leaves the view `append` leaves running its tasks one after the other, on a
capacity of the rows up to the last. -/
theorem append_pool [Row α] [Inhabited α] (r : Rows α) (parts : List (β × Array UInt32))
    (rows : β → Rows α) {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 (tasks r.len parts rows).1.size cs) (hr : Reorder cs π)
    {dst : Array (Array α)} (hcap : Cap dst (tasks r.len parts rows).2) :
    let bs := blocks parts rows
    let P := taskPos (tasksOf r.len bs) (r.len + total bs)
    runClaims (loopEff (mapRange P (fun t ↦ P t + taskLen (tasksOf r.len bs) t)
        (fun i _ ↦ rowAt bs r.len i))) π (view dst) =
      view ((tasks r.len parts rows).1.foldl runTask dst) := by
  intro bs P
  obtain ⟨hc, h0, hn⟩ := tasks_consecutive r.len bs
  rw [tasks_eq] at ht hcap ⊢
  simp only [List.size_toArray] at ht hcap
  rw [traceAppend_deterministic hc _ ht hr]
  have hw := (tasks_spec r.len parts rows).2 dst
  rw [tasks_eq] at hw
  rw [hw, appended_eq]
  funext j
  rw [view_writes hcap _ _ (by rw [length_seqOf]; omega), length_seqOf, hn, h0]
  rfl

/-- **`append`'s resize and padding hold its rows**: the capacity it writes into holds the rows up
to the last task's end. -/
theorem cap_capacity [Inhabited α] (chunks : Array (Array α)) (stop : Nat) :
    Cap (capacity chunks stop) stop := by
  refine ⟨?_, fun c hc ↦ ?_⟩
  · simp only [capacity, Array.size_map, Array.size_append, Array.size_replicate]
    have h1 := Nat.div_add_mod (stop + chunk - 1) chunk
    have h2 := Nat.mod_lt (stop + chunk - 1) (show 0 < chunk by decide)
    have h3 : (stop + chunk - 1) / chunk ≤
        chunks.size + ((stop + chunk - 1) / chunk - chunks.size) := by omega
    have h4 := Nat.mul_le_mul_right chunk h3
    rw [Nat.mul_comm chunk] at h1
    simp only [chunk_eq] at *
    omega
  · simp only [capacity, Array.getElem_map, Array.size_append, Array.size_replicate]
    omega

/-- **`Rows::append` on the pool is `append` in order**, on the capacity `append` writes into. -/
theorem append_pool_capacity [Row α] [Inhabited α] (r : Rows α) (parts : List (β × Array UInt32))
    (rows : β → Rows α) {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 (tasks r.len parts rows).1.size cs) (hr : Reorder cs π) :
    let bs := blocks parts rows
    let P := taskPos (tasksOf r.len bs) (r.len + total bs)
    let dst := capacity r.chunks (tasks r.len parts rows).2
    runClaims (loopEff (mapRange P (fun t ↦ P t + taskLen (tasksOf r.len bs) t)
        (fun i _ ↦ rowAt bs r.len i))) π (view dst) =
      view ((tasks r.len parts rows).1.foldl runTask dst) :=
  append_pool r parts rows ht hr (cap_capacity _ _)

end Rows

end

end ProverAsm.Model.Trace
