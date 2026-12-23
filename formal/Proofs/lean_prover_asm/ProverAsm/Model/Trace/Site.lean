module

public import ProverAsm.Model.Trace.Pool
public import ProverAsm.Runtime.TraceAppendSite

/-!
# `Rows::append`'s dispatch on the machine is the model's `append`

`append_site_model`: with the dispatch's task data the model's (`n` its task count, `pos` and `len`
its tasks' starts and lengths, the bytes of row `i` the encoding `enc` of the model's `rowAt`), a
row after the dispatch (`AppendPost`) is the encoding of the row that the model's in-order `append`
writes into its capacity (`runTask` over `capacity`), for every tiling and order of the pool's
claims (`append_pool_capacity`, whose tiled side `traceAppend_deterministic` evaluates).
-/

namespace ProverAsm.Model.Trace.Rows

open NativeRustcX64 ProverAsm.Runtime

public section

variable {α β : Type}

/-- **The model's rows from the pool's run**: on the rows `append` writes, from `r.len` to the
last task's end, the in-order run over the capacity holds the appended rows. -/
theorem view_append_rowAt [Row α] [Inhabited α] (r : Rows α) (parts : List (β × Array UInt32))
    (rows : β → Rows α) {T : Nat} {cs π : List Claim}
    (ht : Tiles T 0 (tasks r.len parts rows).1.size cs) (hr : Reorder cs π) {i : Nat}
    (hi0 : r.len ≤ i) (hin : i < r.len + total (blocks parts rows)) :
    view ((tasks r.len parts rows).1.foldl runTask (capacity r.chunks (tasks r.len parts rows).2))
      i = rowAt (blocks parts rows) r.len i := by
  have h := congrFun (append_pool_capacity r parts rows ht hr) i
  obtain ⟨hc, h0, hn⟩ := tasks_consecutive r.len (blocks parts rows)
  have hsz : (tasks r.len parts rows).1.size = (tasksOf r.len (blocks parts rows)).length := by
    rw [tasks_eq, List.size_toArray]
  rw [hsz] at ht
  rw [← h, traceAppend_deterministic hc _ ht hr, h0, hn]
  exact ite_eq_left ⟨hi0, hin⟩

/-- **A row after `Rows::append`'s dispatch is the model's**: where the dispatch's rows are the
encoding `enc` of the model's appended rows (`AppendPost` with the model's tasks), each byte of a
row from the table's old length `r.len` to its new one, outside the dispatch's frame, is the
encoding of the row the model's `append` writes, for any tiling `cs` of the tasks and any order `π`
of it that keeps each worker's claims in order. -/
theorem append_site_model [Row α] [Inhabited α] (k : RowKind) (enc : α → Nat → UInt8)
    (r : Rows α) (parts : List (β × Array UInt32)) (rows : β → Rows α)
    {chunkPtr : Nat → BitVec 64} {S : Nat} {σ : RtState} {W : Nat}
    {lines : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (h : AppendPost k chunkPtr (fun i ↦ enc (rowAt (blocks parts rows) r.len i))
      (taskPos (tasksOf r.len (blocks parts rows)) (r.len + total (blocks parts rows)))
      (tasks r.len parts rows).1.size S σ W lines m m')
    {T : Nat} {cs π : List Claim} (ht : Tiles T 0 (tasks r.len parts rows).1.size cs)
    (hr : Reorder cs π) {i b : Nat} (hi0 : r.len ≤ i)
    (hin : i < r.len + total (blocks parts rows)) (hb : b < k.size)
    (hf : ¬ DrainFrame S σ W lines m (rowAddr k chunkPtr i + BitVec.ofNat 64 b)) :
    m'.dmem.get? (rowAddr k chunkPtr i + BitVec.ofNat 64 b) =
      some (enc (view ((tasks r.len parts rows).1.foldl runTask
        (capacity r.chunks (tasks r.len parts rows).2)) i) b) := by
  obtain ⟨-, h0, hn⟩ := tasks_consecutive r.len (blocks parts rows)
  have hsz : (tasks r.len parts rows).1.size = (tasksOf r.len (blocks parts rows)).length := by
    rw [tasks_eq, List.size_toArray]
  rw [view_append_rowAt r parts rows ht hr hi0 hin]
  exact h.1.row (by rw [h0]; exact hi0) (by rw [hsz, hn]; exact hin) hb hf

end

end ProverAsm.Model.Trace.Rows
