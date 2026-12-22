module

public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.TaskRegions

/-!
# `Rows::append`'s dispatch on the machine

`cpu::trace::RowSet::append` appends each table's rows by `Rows::append`, whose `for_each` the
pinned prover inlines into `RowSet::append`: six dispatches, one per table, each publishing a job
and calling `drain`. The tables' rows come in three layouts (`RowKind`), each with its own
trampoline:

| table | row | bytes | `bytecode_read` at | vtable (`.rodata`) |
| --- | --- | --- | --- | --- |
| `XOR`, `MUL`, `DEREF`, `JUMP` | `Xrow`, `Drow`, `Jrow` | 24 | 20 | `.Lanon.fa7bb112913a791c48da4d7d7df50f96.{27,28,23,24}` |
| `SET` | `Srow` | 16 | 12 | `.Lanon.fa7bb112913a791c48da4d7d7df50f96.26` |
| `KECCAK` | `Krow` | 176 | 168 | `.Lanon.fa7bb112913a791c48da4d7d7df50f96.25` |

`Xrow`, `Drow` and `Jrow` have one layout, and the linker folded their trampolines into `Drow`'s.
Each vtable holds the closure's drop (none), size and alignment (`8`, `8`), then its `call_once`,
`call_mut` and `call` methods (`AppendVtableAt`). The environment (`AppendEnvAt`): `data` points
to a word `e`; `e` holds the address of the tasks' `Vec` (its buffer at `+8`, its length, the task
count, at `+16`), and `e + 8` that of the `Vec` of the table's chunk addresses (`dst`). Task `t`
is 32 bytes: the address of its source chunk's `Vec`, its part's offsets (buffer and length), and
the row it starts at.

Task `t` copies its source chunk's `len t` rows to the table's rows `pos t` to `pos t + len t`,
row `i` at `chunkPtr (i / 2^14) + size · (i mod 2^14)`, each row's `bytecode_read` advanced by its
part's offset at its pc (`appendTask`; the bytes `bytes i` of row `i`, which the trampoline reads
from the environment). The rows of different tasks are apart (`RowsApart`), and the tasks' ranges
follow each other (`Consecutive`): the tasks write disjoint regions (`appendRegions`), so the
claims are confined, race-free and commute (`TaskRegions`).

`append_site`: under `DrainSpecRaceFree` and the trampoline's contract (`JobSpec`, the hypothesis
left), `drain` leaves every row from `pos 0` to `pos n` as its bytes, and every other byte as it
was, outside the scratch stack and the pool's counter (`AppendPost`); `AppendPost.row` reads a
row back.
-/

namespace ProverAsm.Runtime

open NativeRustcX64
open Classical

@[expose] public section

/-! ## The job -/

/-- The three row layouts of the trace's tables. -/
inductive RowKind where
  /-- `Xrow`, `Drow`, `Jrow`: the `XOR`, `MUL`, `DEREF` and `JUMP` tables. -/
  | drow
  /-- `Srow`: the `SET` table. -/
  | srow
  /-- `Krow`: the `KECCAK` table. -/
  | krow
  deriving DecidableEq

/-- A row's bytes. -/
def RowKind.size : RowKind → Nat
  | .drow => 24
  | .srow => 16
  | .krow => 176

/-- The offset of a row's `bytecode_read`, a `u32`. -/
def RowKind.brOff : RowKind → Nat
  | .drow => 20
  | .srow => 12
  | .krow => 168

/-- The offset of a row's `pc`, a `u32`. -/
def RowKind.pcOff : RowKind → Nat
  | .drow => 0
  | .srow => 0
  | .krow => 160

/-- The trampoline: the `call` method of `Rows::append`'s dispatch closure. -/
def RowKind.trampoline : RowKind → Label
  | .drow => "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvMs_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5traceINtBI_4RowsNtBI_4DrowE6appendNCNvMs0_BI_NtBI_6RowSet6appends1_0Es0_0E0BM_"
  | .srow => "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvMs_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5traceINtBI_4RowsNtBI_4SrowE6appendNCNvMs0_BI_NtBI_6RowSet6appends0_0Es0_0E0BM_"
  | .krow => "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvMs_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5traceINtBI_4RowsNtBI_4KrowE6appendNCNvMs0_BI_NtBI_6RowSet6appends3_0Es0_0E0BM_"

/-- The closure's `call_once` vtable shim. -/
def RowKind.callOnce : RowKind → Label
  | .drow => "_RNSNvYNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvMs_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5traceINtBN_4RowsNtBN_4DrowE6appendNCNvMs0_BN_NtBN_6RowSet6appends1_0Es0_0E0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTjjEE9call_once6vtableBR_"
  | .srow => "_RNSNvYNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvMs_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5traceINtBN_4RowsNtBN_4SrowE6appendNCNvMs0_BN_NtBN_6RowSet6appends0_0Es0_0E0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTjjEE9call_once6vtableBR_"
  | .krow => "_RNSNvYNCINvCsbEINLP2WzYj_8parallel8for_eachNCINvMs_NtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu5traceINtBN_4RowsNtBN_4KrowE6appendNCNvMs0_BN_NtBN_6RowSet6appends3_0Es0_0E0INtNtNtCskADBYZwJmSU_4core3ops8function6FnOnceTjjEE9call_once6vtableBR_"

/-- A closure's vtable at `vt`, as the pinned assembly's `.rodata` holds it: no drop, size `8`,
alignment `8`, then `call_once`, `call_mut` and `call`. -/
def ClosureVtableAt [Labels] (d : DataMem) (vt : BitVec 64) (callOnce call : Label) : Prop :=
  WordAt d vt 8 0 ∧ WordAt d (vt + 8#64) 8 8 ∧ WordAt d (vt + 16#64) 8 8 ∧
    WordAt d (vt + 24#64) 8 (label callOnce).toBitVec.toNat ∧
    WordAt d (vt + 32#64) 8 (label call).toBitVec.toNat ∧
    WordAt d (vt + 40#64) 8 (label call).toBitVec.toNat

/-- The vtable of a table's dispatch. -/
def AppendVtableAt [Labels] (k : RowKind) (d : DataMem) (vt : BitVec 64) : Prop :=
  ClosureVtableAt d vt k.callOnce k.trampoline

/-- The table's rows, `2^14` to a chunk: row `i` of the chunks at `chunkPtr`. -/
def rowAddr (k : RowKind) (chunkPtr : Nat → BitVec 64) (i : Nat) : BitVec 64 :=
  chunkPtr (i / 16384) + BitVec.ofNat 64 (k.size * (i % 16384))

/-- A `u32`'s bytes, little-endian. -/
def u32Byte (v i : Nat) : UInt8 := UInt8.ofNat (v / 256 ^ i)

/-- The environment at `data`, as the trampoline reads it: `n` tasks, task `t` the source chunk of
`len t` rows at `src t` with its part's `m t` offsets at `offs t`, starting at row `pos t`; the
table's `chunks` chunk addresses `chunkPtr`; and the bytes `bytes i` of the table's row `pos t + j`
are source row `j`'s, its `bytecode_read` advanced by the offset at its pc (a release build's
wrapping `u32` sum; the trampoline checks the pc against `m t` and panics past it). -/
def AppendEnvAt (k : RowKind) (d : DataMem) (data : BitVec 64) (n : Nat)
    (pos len : Nat → Nat) (src offs : Nat → BitVec 64) (m : Nat → Nat) (chunks : Nat)
    (chunkPtr : Nat → BitVec 64) (bytes : Nat → Nat → UInt8) : Prop :=
  ∃ e tv dv tp dp : BitVec 64, WordAt d data 8 e.toNat ∧ WordAt d e 8 tv.toNat ∧
    WordAt d (e + 8#64) 8 dv.toNat ∧ WordAt d (tv + 8#64) 8 tp.toNat ∧ WordAt d (tv + 16#64) 8 n ∧
    WordAt d (dv + 8#64) 8 dp.toNat ∧ WordAt d (dv + 16#64) 8 chunks ∧
    (∀ c < chunks, WordAt d (dp + BitVec.ofNat 64 (8 * c)) 8 (chunkPtr c).toNat) ∧
    ∀ t < n, ∃ cv : BitVec 64,
      let te := tp + BitVec.ofNat 64 (32 * t)
      WordAt d te 8 cv.toNat ∧ WordAt d (te + 8#64) 8 (offs t).toNat ∧
      WordAt d (te + 16#64) 8 (m t) ∧ WordAt d (te + 24#64) 8 (pos t) ∧
      WordAt d (cv + 8#64) 8 (src t).toNat ∧ WordAt d (cv + 16#64) 8 (len t) ∧
      ∀ j < len t, let row := src t + BitVec.ofNat 64 (k.size * j)
        ∃ pc br off : Nat, WordAt d (row + BitVec.ofNat 64 k.pcOff) 4 pc ∧
          WordAt d (row + BitVec.ofNat 64 k.brOff) 4 br ∧ pc < m t ∧
          WordAt d (offs t + BitVec.ofNat 64 (4 * pc)) 4 off ∧
          ∀ b < k.size, bytes (pos t + j) b =
            if k.brOff ≤ b ∧ b < k.brOff + 4 then u32Byte ((br + off) % 2 ^ 32) (b - k.brOff)
            else (d.get? (row + BitVec.ofNat 64 b)).getD 0

/-- The job of a table's dispatch: its `n` tasks. -/
def appendJob [Labels] (k : RowKind) (data vt : BitVec 64) (n : Nat) : Job :=
  ⟨data, vt, n, label k.trampoline⟩

/-- The vtable gives the job's trampoline: with the pool's job words, `JobAt`. -/
theorem append_jobAt [Labels] {k : RowKind} {d : DataMem} {p data vt : BitVec 64} {n : Nat}
    (h0 : data ≠ 0) (hd : WordAt d (p + BitVec.ofNat 64 poolJob) 8 data.toNat)
    (hv : WordAt d (p + BitVec.ofNat 64 (poolJob + 8)) 8 vt.toNat)
    (hn : WordAt d (p + BitVec.ofNat 64 (poolJob + 16)) 8 n) (hvt : AppendVtableAt k d vt) :
    JobAt p (appendJob k data vt n) d :=
  ⟨h0, hd, hv, hn, hvt.2.2.2.2.2⟩

/-! ## The claims' effect -/

/-- Row `i`: its bytes written at its address. -/
def rowWrite (k : RowKind) (chunkPtr : Nat → BitVec 64) (bytes : Nat → Nat → UInt8) (i : Nat)
    (d : DataMem) : DataMem :=
  writeBytes d (rowAddr k chunkPtr i) (bytes i) k.size

/-- Row `i`'s bytes. -/
def rowReg (k : RowKind) (chunkPtr : Nat → BitVec 64) (i : Nat) (p : BitVec 64) : Prop :=
  InRange (rowAddr k chunkPtr i) k.size p

/-- The rows below `N` are apart, and none holds a byte of the word at `cell`. -/
structure RowsApart (k : RowKind) (chunkPtr : Nat → BitVec 64) (N : Nat) (cell : BitVec 64) :
    Prop where
  apart : ∀ i i', i < N → i' < N → i ≠ i' → ∀ p, rowReg k chunkPtr i p → ¬ rowReg k chunkPtr i' p
  cell : ∀ i < N, ∀ j < 8, ¬ rowReg k chunkPtr i (cell + BitVec.ofNat 64 j)

theorem RowKind.size_le (k : RowKind) : k.size ≤ 2 ^ 64 := by cases k <;> decide

theorem get?_rowWrite (k : RowKind) (chunkPtr : Nat → BitVec 64) (bytes : Nat → Nat → UInt8)
    (i : Nat) (d : DataMem) (p : BitVec 64) :
    (rowWrite k chunkPtr bytes i d).get? p =
      if rowReg k chunkPtr i p then some (bytes i (p - rowAddr k chunkPtr i).toNat)
      else d.get? p := by
  rw [rowWrite, get?_writeBytes _ _ _ _ _ k.size_le]
  by_cases h : rowReg k chunkPtr i p
  · rw [ite_eq_left h, ite_eq_left (by exact h)]
  · rw [ite_eq_right h, ite_eq_right (by exact h)]

/-- **The rows below `N` write their own bytes.** -/
theorem rows_taskRegions {k : RowKind} {chunkPtr : Nat → BitVec 64} {N : Nat} {cell : BitVec 64}
    (h : RowsApart k chunkPtr N cell) (bytes : Nat → Nat → UInt8) :
    TaskRegions (rowWrite k chunkPtr bytes) (rowReg k chunkPtr) N cell where
  writes i _ d p hp := by rw [get?_rowWrite, ite_eq_right hp]
  reads i _ d d' _ p hp := by rw [get?_rowWrite, get?_rowWrite, ite_eq_left hp, ite_eq_left hp]
  disjoint i i' hi hi' hii p hp hp' := h.apart i i' hi hi' hii p hp hp'
  cell i hi j hj hp := h.cell i hi j hj hp

/-! ## The site -/

/-- Task `t`: the rows `pos t` to `pos t + len t`, the table's rows below `pos n`. -/
def appendTask (k : RowKind) (chunkPtr : Nat → BitVec 64) (bytes : Nat → Nat → UInt8)
    (pos len : Nat → Nat) (n : Nat) : Nat → DataMem → DataMem :=
  rangeTask (rowWrite k chunkPtr bytes) (pos n) pos (fun t ↦ pos t + len t)

/-- A claim: its tasks in order. -/
def appendEff (k : RowKind) (chunkPtr : Nat → BitVec 64) (bytes : Nat → Nat → UInt8)
    (pos len : Nat → Nat) (n : Nat) : Claim → DataMem → DataMem :=
  regionsEff (appendTask k chunkPtr bytes pos len n) n

/-- The table after the dispatch: every byte of the rows `pos 0` to `pos n` is its row's, every
other byte as it was, outside the scratch stack and the counter; the callee-saved registers are
kept. -/
def AppendPost (k : RowKind) (chunkPtr : Nat → BitVec 64) (bytes : Nat → Nat → UInt8)
    (pos : Nat → Nat) (n S : Nat) (m m' : MachineData) : Prop :=
  (∀ p, ¬ DrainFrame S m p →
    (∀ i, pos 0 ≤ i → i < pos n → rowReg k chunkPtr i p →
      m'.dmem.get? p = some (bytes i (p - rowAddr k chunkPtr i).toNat)) ∧
    ((∀ i, pos 0 ≤ i → i < pos n → ¬ rowReg k chunkPtr i p) → m'.dmem.get? p = m.dmem.get? p)) ∧
  Saved m m'

theorem Consecutive.pos_zero_le {pos len : Nat → Nat} (hc : Consecutive pos len) (t : Nat) :
    pos 0 ≤ pos t := by
  cases t with
  | zero => exact Nat.le_refl _
  | succ t => have := hc.le (t := 0) (t' := t + 1) (by omega); omega

/-- A claim's footprint: its tasks' rows. -/
def appendW (k : RowKind) (chunkPtr : Nat → BitVec 64) (pos len : Nat → Nat) (n : Nat) :
    Claim → BitVec 64 → Prop :=
  regionsW (rangeReg (rowReg k chunkPtr) (pos n) pos (fun t ↦ pos t + len t)) n

/-- **A table's `Rows::append` dispatch**: under the pool's contract for race-free jobs and the
trampoline's contract (from the job's invariant `Inv`, which reads none of the rows the claims
write, and a stack apart from the job's bytes `J`), `drain`, entered with the job of `n` tasks
published, the counter at `0`, the invariant holding and its stack apart from `J`, leaves the
table's rows `pos 0` to `pos n` as their bytes (`AppendPost`), where the tasks' ranges follow each
other and the rows are apart. The environment (`AppendEnvAt`), its words apart from the rows, is
the invariant the trampoline needs. -/
theorem append_site [Host] {S : Nat} {cell : BitVec 64} (hd : DrainSpecRaceFree S cell)
    {T w0 n : Nat} {k : RowKind} {data vt : BitVec 64} {chunkPtr : Nat → BitVec 64}
    {bytes : Nat → Nat → UInt8} {pos len : Nat → Nat} (hc : Consecutive pos len)
    (hr : RowsApart k chunkPtr (pos n) cell) {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
    (hinv : InvFrame Inv (appendW k chunkPtr pos len n))
    (hjob : JobSpec S T (appendJob k data vt n) cell Inv J (appendEff k chunkPtr bytes pos len n)
      Eq) :
    Spec (label drainLabel)
      (fun m ↦ DrainPre S T (appendJob k data vt n) cell 0 w0 m ∧ Inv m.dmem ∧
        ∀ p, scratch m (S + drainFrame) p → ¬ J p)
      (AppendPost k chunkPtr bytes pos n S) := by
  have ht := (rows_taskRegions hr bytes).ranges hc.disjoint n
  intro m hP
  refine (regions_site hd rfl ht hinv hjob m hP).mono ?_
  rintro st ⟨hpc, hsp, hpost, hsv⟩
  refine ⟨hpc, hsp, fun p hp ↦ ?_, hsv⟩
  rw [hpost p hp, show (appendJob k data vt n).tasks = n from rfl]
  obtain ⟨h1, h2⟩ := (rows_taskRegions hr bytes).rangeTasks_get? hc.disjoint n m.dmem p
  refine ⟨fun i hi0 hin hri ↦ ?_, fun hn ↦ ?_⟩
  · obtain ⟨t, htn, ht1, ht2⟩ := hc.covered n i hi0 hin
    rw [appendTask, h1 t htn i ht1 ht2 hin hri, get?_rowWrite, ite_eq_left hri]
  · exact h2 fun t htn e he1 he2 hen ↦ hn e (Nat.le_trans (hc.pos_zero_le t) he1) hen

/-- **A row after the dispatch**: its bytes, where they are outside the scratch stack and the
counter. -/
theorem AppendPost.row {k : RowKind} {chunkPtr : Nat → BitVec 64} {bytes : Nat → Nat → UInt8}
    {pos : Nat → Nat} {n S : Nat} {m m' : MachineData}
    (h : AppendPost k chunkPtr bytes pos n S m m') {i : Nat} (hi0 : pos 0 ≤ i) (hin : i < pos n)
    {b : Nat} (hb : b < k.size)
    (hf : ¬ DrainFrame S m (rowAddr k chunkPtr i + BitVec.ofNat 64 b)) :
    m'.dmem.get? (rowAddr k chunkPtr i + BitVec.ofNat 64 b) = some (bytes i b) := by
  have hk : (rowAddr k chunkPtr i + BitVec.ofNat 64 b - rowAddr k chunkPtr i).toNat = b := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := k.size_le; cases k <;> simp [RowKind.size] at hb ⊢ <;> omega)
  rw [(h.1 _ hf).1 i hi0 hin (by simp only [rowReg, InRange]; rw [hk]; exact hb), hk]

end

/-
The link to the Rust-shaped model of `cpu::trace` (`ProverAsm.Model.Trace.Rows`, on the union pin),
for a module added once the model libraries and this one share a pin (H2). With the dispatch's task
data the model's (`n` the model's task count, `pos` and `len` its tasks' starts and lengths, the
bytes of row `i` the encoding `enc` of the model's `rowAt`), a row after the dispatch is the
encoding of the model's in-order `append` (`append_pool_capacity`, whose tiled side
`traceAppend_deterministic` evaluates):

theorem append_site_model {α β : Type} [Row α] [Inhabited α] (k : RowKind)
    (enc : α → Nat → UInt8) (r : Rows α) (parts : List (β × Array UInt32)) (rows : β → Rows α)
    {chunkPtr : Nat → BitVec 64} {S T : Nat} {m m' : MachineData}
    (h : AppendPost k chunkPtr
      (fun i ↦ enc (Rows.rowAt (Rows.blocks parts rows) r.len i))
      (Rows.taskPos (Rows.tasksOf r.len (Rows.blocks parts rows))
        (r.len + Rows.total (Rows.blocks parts rows)))
      (Rows.tasks r.len parts rows).1.size S m m')
    {cs π : List Claim} (ht : Tiles T 0 (Rows.tasks r.len parts rows).1.size cs)
    (hr : Reorder cs π) {i b : Nat} (hi0 : r.len ≤ i)
    (hin : i < r.len + Rows.total (Rows.blocks parts rows)) (hb : b < k.size)
    (hf : ¬ DrainFrame S m (rowAddr k chunkPtr i + BitVec.ofNat 64 b)) :
    m'.dmem.get? (rowAddr k chunkPtr i + BitVec.ofNat 64 b) =
      some (enc (Rows.view ((Rows.tasks r.len parts rows).1.foldl Rows.runTask
        (Rows.capacity r.chunks (Rows.tasks r.len parts rows).2)) i) b)

Proof: `AppendPost.row` (with `tasks_consecutive` for `pos 0 = r.len` and `pos n`), then
`append_pool_capacity r parts rows ht hr` rewrites the in-order view to the tiled run, which
`traceAppend_deterministic` (with `tasks_consecutive`) evaluates to `rowAt` on `[r.len, pos n)`.
-/

end ProverAsm.Runtime
