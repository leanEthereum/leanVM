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
follow each other (`Consecutive`): the tasks write disjoint regions, so the claims are confined,
race-free and commute (`TaskRegions`).

`append_site`: under `DrainSpecRaceFree` and the trampoline's contract (`JobSpec`, the hypothesis
left), `drain` leaves every row from `pos 0` to `pos n` as its bytes, and every other byte as it
was, outside the scratch stack and the pool's counter (`AppendPost`); `AppendBytes.row` reads a
row back. `append_site_env` takes the job's invariant `AppendInv` (the environment, `AppendEnvAt`,
with the rows mapped and apart from what the trampoline reads, which `appendInv_frame` shows no
claim writes) and the job's bytes `AppendLayout.J`. `AppendInv.of_blocks` builds the invariant
from where `RowSet::append` allocates the dispatch's bytes (`AppendBlocks`: each in a live heap
block, a block of `2^14` rows per chunk, `end.div_ceil(CHUNK)` chunks) and the runtime's live
blocks being mapped (`LiveMapped`, part of `RtAt`). With fewer than two tasks or threads,
`for_each` runs the closure in the dispatcher: `append_inline` gives the same rows from the
closure's contract on all the tasks.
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
def ClosureVtableAt [Kraken.Labels] (d : DataMem) (vt : BitVec 64) (callOnce call : Label) : Prop :=
  WordAt d vt 8 0 ∧ WordAt d (vt + 8#64) 8 8 ∧ WordAt d (vt + 16#64) 8 8 ∧
    WordAt d (vt + 24#64) 8 (Kraken.label! callOnce).toBitVec.toNat ∧
    WordAt d (vt + 32#64) 8 (Kraken.label! call).toBitVec.toNat ∧
    WordAt d (vt + 40#64) 8 (Kraken.label! call).toBitVec.toNat

/-- The vtable of a table's dispatch. -/
def AppendVtableAt [Kraken.Labels] (k : RowKind) (d : DataMem) (vt : BitVec 64) : Prop :=
  ClosureVtableAt d vt k.callOnce k.trampoline

/-- The table's rows, `2^14` to a chunk: row `i` of the chunks at `chunkPtr`. -/
def rowAddr (k : RowKind) (chunkPtr : Nat → BitVec 64) (i : Nat) : BitVec 64 :=
  chunkPtr (i / 16384) + BitVec.ofNat 64 (k.size * (i % 16384))

/-- A `u32`'s bytes, little-endian. -/
def u32Byte (v i : Nat) : UInt8 := UInt8.ofNat (v / 256 ^ i)

/-- What a table's dispatch hands its tasks: the environment's chain (`data` to `e`, `e` to the
tasks' `Vec` at `tv` and the chunk addresses' `Vec` at `dv`, their buffers `tp` and `dp`), `n` tasks,
task `t` the source chunk's `Vec` at `cv t` of `len t` rows at `src t`, its part's `m t` offsets at
`offs t`, starting at row `pos t`; the table's `chunks` chunk addresses `chunkPtr`; and the bytes
`bytes i` that row `i` receives. -/
structure AppendLayout where
  data : BitVec 64
  e : BitVec 64
  tv : BitVec 64
  dv : BitVec 64
  tp : BitVec 64
  dp : BitVec 64
  cv : Nat → BitVec 64
  n : Nat
  pos : Nat → Nat
  len : Nat → Nat
  src : Nat → BitVec 64
  offs : Nat → BitVec 64
  m : Nat → Nat
  chunks : Nat
  chunkPtr : Nat → BitVec 64
  bytes : Nat → Nat → UInt8

/-- Task `t`'s entry in the tasks' buffer, 32 bytes. -/
def AppendLayout.te (L : AppendLayout) (t : Nat) : BitVec 64 := L.tp + BitVec.ofNat 64 (32 * t)

/-- Source row `j` of task `t`. -/
def AppendLayout.srcRow (k : RowKind) (L : AppendLayout) (t j : Nat) : BitVec 64 :=
  L.src t + BitVec.ofNat 64 (k.size * j)

/-- The environment as the trampoline reads it: the chain of words; the chunk addresses; task
`t`'s entry (its source chunk's `Vec`, its part's offsets and their count, its first row) and its
source chunk's buffer and length; and the bytes row `pos t + j` receives, source row `j`'s with its
`bytecode_read` advanced by the offset at its pc (a release build's wrapping `u32` sum; the
trampoline checks the pc against `m t` and panics past it). -/
structure AppendEnvAt (k : RowKind) (L : AppendLayout) (d : DataMem) : Prop where
  data : WordAt d L.data 8 L.e.toNat
  tasks : WordAt d L.e 8 L.tv.toNat
  dst : WordAt d (L.e + 8#64) 8 L.dv.toNat
  tasksBuf : WordAt d (L.tv + 8#64) 8 L.tp.toNat
  tasksLen : WordAt d (L.tv + 16#64) 8 L.n
  dstBuf : WordAt d (L.dv + 8#64) 8 L.dp.toNat
  dstLen : WordAt d (L.dv + 16#64) 8 L.chunks
  chunk : ∀ c < L.chunks, WordAt d (L.dp + BitVec.ofNat 64 (8 * c)) 8 (L.chunkPtr c).toNat
  taskChunk : ∀ t < L.n, WordAt d (L.te t) 8 (L.cv t).toNat
  taskOffs : ∀ t < L.n, WordAt d (L.te t + 8#64) 8 (L.offs t).toNat
  taskM : ∀ t < L.n, WordAt d (L.te t + 16#64) 8 (L.m t)
  taskPos : ∀ t < L.n, WordAt d (L.te t + 24#64) 8 (L.pos t)
  srcBuf : ∀ t < L.n, WordAt d (L.cv t + 8#64) 8 (L.src t).toNat
  srcLen : ∀ t < L.n, WordAt d (L.cv t + 16#64) 8 (L.len t)
  rows : ∀ t < L.n, ∀ j < L.len t, ∃ pc br off : Nat,
    WordAt d (L.srcRow k t j + BitVec.ofNat 64 k.pcOff) 4 pc ∧
    WordAt d (L.srcRow k t j + BitVec.ofNat 64 k.brOff) 4 br ∧ pc < L.m t ∧
    WordAt d (L.offs t + BitVec.ofNat 64 (4 * pc)) 4 off ∧
    ∀ b < k.size, L.bytes (L.pos t + j) b =
      if k.brOff ≤ b ∧ b < k.brOff + 4 then u32Byte ((br + off) % 2 ^ 32) (b - k.brOff)
      else (d.get? (L.srcRow k t j + BitVec.ofNat 64 b)).getD 0

/-- The 8-byte words of the environment. -/
def AppendLayout.words (L : AppendLayout) (a : BitVec 64) : Prop :=
  a = L.data ∨ a = L.e ∨ a = L.e + 8#64 ∨ a = L.tv + 8#64 ∨ a = L.tv + 16#64 ∨ a = L.dv + 8#64 ∨
    a = L.dv + 16#64 ∨ (∃ c < L.chunks, a = L.dp + BitVec.ofNat 64 (8 * c)) ∨
    ∃ t < L.n, a = L.te t ∨ a = L.te t + 8#64 ∨ a = L.te t + 16#64 ∨ a = L.te t + 24#64 ∨
      a = L.cv t + 8#64 ∨ a = L.cv t + 16#64

/-- The bytes the trampoline reads: the environment's words, the source chunks' rows and the
parts' offsets. -/
def AppendLayout.Reads (k : RowKind) (L : AppendLayout) (p : BitVec 64) : Prop :=
  (∃ a, L.words a ∧ InRange a 8 p) ∨
    ∃ t < L.n, InRange (L.src t) (k.size * L.len t) p ∨ InRange (L.offs t) (4 * L.m t) p

/-- The job of a table's dispatch: its `n` tasks. -/
def appendJob [Kraken.Labels] (k : RowKind) (data vt : BitVec 64) (n : Nat) : Job :=
  ⟨data, vt, n, Kraken.label! k.trampoline⟩

/-- The vtable gives the job's trampoline: with the pool's job words, `JobAt`. -/
theorem append_jobAt [Kraken.Labels] {k : RowKind} {d : DataMem} {p data vt : BitVec 64} {n : Nat}
    (h0 : data ≠ 0) (hd : WordAt d (p + BitVec.ofNat 64 poolJob) 8 data.toNat)
    (hv : WordAt d (p + BitVec.ofNat 64 (poolJob + 8)) 8 vt.toNat)
    (hn : WordAt d (p + BitVec.ofNat 64 (poolJob + 16)) 8 n) (hvt : AppendVtableAt k d vt)
    (hnw : NoWrap vt (vtableCall + 8)) : JobAt p (appendJob k data vt n) d :=
  ⟨h0, hd, hv, hn, hvt.2.2.2.2.2, hnw⟩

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

/-- The table's rows `pos 0` to `pos n` in `d'` are their bytes, every other byte as in `d`,
outside `F`. -/
def AppendBytes (k : RowKind) (chunkPtr : Nat → BitVec 64) (bytes : Nat → Nat → UInt8)
    (pos : Nat → Nat) (n : Nat) (F : BitVec 64 → Prop) (d d' : DataMem) : Prop :=
  ∀ p, ¬ F p →
    (∀ i, pos 0 ≤ i → i < pos n → rowReg k chunkPtr i p →
      d'.get? p = some (bytes i (p - rowAddr k chunkPtr i).toNat)) ∧
    ((∀ i, pos 0 ≤ i → i < pos n → ¬ rowReg k chunkPtr i p) → d'.get? p = d.get? p)

/-- The table after the dispatch: its rows' bytes, outside `drain`'s unstated bytes
(`DrainFrame`); the callee-saved registers are kept. -/
def AppendPost (k : RowKind) (chunkPtr : Nat → BitVec 64) (bytes : Nat → Nat → UInt8)
    (pos : Nat → Nat) (n S : Nat) (σ : RtState) (T : Nat) (lines : Nat → BitVec 64 × Nat)
    (m m' : MachineData) : Prop :=
  AppendBytes k chunkPtr bytes pos n (DrainFrame S σ T lines m) m.dmem m'.dmem ∧ Saved m m' ∧
    m'.df = false

theorem Consecutive.pos_zero_le {pos len : Nat → Nat} (hc : Consecutive pos len) (t : Nat) :
    pos 0 ≤ pos t := by
  cases t with
  | zero => exact Nat.le_refl _
  | succ t => have := hc.le (t := 0) (t' := t + 1) (by omega); omega

/-- A claim's footprint: its tasks' rows. -/
def appendW (k : RowKind) (chunkPtr : Nat → BitVec 64) (pos len : Nat → Nat) (n : Nat) :
    Claim → BitVec 64 → Prop :=
  regionsW (rangeReg (rowReg k chunkPtr) (pos n) pos (fun t ↦ pos t + len t)) n

/-- Memory that is the tasks in order outside `F` holds the table's rows there. -/
theorem appendBytes_of_tasksRun {k : RowKind} {chunkPtr : Nat → BitVec 64} {n : Nat}
    {cell : BitVec 64} {bytes : Nat → Nat → UInt8} {pos len : Nat → Nat}
    (hc : Consecutive pos len) (hr : RowsApart k chunkPtr (pos n) cell) {F : BitVec 64 → Prop}
    {d d' : DataMem}
    (h : ∀ p, ¬ F p → d'.get? p = (tasksRun (appendTask k chunkPtr bytes pos len n) n d).get? p) :
    AppendBytes k chunkPtr bytes pos n F d d' := by
  intro p hp
  rw [h p hp]
  obtain ⟨h1, h2⟩ := (rows_taskRegions hr bytes).rangeTasks_get? hc.disjoint n d p
  refine ⟨fun i hi0 hin hri ↦ ?_, fun hn ↦ ?_⟩
  · obtain ⟨t, htn, ht1, ht2⟩ := hc.covered n i hi0 hin
    rw [appendTask, h1 t htn i ht1 ht2 hin hri, get?_rowWrite, ite_eq_left hri]
  · exact h2 fun t htn e he1 he2 hen ↦ hn e (Nat.le_trans (hc.pos_zero_le t) he1) hen

/-- **A table's `Rows::append` dispatch**: under the pool's contract for race-free jobs and the
trampoline's contract (from the job's invariant `Inv`, which reads none of the rows the claims
write, and a stack apart from the job's bytes `J`), `drain`, entered with the job of `n` tasks
published, the counter at `0`, the invariant holding, the runtime's state and the workers' scratches
in place, the job's bytes and its stack off them (`OffRt`), and its stack apart from `J`, leaves the
table's rows `pos 0` to `pos n` as their bytes (`AppendPost`), where the tasks' ranges follow each
other and the rows are apart. `append_site_env` instantiates the invariant. -/
theorem append_site [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt S cell off) {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat}
    {T w0 n : Nat} {k : RowKind} {data vt : BitVec 64} {chunkPtr : Nat → BitVec 64}
    {bytes : Nat → Nat → UInt8} {pos len : Nat → Nat} (hc : Consecutive pos len)
    (hr : RowsApart k chunkPtr (pos n) cell) {Inv : DataMem → Prop} {J : BitVec 64 → Prop}
    (hinv : InvFrame Inv (appendW k chunkPtr pos len n))
    (hjob : JobSpec rt S T tbs off (appendJob k data vt n) cell Inv J (fun _ _ ↦ True) (appendEff k chunkPtr bytes pos len n)
      Eq (fun _ ↦ [])) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (appendJob k data vt n) cell 0 w0 m ∧ Inv m.dmem ∧
        RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, J p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ J p)
      (AppendPost k chunkPtr bytes pos n S σ T lines) := by
  have ht := (rows_taskRegions hr bytes).ranges hc.disjoint n
  intro m hP
  refine (regions_site hd rfl ht hinv hjob m hP).mono ?_
  refine fun _ hpo ↦ hpo.imp_left ?_
  rintro ⟨hpc, hsp, hpost, hsv⟩
  exact ⟨hpc, hsp, appendBytes_of_tasksRun hc hr hpost, hsv⟩

/-- **The inline path**: with fewer than two tasks or threads, `for_each` runs the closure on all
the tasks in the dispatcher (`RowSet::append` inlines it); where that run meets the closure's
contract on the claim `[0, n)` (`ClaimPost`, as `JobSpec`'s), it leaves the table's rows as the
dispatch does, outside the scratch stack and the memory the runtime may change. -/
theorem append_inline {S w n : Nat} {k : RowKind} {chunkPtr : Nat → BitVec 64} {cell : BitVec 64}
    {bytes : Nat → Nat → UInt8} {pos len : Nat → Nat} (hc : Consecutive pos len)
    (hr : RowsApart k chunkPtr (pos n) cell) {σ σ' : RtState} {T : Nat}
    {lines lines' : Nat → BitVec 64 × Nat} {m m' : MachineData}
    (h : ClaimPost S (appendEff k chunkPtr bytes pos len n) Eq σ σ' T lines lines' ⟨0, n, w⟩ m
      m') :
    AppendBytes k chunkPtr bytes pos n (RtFrame S σ σ' T lines lines' m) m.dmem
      m'.dmem ∧ Saved m m' ∧ m'.df = false := by
  obtain ⟨⟨d, rfl, hso⟩, hsv⟩ := h
  exact ⟨appendBytes_of_tasksRun hc hr fun p hp ↦ by rw [hso p hp, appendEff, regionsEff_whole], hsv⟩

/-- **A row after the dispatch**: its bytes, where they are outside the frame. -/
theorem AppendBytes.row {k : RowKind} {chunkPtr : Nat → BitVec 64} {bytes : Nat → Nat → UInt8}
    {pos : Nat → Nat} {n : Nat} {F : BitVec 64 → Prop} {d d' : DataMem}
    (h : AppendBytes k chunkPtr bytes pos n F d d') {i : Nat} (hi0 : pos 0 ≤ i) (hin : i < pos n)
    {b : Nat} (hb : b < k.size) (hf : ¬ F (rowAddr k chunkPtr i + BitVec.ofNat 64 b)) :
    d'.get? (rowAddr k chunkPtr i + BitVec.ofNat 64 b) = some (bytes i b) := by
  have hk : (rowAddr k chunkPtr i + BitVec.ofNat 64 b - rowAddr k chunkPtr i).toNat = b := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by have := k.size_le; cases k <;> simp [RowKind.size] at hb ⊢ <;> omega)
  rw [(h _ hf).1 i hi0 hin (by simp only [rowReg, InRange]; rw [hk]; exact hb), hk]

/-! ## The invariant -/

theorem RowKind.pcOff_add (k : RowKind) : k.pcOff + 4 ≤ k.size := by cases k <;> decide
theorem RowKind.brOff_add (k : RowKind) : k.brOff + 4 ≤ k.size := by cases k <;> decide

theorem toNat_add_ofNat_sub (a : BitVec 64) {x : Nat} (hx : x < 2 ^ 64) :
    (a + BitVec.ofNat 64 x - a).toNat = x := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hx

theorem add_ofNat_add_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- What the trampoline's accesses need of the layout, none of it memory: the words and buffers it
reads and the rows it writes do not wrap around, each row's chunk is one of the table's
(`i / 2^14 < chunks`, else the trampoline's bounds check panics), and the rows' indices fit a
register. The table's chunk allocation (`Rows::append` makes room before the dispatch) gives
them. -/
structure AppendFits (k : RowKind) (L : AppendLayout) : Prop where
  data : NoWrap L.data 8
  e : NoWrap L.e 16
  tv : NoWrap (L.tv + 8#64) 16
  dv : NoWrap (L.dv + 8#64) 16
  te : ∀ t < L.n, NoWrap (L.te t) 32
  cv : ∀ t < L.n, NoWrap (L.cv t + 8#64) 16
  dp : ∀ c < L.chunks, NoWrap (L.dp + BitVec.ofNat 64 (8 * c)) 8
  src : ∀ t < L.n, NoWrap (L.src t) (k.size * L.len t)
  offs : ∀ t < L.n, NoWrap (L.offs t) (4 * L.m t)
  rows : ∀ i, L.pos 0 ≤ i → i < L.pos L.n → NoWrap (rowAddr k L.chunkPtr i) k.size
  chunk : ∀ i, L.pos 0 ≤ i → i < L.pos L.n → i / 16384 < L.chunks
  pos : L.pos L.n < 2 ^ 64

/-- The job's invariant: the environment in place; the rows `pos 0` to `pos n` mapped and apart
from what the trampoline reads; the source chunks mapped; the source chunks and the offsets not
wrapping around (`AppendFits`). -/
structure AppendInv (k : RowKind) (L : AppendLayout) (d : DataMem) : Prop where
  env : AppendEnvAt k L d
  mapped : ∀ i, L.pos 0 ≤ i → i < L.pos L.n → Mapped d (rowAddr k L.chunkPtr i) k.size
  srcMapped : ∀ t < L.n, Mapped d (L.src t) (k.size * L.len t)
  srcFit : ∀ t < L.n, k.size * L.len t < 2 ^ 64
  offsFit : ∀ t < L.n, 4 * L.m t < 2 ^ 64
  fits : AppendFits k L
  apart : ∀ p, L.Reads k p → ∀ i, L.pos 0 ≤ i → i < L.pos L.n → ¬ rowReg k L.chunkPtr i p

/-! ### The layout from the allocation -/

/-- The `n` bytes from `a` lie in the live heap block `b`. -/
def InBlock (b : BitVec 64 × Nat) (a : BitVec 64) (n : Nat) : Prop :=
  b.1.toNat ≤ a.toNat ∧ a.toNat + n ≤ b.1.toNat + b.2

/-- **Where a table's dispatch's bytes are**, as `RowSet::append` allocates them before the
dispatch: each word, buffer and source chunk the trampoline reads in a live heap block, each of the
table's `chunks` chunks a live block of `2^14` rows (`Vec::with_capacity(CHUNK)`), as many chunks
as the rows to `pos n` fill (`resize_with(end.div_ceil(CHUNK))`), and the rows' count below
`2^64`. -/
structure AppendBlocks (k : RowKind) (L : AppendLayout) (σ : RtState) : Prop where
  data : ∃ b ∈ σ.live, InBlock b L.data 8
  e : ∃ b ∈ σ.live, InBlock b L.e 16
  tv : ∃ b ∈ σ.live, InBlock b (L.tv + 8#64) 16
  dv : ∃ b ∈ σ.live, InBlock b (L.dv + 8#64) 16
  te : ∀ t < L.n, ∃ b ∈ σ.live, InBlock b (L.te t) 32
  cv : ∀ t < L.n, ∃ b ∈ σ.live, InBlock b (L.cv t + 8#64) 16
  dp : ∃ b ∈ σ.live, InBlock b L.dp (8 * L.chunks)
  src : ∀ t < L.n, ∃ b ∈ σ.live, InBlock b (L.src t) (k.size * L.len t)
  offs : ∀ t < L.n, ∃ b ∈ σ.live, InBlock b (L.offs t) (4 * L.m t)
  chunk : ∀ c < L.chunks, (L.chunkPtr c, k.size * 16384) ∈ σ.live
  chunks : L.chunks = (L.pos L.n + 16384 - 1) / 16384
  pos : L.pos L.n < 2 ^ 64

theorem InBlock.noWrap {b : BitVec 64 × Nat} {a : BitVec 64} {n : Nat} (h : InBlock b a n)
    (hb : NoWrap b.1 b.2) : NoWrap a n := by
  unfold InBlock at h
  unfold NoWrap at *
  omega

theorem InBlock.mapped {d : DataMem} {b : BitVec 64 × Nat} {a : BitVec 64} {n : Nat}
    (h : InBlock b a n) (hb : Mapped d b.1 b.2) : Mapped d a n := fun i hi ↦ by
  unfold InBlock at h
  have e : a + BitVec.ofNat 64 i = b.1 + BitVec.ofNat 64 (a.toNat - b.1.toNat + i) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [e]
  exact hb _ (by omega)

theorem InBlock.sub {b : BitVec 64 × Nat} {a : BitVec 64} {n m : Nat} (h : InBlock b a n)
    (hm : m ≤ n) : InBlock b a m := by
  unfold InBlock at *
  omega

/-- A row is in its chunk's block. -/
theorem row_inBlock (k : RowKind) (chunkPtr : Nat → BitVec 64) (i : Nat)
    (hw : NoWrap (chunkPtr (i / 16384)) (k.size * 16384)) :
    InBlock (chunkPtr (i / 16384), k.size * 16384) (rowAddr k chunkPtr i) k.size := by
  have h1 : k.size * (i % 16384) + k.size ≤ k.size * 16384 := by
    have := Nat.mul_le_mul_left k.size (show i % 16384 + 1 ≤ 16384 by omega)
    rwa [Nat.mul_succ] at this
  unfold NoWrap at hw
  unfold InBlock rowAddr
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : k.size * (i % 16384) < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **The trampoline's layout facts from the allocation**: where the dispatch's bytes are live heap
blocks (`AppendBlocks`), and the live blocks are mapped and do not wrap (`LiveMapped`, which `RtAt`
gives), the layout fits (`AppendFits`) and the source chunks are mapped. -/
theorem AppendBlocks.fits {k : RowKind} {L : AppendLayout} {σ : RtState} {d : DataMem}
    (h : AppendBlocks k L σ) (hl : LiveMapped σ d) :
    AppendFits k L ∧ ∀ t < L.n, Mapped d (L.src t) (k.size * L.len t) := by
  have nw : ∀ {a : BitVec 64} {n : Nat}, (∃ b ∈ σ.live, InBlock b a n) → NoWrap a n :=
    fun ⟨b, hb, hi⟩ ↦ hi.noWrap (hl b hb).2.1
  have hchunk : ∀ i, L.pos 0 ≤ i → i < L.pos L.n → i / 16384 < L.chunks := fun i _ hi ↦ by
    rw [h.chunks]; omega
  refine ⟨⟨nw h.data, nw h.e, nw h.tv, nw h.dv, fun t ht ↦ nw (h.te t ht),
    fun t ht ↦ nw (h.cv t ht), fun c hc ↦ ?_, fun t ht ↦ nw (h.src t ht),
    fun t ht ↦ nw (h.offs t ht), fun i h0 hi ↦ ?_, hchunk, h.pos⟩, fun t ht ↦ ?_⟩
  · obtain ⟨b, hb, hi⟩ := h.dp
    refine (show InBlock b (L.dp + BitVec.ofNat 64 (8 * c)) 8 from ?_).noWrap (hl b hb).2.1
    have hw := (hl b hb).2.1
    unfold InBlock at *
    unfold NoWrap at hw
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  · have hc := h.chunk _ (hchunk i h0 hi)
    exact (row_inBlock k L.chunkPtr i (hl _ hc).2.1).noWrap (hl _ hc).2.1
  · obtain ⟨b, hb, hi⟩ := h.src t ht
    exact hi.mapped (hl b hb).1

/-- A run of bytes in a live block, at a nonzero address, has fewer than `2^64` bytes. -/
theorem InBlock.lt {b : BitVec 64 × Nat} {a : BitVec 64} {n : Nat} (h : InBlock b a n)
    (hw : NoWrap b.1 b.2) (h0 : b.1 ≠ 0) : n < 2 ^ 64 := by
  have : 0 < b.1.toNat := by
    rcases Nat.eq_zero_or_pos b.1.toNat with h' | h'
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h')) h0
    · exact h'
  unfold InBlock at h
  unfold NoWrap at hw
  omega

/-- **The job's invariant from the allocation**: the environment in place, the rows apart from what
the trampoline reads, and the dispatch's bytes in live heap blocks of a runtime whose live blocks
are mapped (`AppendBlocks`, `LiveMapped`). -/
theorem AppendInv.of_blocks {k : RowKind} {L : AppendLayout} {σ : RtState} {d : DataMem}
    (henv : AppendEnvAt k L d) (hb : AppendBlocks k L σ) (hl : LiveMapped σ d)
    (hap : ∀ p, L.Reads k p → ∀ i, L.pos 0 ≤ i → i < L.pos L.n → ¬ rowReg k L.chunkPtr i p) :
    AppendInv k L d := by
  obtain ⟨hf, hsrc⟩ := hb.fits hl
  have lt : ∀ {a : BitVec 64} {n : Nat}, (∃ b ∈ σ.live, InBlock b a n) → n < 2 ^ 64 :=
    fun ⟨b, hb', hi⟩ ↦ hi.lt (hl b hb').2.1 (hl b hb').2.2.1
  refine ⟨henv, fun i h0 hi ↦ ?_, hsrc, fun t ht ↦ lt (hb.src t ht), fun t ht ↦ lt (hb.offs t ht),
    hf, hap⟩
  have hc := hb.chunk _ (hf.chunk i h0 hi)
  exact (row_inBlock k L.chunkPtr i (hl _ hc).2.1).mapped (hl _ hc).1

/-- The job's bytes, which the trampoline's stack must not hold: what it reads and the rows it
writes. -/
def AppendLayout.J (k : RowKind) (L : AppendLayout) (p : BitVec 64) : Prop :=
  L.Reads k p ∨ ∃ i, L.pos 0 ≤ i ∧ i < L.pos L.n ∧ rowReg k L.chunkPtr i p

theorem AppendLayout.reads_word {k : RowKind} {L : AppendLayout} {a : BitVec 64} (ha : L.words a)
    {i : Nat} (hi : i < 8) : L.Reads k (a + BitVec.ofNat 64 i) :=
  .inl ⟨a, ha, by simp only [InRange]; rw [toNat_add_ofNat_sub a (by omega)]; exact hi⟩

theorem AppendLayout.reads_src {k : RowKind} {L : AppendLayout} {t j b : Nat} (ht : t < L.n)
    (hj : j < L.len t) (hb : b < k.size) (hfit : k.size * L.len t < 2 ^ 64) :
    L.Reads k (L.srcRow k t j + BitVec.ofNat 64 b) := by
  have hlt : k.size * j + b < k.size * L.len t := by
    have := Nat.mul_le_mul_left k.size (show j + 1 ≤ L.len t by omega)
    rw [Nat.mul_succ] at this; omega
  refine .inr ⟨t, ht, .inl ?_⟩
  simp only [InRange, AppendLayout.srcRow]
  rw [add_ofNat_add_ofNat, toNat_add_ofNat_sub _ (by omega)]
  exact hlt

theorem AppendLayout.reads_offs {k : RowKind} {L : AppendLayout} {t pc i : Nat} (ht : t < L.n)
    (hpc : pc < L.m t) (hi : i < 4) (hfit : 4 * L.m t < 2 ^ 64) :
    L.Reads k (L.offs t + BitVec.ofNat 64 (4 * pc) + BitVec.ofNat 64 i) := by
  refine .inr ⟨t, ht, .inr ?_⟩
  simp only [InRange]
  rw [add_ofNat_add_ofNat, toNat_add_ofNat_sub _ (by omega)]
  omega

/-- **The environment survives** a change of memory that keeps what the trampoline reads. -/
theorem AppendEnvAt.of_agree {k : RowKind} {L : AppendLayout} {d d' : DataMem}
    (h : AppendEnvAt k L d) (hs : ∀ t < L.n, k.size * L.len t < 2 ^ 64)
    (ho : ∀ t < L.n, 4 * L.m t < 2 ^ 64) (hag : ∀ p, L.Reads k p → d'.get? p = d.get? p) :
    AppendEnvAt k L d' := by
  have hw : ∀ {a v}, L.words a → WordAt d a 8 v → WordAt d' a 8 v := fun ha hv ↦
    hv.of_agree fun i hi ↦ hag _ (AppendLayout.reads_word ha hi)
  have hwt : ∀ {t a v}, t < L.n → (a = L.te t ∨ a = L.te t + 8#64 ∨ a = L.te t + 16#64 ∨
      a = L.te t + 24#64 ∨ a = L.cv t + 8#64 ∨ a = L.cv t + 16#64) →
      WordAt d a 8 v → WordAt d' a 8 v := fun ht ha ↦
    hw (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, ht, ha⟩))))))))
  refine
    { data := hw (.inl rfl) h.data
      tasks := hw (.inr (.inl rfl)) h.tasks
      dst := hw (.inr (.inr (.inl rfl))) h.dst
      tasksBuf := hw (.inr (.inr (.inr (.inl rfl)))) h.tasksBuf
      tasksLen := hw (.inr (.inr (.inr (.inr (.inl rfl))))) h.tasksLen
      dstBuf := hw (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))) h.dstBuf
      dstLen := hw (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))) h.dstLen
      chunk := fun c hc ↦
        hw (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨c, hc, rfl⟩)))))))) (h.chunk c hc)
      taskChunk := fun t ht ↦ hwt ht (.inl rfl) (h.taskChunk t ht)
      taskOffs := fun t ht ↦ hwt ht (.inr (.inl rfl)) (h.taskOffs t ht)
      taskM := fun t ht ↦ hwt ht (.inr (.inr (.inl rfl))) (h.taskM t ht)
      taskPos := fun t ht ↦ hwt ht (.inr (.inr (.inr (.inl rfl)))) (h.taskPos t ht)
      srcBuf := fun t ht ↦ hwt ht (.inr (.inr (.inr (.inr (.inl rfl))))) (h.srcBuf t ht)
      srcLen := fun t ht ↦ hwt ht (.inr (.inr (.inr (.inr (.inr rfl))))) (h.srcLen t ht)
      rows := fun t ht j hj ↦ ?_ }
  obtain ⟨pc, br, off, hpc, hbr, hlt, hoff, hb⟩ := h.rows t ht j hj
  refine ⟨pc, br, off, hpc.of_agree fun i hi ↦ hag _ ?_, hbr.of_agree fun i hi ↦ hag _ ?_, hlt,
    hoff.of_agree fun i hi ↦ hag _ (AppendLayout.reads_offs ht hlt hi (ho t ht)), fun b hb' ↦ ?_⟩
  · rw [add_ofNat_add_ofNat]
    exact AppendLayout.reads_src ht hj (by have := k.pcOff_add; omega) (hs t ht)
  · rw [add_ofNat_add_ofNat]
    exact AppendLayout.reads_src ht hj (by have := k.brOff_add; omega) (hs t ht)
  · rw [hb b hb', hag _ (AppendLayout.reads_src ht hj hb' (hs t ht))]

/-- **The invariant reads no row a claim writes.** -/
theorem appendInv_frame {k : RowKind} {L : AppendLayout} (hc : Consecutive L.pos L.len) :
    InvFrame (AppendInv k L) (appendW k L.chunkPtr L.pos L.len L.n) := by
  refine invFrame_of_apart (U := L.Reads k) (fun d d' h hk hag ↦ ?_) (fun d h t _ p hp ↦ ?_)
  · exact ⟨h.env.of_agree h.srcFit h.offsFit hag,
      fun i h0 hi j hj ↦ hk _ (h.mapped i h0 hi j hj),
      fun t ht j hj ↦ hk _ (h.srcMapped t ht j hj), h.srcFit, h.offsFit, h.fits, h.apart⟩
  · rintro ⟨e, he1, he2, hen, hr⟩
    exact h.apart p hp e (Nat.le_trans (hc.pos_zero_le t) he1) hen hr

/-- **A table's `Rows::append` dispatch, from its environment**: `append_site` with the job's
invariant `AppendInv` (the environment in place, the rows mapped and apart from what the trampoline
reads) and the job's bytes `AppendLayout.J`. -/
theorem append_site_env [Host] {rt : Runtime} {S off : Nat} {cell : BitVec 64}
    (hd : DrainSpecRaceFree rt S cell off) {σ : RtState} {tbs : Nat → BitVec 64}
    {lines : Nat → BitVec 64 × Nat}
    {T w0 : Nat} {k : RowKind} {vt : BitVec 64} {L : AppendLayout} (hc : Consecutive L.pos L.len)
    (hr : RowsApart k L.chunkPtr (L.pos L.n) cell)
    (hjob : JobSpec rt S T tbs off (appendJob k L.data vt L.n) cell (AppendInv k L) (L.J k)
      (fun _ _ ↦ True) (appendEff k L.chunkPtr L.bytes L.pos L.len L.n) Eq (fun _ ↦ [])) :
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre S T (appendJob k L.data vt L.n) cell 0 w0 m ∧ AppendInv k L m.dmem ∧
        RtAt rt σ m.dmem ∧ TlsScratch σ T tbs off lines m.dmem ∧
        (∀ p, L.J k p ∨ scratchRet m (S + drainFrame) p → OffRt σ T tbs off lines p) ∧
        ∀ p, scratchRet m (S + drainFrame) p → ¬ L.J k p)
      (AppendPost k L.chunkPtr L.bytes L.pos L.n S σ T lines) :=
  append_site hd hc hr (appendInv_frame hc) hjob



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
    {chunkPtr : Nat → BitVec 64} {S T : Nat} {σ : RtState} {lines : Nat → BitVec 64 × Nat}
    {m m' : MachineData}
    (h : AppendPost k chunkPtr
      (fun i ↦ enc (Rows.rowAt (Rows.blocks parts rows) r.len i))
      (Rows.taskPos (Rows.tasksOf r.len (Rows.blocks parts rows))
        (r.len + Rows.total (Rows.blocks parts rows)))
      (Rows.tasks r.len parts rows).1.size S σ T lines m m')
    {cs π : List Claim} (ht : Tiles T 0 (Rows.tasks r.len parts rows).1.size cs)
    (hr : Reorder cs π) {i b : Nat} (hi0 : r.len ≤ i)
    (hin : i < r.len + Rows.total (Rows.blocks parts rows)) (hb : b < k.size)
    (hf : ¬ DrainFrame S σ T lines m (rowAddr k chunkPtr i + BitVec.ofNat 64 b)) :
    m'.dmem.get? (rowAddr k chunkPtr i + BitVec.ofNat 64 b) =
      some (enc (Rows.view ((Rows.tasks r.len parts rows).1.foldl Rows.runTask
        (Rows.capacity r.chunks (Rows.tasks r.len parts rows).2)) i) b)

Proof: `AppendBytes.row` of `h.1` (with `tasks_consecutive` for `pos 0 = r.len` and `pos n`), then
`append_pool_capacity r parts rows ht hr` rewrites the in-order view to the tiled run, which
`traceAppend_deterministic` (with `tasks_consecutive`) evaluates to `rowAt` on `[r.len, pos n)`.
-/

end ProverAsm.Runtime
