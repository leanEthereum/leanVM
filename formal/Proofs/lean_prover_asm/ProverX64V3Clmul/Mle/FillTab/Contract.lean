module

public import ProverX64V3Clmul.Mle.FillDbl.Contract
public import ProverX64V3Clmul.Mle.FillTab.Exec
public import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Runtime.Publish
public import ProverAsm.Runtime.Sites.FillEqTableSite
public import ProverX64V3Clmul.Runtime.Live
public import ProverAsm.Runtime.Hole
public import ProverAsm.Runtime.BarFix

/-!
# `fill_eq_table`'s contract (x86-64)

`fill_eq_table(r, out)` (`primitives::multilinear`, the seed `ONE` inlined): `r` at RDI with its
length `n` in RSI, `out` at RDX with its length `2^n` in RCX. Below `2^16` entries it is
`fill_eq_doubling` (a tail jump). Above, it allocates `low` (`2^10` entries, `fill_eq_doubling` on
`r`'s first ten coordinates) and `high` (`2^(n - 10)` entries, `fill_eq_table` on the others), and
dispatches `out[h·2^10 + l] = high[h]·low[l]` on the pool (`fillJob`), then frees both.

The dispatch reads the thread's and the pool's shared memory (`Disp`, `DispAt`): `TOPOLOGY`
(`num_threads()` is `T`), `IN_TASK` (at `tb` plus the `tls_index`'s offset word `dtp` plus its `@DTPOFF`),
`WORKER_ID` (at `cell`, worker `w0`), with `T ≥ 2` the pool at `p` (`PoolPre`), the workers'
scratches (`TlsScratch`), the closure's vtable's `call` slot and the trampoline's constant. It may write the
pool's memory, `IN_TASK` and the workers' scratch lines (`dispW`), and hands them to the runtime
(its `drain` may).

`FillTabPre rt S Sc σ X lines r`: the runtime's precondition with `S` bytes below the entry's
RSP, `240` per level of the recursion (the frame and its return address) and `Sc` for the callees
(`malloc`, `free`, `__tls_get_addr`, the futex wake, `drain`); RSP `8` modulo `16`; `r` and `out`
(`2^n` entries) data memory apart from the stack, the runtime's memory, its GOT, the dispatch's
shared memory, and each other; `fill_eq_doubling`'s constants; `DispAt`.

`FillTabPost`: `out[x] = eq(r, x)`; the callee-saved registers kept, and mapped memory but the
runtime's and the scratches' old lines, which `free` may unmap (`SavedOff`); the
runtime's effect a `Frame` that writes the stack, `out` and `dispW`, and hands the scratches' lines
to the runtime; the live blocks of at least one byte kept but the scratches' lines; the scratches' new lines
in the memory the runtime could change (`RtMem`); `DispAt` again; a worker may have started, and then the workers' array is as `CallSince` says; no block
newly live but the scratches' new lines (`NewLiveIn … []`: `low` and `high` are freed, and the
dispatch's claims keep the live blocks); the hole left alone (`HoleKept`).
-/

namespace ProverX64V3Clmul.Mle.FillTab

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Mle.EqEval (EAt EsAt spillWord)
open ProverX64V3Clmul.Mle.FillDbl (oneConst spill32 spill16 spill32Word)
open ProverX64V3Clmul.KeccakGkr (Frame)

@[expose] public section

/-- A level's stack: six pushes, `184` bytes of locals, the return address. -/
def levelBytes : Nat := 240

/-- The stack below the entry's RSP that `fill_eq_table` on `n` coordinates uses, its callees
`Sc`: `240` per level (the frame is pushed before the size is tested), then the callees'
(`fill_eq_doubling`'s `160` among them). -/
def stackFor (n Sc : Nat) : Nat := levelBytes * (n / 10 + 1) + Sc

/-- The `call` slot of the job's vtable, the one word of it the dispatch reads (`drain`'s
`movq 40(%r13), %r13`). -/
def vtSlot [Kraken.Labels] : BitVec 64 := addrOf vtLabel + BitVec.ofNat 64 vtableCall

/-- **The dispatch's parameters**, the same at every level: `T` threads, the pool at `p` with its
workers at `wp`, the threads' records `thr` (`RtState.thr`), the dispatching thread's block of thread-local storage `tb`, the `tls_index`'s offset word
`dtp` (`IN_TASK` at `tb + dtp + @DTPOFF`), `WORKER_ID` at `cell` holding `w0`, the workers' blocks `tbs` and `SCRATCH`'s
`@DTPOFF` `off`. -/
structure Disp where
  T : Nat
  p : BitVec 64
  wp : BitVec 64
  tb : BitVec 64
  dtp : Nat
  cell : BitVec 64
  w0 : Nat
  tbs : Nat → BitVec 64
  off : Nat
  thr : Nat → BitVec 64

namespace Disp

variable [Kraken.Labels]

/-- `IN_TASK`'s address: `__tls_get_addr`'s result on the `tls_index` (the thread's block plus the
index's offset word `dtp`), plus `IN_TASK`'s `@DTPOFF`. -/
def it (X : Disp) : BitVec 64 := X.tb + BitVec.ofNat 64 X.dtp + addrOf inTaskDtpoffLabel

/-- **What the pool's threads may write when no claim runs**, but the workers' array: the records and what a worker's start
writes (`LateMem`, of a runtime state with the records `thr`). -/
def Late (X : Disp) (q : BitVec 64) : Prop :=
  LateMem ⟨fun _ ↦ False, [], X.tbs, X.thr, fun _ ↦ 0⟩ X.T X.tbs q

/-- With `T ≥ 2`, the pool's memory and what its threads may write when no claim runs. -/
abbrev PoolW (X : Disp) (d : DataMem) (q : BitVec 64) : Prop :=
  2 ≤ X.T ∧ (PoolMem X.p X.wp X.T d q ∨ X.Late q)

/-- **The bytes the dispatch may write**: with `T ≥ 2` the pool's memory and its threads', `IN_TASK`, and the
workers' scratch lines. -/
def W (X : Disp) (lines : Nat → BitVec 64 × Nat) (d : DataMem) (q : BitVec 64) : Prop :=
  X.PoolW d q ∨ InRange X.it 1 q ∨
    ∃ i < X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q

/-- **The threads' own bytes** (`WorkerMem`, of a runtime state with the records `thr`): the records of the workers that have
started, each worker's `WORKER_ID`, and with two threads what a worker's start writes. -/
def Work (X : Disp) (d : DataMem) (q : BitVec 64) : Prop :=
  WorkerMem ⟨fun _ ↦ False, [], X.tbs, X.thr, fun _ ↦ 0⟩ X.wp X.T X.tbs d q

/-- **The bytes that the pool's threads may write at any time in a dispatch**: the pool's memory, the records of the workers
that have started, and what a worker's start writes. -/
def Bar (X : Disp) (d : DataMem) (q : BitVec 64) : Prop :=
  PoolMem X.p X.wp X.T d q ∨
    (∃ i < X.T, 2 ≤ X.T ∧ 0 < i ∧ WordAt d (onceAddr X.wp i) 4 0 ∧ InRange (threadOf d X.wp i) threadBytes q) ∨
    (2 ≤ X.T ∧ StartMem ⟨fun _ ↦ False, [], X.tbs, X.thr, fun _ ↦ 0⟩ X.T X.tbs q)

/-- `Work`, and with two threads the words that only the threads' code reads (`ThreadRo`). -/
abbrev WorkRo (X : Disp) (d : DataMem) (q : BitVec 64) : Prop :=
  X.Work d q ∨ (2 ≤ X.T ∧ ThreadRo q)

/-- **The dispatch's shared bytes**: what it writes (`W`), the statics, `WORKER_ID`, the
`tls_index`, the workers' `SCRATCH` cells, the vtable's `call` slot, the trampoline's constant and the threads' (`WorkRo`). -/
def Shared (X : Disp) (lines : Nat → BitVec 64 × Nat) (d : DataMem) (q : BitVec 64) : Prop :=
  X.W lines d q ∨ PubBytes X.it X.cell q ∨ InRange (addrOf inTaskTlsIndexLabel) 16 q ∨
    (∃ i < X.T, InRange (scratchCell (X.tbs i) X.off) scratchCellBytes q) ∨
    InRange vtSlot 8 q ∨ InRange (addrOf fillConst) 32 q ∨ X.WorkRo d q

/-- **The dispatch's shared bytes but the scratches' lines**: the pool's memory, `IN_TASK`, the
statics, `WORKER_ID`, the `tls_index`, the workers' `SCRATCH` cells, the vtable's `call` slot and
the constant. -/
def Fixed (X : Disp) (d : DataMem) (q : BitVec 64) : Prop :=
  (2 ≤ X.T ∧ PoolMem X.p X.wp X.T d q) ∨ InRange X.it 1 q ∨ PubBytes X.it X.cell q ∨
    InRange (addrOf inTaskTlsIndexLabel) 16 q ∨
    (∃ i < X.T, InRange (scratchCell (X.tbs i) X.off) scratchCellBytes q) ∨
    InRange vtSlot 8 q ∨ InRange (addrOf fillConst) 32 q ∨ X.WorkRo d q

end Disp

/-- **The dispatch's shared memory** in `d`, the runtime at `σ`, the workers' scratches holding
`lines`: the thread's (`PubPre`), with two threads the pool's (`PoolPre`), the workers' scratches,
`IN_TASK`'s `tls_index`, the vtable's `call` slot and the trampoline's constant, all of it data
memory, none of it the runtime's, and none of it but the workers' `SCRATCH` cells a GOT slot's. -/
structure DispAt [Kraken.Labels] (X : Disp) (σ : RtState) (lines : Nat → BitVec 64 × Nat)
    (d : DataMem) : Prop where
  pub : PubPre X.T X.it X.cell X.w0 σ d
  pool : 2 ≤ X.T → PoolPre X.p X.wp X.T X.it X.cell σ d
  tls : TlsScratch σ X.T X.tbs X.off lines d
  tlsIdx : WordAt d (addrOf inTaskTlsIndexLabel + 8#64) 8 X.dtp ∧
    Mapped d (addrOf inTaskTlsIndexLabel) 16 ∧ NoWrap (addrOf inTaskTlsIndexLabel) 16
  /-- The vtable's `call` slot holds the trampoline (the dispatch reads no other word of it). -/
  vt : VtableSlotAt d (addrOf vtLabel) vtableCall (Kraken.label! fillTrampoline)
  const : WordAt d (addrOf fillConst) 32 fillConstWord ∧ (addrOf fillConst).toNat % 32 = 0 ∧
    NoWrap (addrOf fillConst) 32
  own : ∀ q, X.Shared lines d q → ¬ σ.own q ∧
    ((∀ i < X.T, ¬ InRange (scratchCell (X.tbs i) X.off) scratchCellBytes q) → GotApart q 1)
  mapped : ∀ q, X.Shared lines d q → (d.get? q).isSome
  /-- The static bytes are apart from what the dispatch writes. -/
  apart : ∀ q, X.W lines d q → ¬ Statics q ∧ ¬ InRange X.cell 8 q ∧
    ¬ InRange (addrOf inTaskTlsIndexLabel) 16 q ∧
    (∀ i < X.T, ¬ InRange (scratchCell (X.tbs i) X.off) scratchCellBytes q) ∧
    ¬ InRange vtSlot 8 q ∧ ¬ InRange (addrOf fillConst) 32 q
  /-- The scratches' lines (heap blocks) are apart from the rest of the shared bytes. -/
  linesApart : ∀ i < X.T, ∀ q, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q →
    ¬ X.Fixed d q
  /-- The trampoline's constant is in no worker's `SCRATCH` cell. -/
  constCell : ∀ i < X.T, ∀ j < 32,
    ¬ InRange (scratchCell (X.tbs i) X.off) scratchCellBytes (addrOf fillConst + BitVec.ofNat 64 j)
  /-- The workers' `SCRATCH` cells are apart from the GOT slots (`drain`'s and the trampoline's contracts take it). -/
  cellsGot : CellsGot X.T X.tbs X.off
  thr : σ.thr = X.thr
  /-- The dispatcher is worker `0`, its `WORKER_ID` in its block. -/
  w0E : X.w0 = 0
  cellE : X.cell = X.tbs 0 + addrOf workerIdDtpoffLabel
  /-- The trampoline's constant is none of the threads' own bytes. -/
  constWork : ∀ j < 32, ¬ X.Work d (addrOf fillConst + BitVec.ofNat 64 j)
  /-- No worker's `SCRATCH` cell holds a byte that a dispatch reads or that is a thread's own. -/
  cellsApart : ∀ i < X.T, ∀ q, InRange (scratchCell (X.tbs i) X.off) scratchCellBytes q →
    ¬ PubBytes X.it X.cell q ∧ ¬ InRange vtSlot 8 q ∧ ¬ X.Work d q
  /-- No worker's `WORKER_ID` is where the pool's threads write. -/
  ids : ∀ q, X.Bar d q → ∀ i < X.T, ¬ InRange (X.tbs i + addrOf workerIdDtpoffLabel) 8 q
  /-- `IN_TASK` is not where a worker writes when no claim runs. -/
  itLate : 2 ≤ X.T → ¬ X.Late X.it

/-- **What a dispatch needs of the pool besides `DispAt`**: the pool ready (`PoolReady`), what a worker's start writes and reads in its place
(`StartReady`), and the words that only the threads' code reads off `IN_TASK` and the `SCRATCH` cells. -/
structure Disp.There [Kraken.Labels] (X : Disp) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (d : DataMem) : Prop where
  itE : X.it = X.tbs 0 + addrOf inTaskDtpoffLabel
  ready : ProverAsm.Statement.Commit.X64.PoolReady σ X.T X.p X.wp X.cell ⟨X.tbs, X.off, lines⟩ d
  start : StartReady σ X.T X.tbs d
  itRo : ¬ ThreadRo X.it
  cellRo : ∀ i < X.T, ∀ q, InRange (scratchCell (X.tbs i) X.off) scratchCellBytes q → ¬ ThreadRo q
  /-- The trampoline's constant is none of the statics and not `WORKER_ID`. -/
  constRo : ∀ q, InRange (addrOf fillConst) 32 q → ¬ Statics q ∧ ¬ InRange X.cell 8 q

/-- **A byte the dispatch writes is none of the runtime's or a GOT slot's.** -/
theorem DispAt.own_W [Kraken.Labels] {X : Disp} {σ : RtState} {lines : Nat → BitVec 64 × Nat}
    {d : DataMem} (h : DispAt X σ lines d) {q : BitVec 64} (hq : X.W lines d q) :
    ¬ σ.own q ∧ GotApart q 1 :=
  ⟨(h.own q (.inl hq)).1, (h.own q (.inl hq)).2 (h.apart q hq).2.2.2.1⟩

/-- **A byte of the trampoline's constant is none of the runtime's or a GOT slot's.** -/
theorem DispAt.own_const [Kraken.Labels] {X : Disp} {σ : RtState} {lines : Nat → BitVec 64 × Nat}
    {d : DataMem} (h : DispAt X σ lines d) {j : Nat} (hj : j < 32) :
    ¬ σ.own (addrOf fillConst + BitVec.ofNat 64 j) ∧ GotApart (addrOf fillConst + BitVec.ofNat 64 j) 1 :=
  have hs : X.Shared lines d (addrOf fillConst + BitVec.ofNat 64 j) :=
    .inr (.inr (.inr (.inr (.inr (.inl (Runtime.inRange_add (by decide) hj))))))
  ⟨(h.own _ hs).1, (h.own _ hs).2 fun i hi ↦ h.constCell i hi j hj⟩

/-- `n` bytes at `a` the function reads or writes, from `m`'s call with `S` bytes of stack: data
memory, not wrapping, none of the stack's or the return address's, apart from the runtime's memory,
its GOT, and the dispatch's shared bytes. Bytewise, so `0` bytes at any address are an area. -/
def Area [Kraken.Labels] (S : Nat) (σ : RtState) (X : Disp) (lines : Nat → BitVec 64 × Nat)
    (m : MachineData) (a : BitVec 64) (n : Nat) : Prop :=
  Mapped m.dmem a n ∧ NoWrap a n ∧ (∀ i < n, ¬ scratchRet m S (a + BitVec.ofNat 64 i)) ∧
    GotApart a n ∧ ∀ i < n, ¬ σ.own (a + BitVec.ofNat 64 i) ∧ ¬ X.Shared lines m.dmem (a + BitVec.ofNat 64 i)

/-- **A read-only area**: `n` bytes at `a` the function only reads, as `Area` but apart only from what the dispatch
writes (`X.W`), not from the rest of its shared bytes. The linker merges equal constants, and folds a constant into a
longer one that holds its bytes: `.LCPI758_0` (`spill32`) and `.LCPI759_0` (`fillConst`, the trampoline's constant,
a shared byte) are one object in the linked prover, and a 16-byte table may sit inside a 32-byte one. The function and
the dispatch only read both, so a read-only constant needs only to be apart from the dispatch's writes. -/
def AreaRo [Kraken.Labels] (S : Nat) (σ : RtState) (X : Disp) (lines : Nat → BitVec 64 × Nat)
    (m : MachineData) (a : BitVec 64) (n : Nat) : Prop :=
  Mapped m.dmem a n ∧ NoWrap a n ∧ (∀ i < n, ¬ scratchRet m S (a + BitVec.ofNat 64 i)) ∧
    GotApart a n ∧ ∀ i < n, ¬ σ.own (a + BitVec.ofNat 64 i) ∧ ¬ X.W lines m.dmem (a + BitVec.ofNat 64 i)

/-- An area is a read-only area. -/
theorem Area.ro [Kraken.Labels] {S : Nat} {σ : RtState} {X : Disp} {lines : Nat → BitVec 64 × Nat}
    {m : MachineData} {a : BitVec 64} {n : Nat} (h : Area S σ X lines m a n) : AreaRo S σ X lines m a n :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun i hi ↦ ⟨(h.2.2.2.2 i hi).1, fun hw ↦ (h.2.2.2.2 i hi).2 (.inl hw)⟩⟩

/-- **`fill_eq_table`'s precondition.** -/
structure FillTabPre [Kraken.Labels] (rt : Runtime) (S Sc : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (r : List E) (m : MachineData) : Prop where
  rt : RtPre rt S σ m
  df : m.df = false
  rsp16 : (rspOf m).toNat % 16 = 8
  hS : stackFor r.length Sc ≤ S
  hSc : 160 ≤ Sc
  rsi : reg m .rsi = BitVec.ofNat 64 r.length
  rcx : reg m .rcx = BitVec.ofNat 64 (2 ^ r.length)
  rAt : EsAt m.dmem (reg m .rdi) r
  rA : Area S σ X lines m (reg m .rdi) (24 * r.length)
  out : Area S σ X lines m (reg m .rdx) (24 * 2 ^ r.length)
  apOR : 0 < r.length → Apart (reg m .rdx) (24 * 2 ^ r.length) (reg m .rdi) (24 * r.length)
  one : WordAt m.dmem (addrOf oneConst) 16 1
  oneA : AreaRo S σ X lines m (addrOf oneConst) 16
  s32 : WordAt m.dmem (addrOf spill32) 32 spill32Word
  s32Al : (addrOf spill32).toNat % 32 = 0
  s32A : AreaRo S σ X lines m (addrOf spill32) 32
  s16 : WordAt m.dmem (addrOf spill16) 16 spillWord
  s16Al : (addrOf spill16).toNat % 16 = 0
  s16A : AreaRo S σ X lines m (addrOf spill16) 16
  apOConst : Apart (reg m .rdx) (24 * 2 ^ r.length) (addrOf oneConst) 16 ∧
    Apart (reg m .rdx) (24 * 2 ^ r.length) (addrOf spill32) 32 ∧
    Apart (reg m .rdx) (24 * 2 ^ r.length) (addrOf spill16) 16
  disp : DispAt X σ lines m.dmem
  /-- The stack is none of the dispatch's shared bytes. -/
  stack : ∀ q, scratchRet m S q → ¬ X.Shared lines m.dmem q
  /-- With two threads, the pool ready for the dispatch. -/
  there : 2 ≤ X.T → X.There σ lines m.dmem

/-- **`fill_eq_table`'s postcondition.** -/
def FillTabPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (X : Disp)
    (lines : Nat → BitVec 64 × Nat) (r : List E) (m m' : MachineData) : Prop :=
  let out := reg m .rdx
  SavedOff (RtMem σ X.T lines m.dmem) m m' ∧ m'.df = false ∧ HoleKept m m' ∧
    (∀ x < 2 ^ r.length, EAt m'.dmem (out + BitVec.ofNat 64 (24 * x)) (ProverAsm.Mle.eqWeight r x)) ∧
    ∃ (σ' : RtState) (lines' : Nat → BitVec 64 × Nat),
      Frame rt σ σ' (fun q ↦ scratch m S q ∨ InRange out (24 * 2 ^ r.length) q ∨ X.W lines m.dmem q)
        (fun q ↦ ∃ i < X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q) m m' ∧
      (∀ b ∈ σ.live, 0 < b.2 → (∀ i < X.T, b ≠ lineBlock (lines i)) → b ∈ σ'.live) ∧
      (∀ i < X.T, ∀ q, InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 q →
        RtMem σ X.T lines m.dmem q) ∧
      DispAt X σ' lines' m'.dmem ∧
      (2 ≤ X.T → CallSince X.T X.p X.wp [] σ lines m.dmem σ' lines' m'.dmem) ∧
      NewLiveIn σ σ' X.T lines lines' []

/-- **`fill_eq_table`'s contract**: for every runtime state, workers' scratches and `r`. -/
def FillTabSpec [Host] (rt : Runtime) (Sc : Nat) (X : Disp) : Prop :=
  ∀ S σ lines r, SpecOrStop (Kraken.label! Field.MultilinearFillEqTable.entryLabel)
    (FillTabPre rt S Sc σ X lines r) (FillTabPost rt S σ X lines r)

end

end ProverX64V3Clmul.Mle.FillTab
