module

public import ProverX64V3Clmul.Pool.Basic
public import ProverX64V3Clmul.Pool.Fixups.States
public import ProverX64V3Clmul.Runtime.Publish
public import ProverX64V3Clmul.Trace.Common
public import Elf.X64.Sym.Walk
public import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsRun
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import ProverAsm.Runtime.FinishSite

/-!
# The dispatches of `segments::run`: the lock and the release (x86-64)

`segments::run` dispatches three times (the segments, and `finish`'s fixups and counts), with one code shape: `POOL`'s test, the dispatch lock taken, the job's words written, up to the store that opens the
dispatch (`LockCode`); and, from the end of the wait, the panic lock taken, no payload, both locks released (`UnlockCode`). They differ in their
directives, in the frame's words that hold the lock's address (`lo`) and the job's environment (`ed`), in the job's vtable, in where the task count is,
and in the payload's jump. Each pass gives its walks
(`Fix.fixLock`, `Fix.fixUnlock`, `cntLock`, `cntUnlock`).

Region 0 is `run`'s frame from `R - 8`, so the frame's word at `R + o` is `load 0 (o + 8)`.
-/

namespace ProverX64V3Clmul.Pool.FinishCall

open NativeRustcX64 NativeRustcX64.Sym
open ProverX64V3Clmul.Execute.SegmentsRun
open ProverX64V3Clmul.Runtime (wroteAt)
open ProverAsm.Runtime (poolLabel globalPanicCountLabel)
open ProverX64V3Clmul.Trace (writesIn)

@[expose] public section

/-- `POOL`'s test: region 0 the frame, region 1 `POOL`'s 12 bytes, region 2 `GLOBAL_PANIC_COUNT`
(both read-only), region 3 the pool (`POOL`'s word). -/
def lockS : SState :=
  initRo [1, 2] [2456, 12, 8, 640] [(.rsp, .ptr 0 8)] [(poolLabel, 1), (globalPanicCountLabel, 2)]
    [] [(.load 1 0 8, 3, 0)]

/-- At the end of the wait, RBP the pool, R13 the dispatch lock's flag `0`, the dispatch lock's address the frame's word at `lo`: region 0
the frame, region 1 the pool, region 2 `GLOBAL_PANIC_COUNT` (read-only). -/
def unlockS (lo : Nat) : SState := initRo [2] [2456, 640, 8] [(.rsp, .ptr 0 8), (.rbp, .ptr 1 0), (.r13, .lit 0)]
  [(globalPanicCountLabel, 2)] [] [(.load 0 (lo + 8) 8, 1, 536)]

/-! ## The lock and the job's words -/

/-- `POOL` not initialized. -/
def cPool : SBool := (SBool.cmp .eq .W32 (.bin .and .W32 (.load 1 8 4) (.load 1 8 4)) (.lit 0)).not

/-- A panic in progress. -/
def cGpc : SBool :=
  (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.load 2 0 8) (.lit 1))
    (.bin .shl .W64 (.load 2 0 8) (.lit 1))) (.lit 0)).not

/-- The lock free (its word `0`). -/
def cLock : SBool := .cmp .eq .W32 (.lit 0) (.load 3 536 4)

/-- The lock poisoned. -/
def cPoison : SBool :=
  (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.load 3 540 1))
    (.un (.zext .W8) .W32 (.load 3 540 1))) (.lit 0)).not

/-- What the lock's walk writes: the counters, the job's words (data the frame's `ed`, the vtable `vt`, `nS` tasks), the lock, the lock's address in
the frame at `lo`. -/
def jobMem (lo ed : Nat) (vt : Label) (nS : Sym) : List Write :=
  [⟨3, 384, 8, .lit 0⟩, ⟨3, 128, 8, .lit 0⟩, ⟨3, 528, 8, nS⟩, ⟨3, 520, 8, .label vt⟩,
    ⟨3, 512, 8, .ptr 0 ((ed + 8 : Nat) : Int)⟩, ⟨3, 536, 4, .lit 1⟩, ⟨0, lo + 8, 8, .bin .add .W64 (.load 1 0 8) (.lit 536)⟩]

/-- **A dispatch's lock**: from `POOL`'s test at `start` to the store that opens the dispatch, at `opn`. The slow paths are the walk's other ends.
With `test` false, `start` is after the test, where the return of `POOL`'s setup jumps to. -/
structure LockCode where
  test : Bool := true
  jt : List (Nat × Nat)
  cuts : List Nat
  start : Nat
  opn : Nat
  lo : Nat
  ed : Nat
  vt : Label
  nS : Sym
  sPool : Nat
  sGpc : Nat
  sPoison : Nat
  sLock : Nat
  s0 : SState
  s1 : SState
  s2 : SState
  s3 : SState
  s4 : SState
  eq : run code jt cuts start lockS = some (if test then
    [⟨[(cPool, true)], s0, .at sPool⟩,
     ⟨[(cGpc, true), (cLock, true), (cPool, false)], s1, .at sGpc⟩,
     ⟨[(cPoison, true), (cGpc, false), (cLock, true), (cPool, false)], s2, .at sPoison⟩,
     ⟨[(cPoison, false), (cGpc, false), (cLock, true), (cPool, false)], s3, .at opn⟩,
     ⟨[(cLock, false), (cPool, false)], s4, .at sLock⟩]
   else
    [⟨[(cGpc, true), (cLock, true)], s1, .at sGpc⟩,
     ⟨[(cPoison, true), (cGpc, false), (cLock, true)], s2, .at sPoison⟩,
     ⟨[(cPoison, false), (cGpc, false), (cLock, true)], s3, .at opn⟩,
     ⟨[(cLock, false)], s4, .at sLock⟩])
  /-- At the opening: the job published but for `Pool::entry`; RBP the pool, R13 the dispatch lock's flag, `0`; RBX as at the start. -/
  out : s3.reg .rsp = some (.ptr 0 8) ∧ s3.reg .rbp = some (.load 1 0 8) ∧ s3.reg .r13 = some (.lit 0) ∧
    s3.mem = jobMem lo ed vt nS ∧ writesIn [0, 3] s3 = true ∧ s3.reg .rbx = some (.reg .rbx)
  wrote : wroteAt 3 512 8 (.ptr 0 ((ed + 8 : Nat) : Int)) s3.mem = true ∧ wroteAt 3 520 8 (.label vt) s3.mem = true ∧ wroteAt 3 528 8 nS s3.mem = true ∧
    wroteAt 3 128 8 (.lit 0) s3.mem = true ∧ wroteAt 3 384 8 (.lit 0) s3.mem = true ∧ wroteAt 3 536 4 (.lit 1) s3.mem = true ∧
    wroteAt 0 (lo + 8) 8 (.bin .add .W64 (.load 1 0 8) (.lit 536)) s3.mem = true
  /-- The lock's address is a word of the frame below the environment. -/
  low : lo + 8 ≤ 448

/-! ## The locks' release -/

/-- The panic lock free. -/
def cPanicLock : SBool := .cmp .eq .W32 (.lit 0) (.load 1 544 4)

/-- A panic in progress. -/
def cGpcJ : SBool :=
  (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.load 2 0 8) (.lit 1))
    (.bin .shl .W64 (.load 2 0 8) (.lit 1))) (.lit 0)).not

/-- The panic lock poisoned. -/
def cPanicPoison : SBool :=
  (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.load 1 548 1))
    (.un (.zext .W8) .W32 (.load 1 548 1))) (.lit 0)).not

/-- The dispatch lock contended (its word `2`). -/
def cLock2 : SBool := .cmp .eq .W32 (.load 1 536 4) (.lit 2)

/-- No payload. -/
def cNoPay : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 1 552 8) (.load 1 552 8)) (.lit 0)

/-- The two ends of the payload's test, with the taken branch first: the code jumps on no payload to the pass's end (`jne` false), or on a payload to
its block (`jne` true). -/
def payEnds (jne : Bool) (cs : List (SBool × Bool)) (S : SState) (out sPay : Nat) : List Leaf :=
  if jne then [⟨(cNoPay.not, true) :: cs, S, .at sPay⟩, ⟨(cNoPay.not, false) :: cs, S, .at out⟩]
  else [⟨(cNoPay, true) :: cs, S, .at out⟩, ⟨(cNoPay, false) :: cs, S, .at sPay⟩]

/-- **A dispatch's release**: from the end of the wait at `start` to `out`; the dispatch lock's address is the frame's word at `lo`. -/
structure UnlockCode where
  jt : List (Nat × Nat)
  cuts : List Nat
  start : Nat
  out : Nat
  lo : Nat
  sGpc : Nat
  sPoison : Nat
  sGpc2 : Nat
  sGpc3 : Nat
  sWake : Nat
  sPay : Nat
  sLock : Nat
  jne : Bool
  kb : Bool
  s0 : SState
  s1 : SState
  s2 : SState
  s3 : SState
  s4 : SState
  s5 : SState
  s6 : SState
  eq : run code jt cuts start (unlockS lo) = some (
    [⟨[(cGpcJ, true), (cPanicLock, true)], s0, .at sGpc⟩,
     ⟨[(cPanicPoison, true), (cGpcJ, false), (cPanicLock, true)], s1, .at sPoison⟩,
     ⟨[(cGpcJ, true), (cPanicPoison, false), (cGpcJ, false), (cPanicLock, true)], s2, .at sGpc2⟩,
     ⟨[(cGpcJ, true), (cGpcJ, false), (cPanicPoison, false), (cGpcJ, false), (cPanicLock, true)], s3, .at sGpc3⟩,
     ⟨[(cLock2, true), (cGpcJ, false), (cGpcJ, false), (cPanicPoison, false), (cGpcJ, false), (cPanicLock, true)], s4, .at sWake⟩] ++
    (payEnds jne [(cLock2, false), (cGpcJ, false), (cGpcJ, false), (cPanicPoison, false), (cGpcJ, false), (cPanicLock, true)] s5 out sPay ++
     [⟨[(cPanicLock, false)], s6, .at sLock⟩]))
  /-- Both locks' futex words and the payload's first word `0`; where the site needs it (`kb`), RBX as at the start. -/
  rel : s5.reg .rsp = some (.ptr 0 8) ∧ s5.mem = [⟨1, 536, 4, .lit 0⟩, ⟨1, 544, 4, .lit 0⟩, ⟨1, 552, 8, .lit 0⟩] ∧
    writesIn [1] s5 = true ∧ (kb = true → s5.reg .rbx = some (.reg .rbx))
  low : lo + 8 ≤ 2448

end

end ProverX64V3Clmul.Pool.FinishCall
