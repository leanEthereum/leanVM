module

public import X86.Cfg.ConcState
public import X86.Spec.Mem

/-!
# The C library and the kernel on the concurrent machine (trusted)

The oracle the multithreaded end statement (`X86.EndMT.EndStatementMT`) runs the binary against (`endOracle`), and the
definitions it names, nothing else: part of that statement's trusted text, with `ConcState` (the machine) and `TsoState`
(x86-TSO). Definitions only; their lemmas stay in `TsoOracle`, `PoolOracle`, `PoolOracleTotal`, `ConcLiftR`,
`ConcLiftOx`, `ConcLiftTraps`, `EndConcLibc`, which import this file. Each call is one atomic step of the calling thread
(`threadStep`, `texec`: the caller's store buffer drained first).

**The allocator** (glibc's `malloc`, `calloc`, `posix_memalign`, `realloc`, `free`; `allocOracleA`): a call needs its
stack window and return address data memory, and `posix_memalign` its word (else it has no outcome, a fault). It returns
with the function's effect on the registry of live blocks (`CState.live`, which only the allocator reads or writes) and
on memory (`AllocEffect`): `malloc(n)` a fresh block of `n` bytes, `calloc(k, s)` one of `k * s` bytes holding zeros,
`posix_memalign(p, al, n)` one aligned to `al`, its address written at `p`, `realloc(p, n)` the block resized in place
or moved to a fresh one, holding the old block's first bytes, `free(p)` the block's bytes no longer data memory;
`malloc`, `calloc` and `realloc` 16-byte aligned (glibc's `MALLOC_ALIGNMENT`); a fresh block's bytes not data memory
before, its address in no live block. It writes nothing outside its footprint (its stack window, the block it frees or
moves, `posix_memalign`'s word) but bytes that were not data memory, keeps its return address (unless in the block it
frees or moves), unmaps only the block it frees or moves, keeps the caller's `%fs` base and spurious-wake-up budget, and
may write the caller's `errno` (`Oracle.errnoW`: glibc's allocator can set it and still succeed; for this binary
the faithful `errno` is empty, glibc's lying in `libc.so`'s TLS block, libc's state outside data memory). An
allocation returns only on success, or ends the process (Abort: the binary's immediate-abort handling of a failed
request). A new block lies in user space, above the null page and below `2^47` (`AllocGuard`). Each outcome where the
caller returns is one of `Alloc.Libc`'s contracts of the single-thread machine, on views of the caller without its
`errno`, which is libc's state outside the single-thread machine's data memory (`EndOracleFacts.allocOracle_libc_end`).

**The pool's functions** (libc's `syscall` for the futex and `pthread_attr_init`, `pthread_attr_setstacksize`,
`pthread_create`, `pthread_attr_destroy`; `poolOracle`):

* futex wait (`syscall(202, word, 0x80, expected, NULL)`): if the 4-byte word differs from ECX the caller returns at
  once (RAX `-1`); if equal it blocks (`futexWait`), its return already taken (RAX 0), until a wake on the word, or it
  returns at once with RAX 0 or `-1` (**a spurious wake-up**, `Spurious`). Spurious wake-ups are not assumed away:
  each consumes one unit of the thread's budget (`Thread.spur`), which the statement quantifies over (any finite
  number per thread; a new thread's is any). A wake-up of a blocked thread at a later time than its call is the
  spurious return delayed by the scheduler, which may leave a running thread unscheduled.
* futex wake (`syscall(202, word, 0x81, INT_MAX)`): every thread blocked on the word runs again; the caller returns.
* the attr calls write only the 56-byte `pthread_attr_t` at RDI and return 0 (`setstacksize` for a size of at least
  `PTHREAD_STACK_MIN`).
* `pthread_create(id, attr, start, arg)`: a new thread at a free index (pc `start`, RDI `arg`, DF clear, RSP
  ABI-aligned and 8 below the top of a fresh stack of `stk` bytes, a fresh TLS block holding the image `img` just below
  its `%fs` base), the id written, RAX 0; or it fails and the process ends (Abort: the pool `assert!`s the result and
  panics, which the binary turns into an abort).
* Any other request has no outcome (a fault). Every call may write the caller's stack window below RSP and its `errno`
  bytes (`poolOracleR`: they and the return address must be data memory) and keeps every other running thread, the
  callee-saved registers, DF, the `%fs` base and the spurious-wake-up budget of the caller.

`endOracle` joins the two at the program's trap labels (`binPoolExt`, `binAllocExt`).
-/

namespace X86.Conc

open Std

@[expose] public section

/-! ## The allocator -/

/-- The C library's allocator functions. -/
inductive AllocFn where
  | malloc
  | calloc
  | posixMemalign
  | realloc
  | free

/-- Thread `t`'s registers over memory `m`. -/
def tdata (t : Thread) (m : DataMem) : MachineData := { t.cpu with dmem := m }

/-- **A call's footprint** in state `m` with live blocks `live`, `stack` bytes of stack allowed: its stack window and
return address; for `free` and `realloc` the block at RDI; for `posix_memalign` the 8-byte word at RDI. -/
def allocFp (stack : Nat) (live : BitVec 64 → Option Nat) (f : AllocFn) (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (rspOf m - BitVec.ofNat 64 stack) (stack + 8) p ∨
    match f with
    | .free | .realloc => ∃ n, live (reg m .rdi) = some n ∧ InRange (reg m .rdi) n p
    | .posixMemalign => InRange (reg m .rdi) 8 p
    | .malloc | .calloc => False

/-- A call returned: the program counter at the return address, RSP 8 above, callee-saved registers and DF kept. -/
def Returned (m m' : MachineData) (t' : Thread) : Prop :=
  t'.status = .run ∧ t'.pc = retOf m ∧ rspOf m' = rspOf m + 8#64 ∧
    (∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r) ∧ m'.df = m.df

/-- A fresh block of `n` bytes at `a`: not data memory before, data memory after; in no live block and with no entry
before, live after. -/
def FreshBlock (σ σ' : CState) (a : BitVec 64) (n : Nat) : Prop :=
  NoWrap a n ∧ (∀ p, InRange a n p → σ.mem[p]? = none ∧ (σ'.mem[p]?).isSome) ∧
    (∀ q, σ.live q = some 0 ∨ σ.live q = none ∨ ¬ InRange q (σ.live q).get! a) ∧ σ.live a = none ∧
    σ'.live a = some n

/-- The size of the live block at `p`, zero if none. -/
def sizeAt (live : BitVec 64 → Option Nat) (p : BitVec 64) : Nat := (live p).getD 0

/-- **`realloc`'s new block**: `n` bytes at `a` from the `k` bytes at `p`, 16-byte aligned, holding the old block's
first `min k n` bytes, the old block's bytes outside it no longer data memory; either at `p` itself (resized in place,
its bytes past `k` not data memory before and data memory after) or a fresh block, `p`'s entry dropped. -/
def Moved (σ σ' : CState) (p : BitVec 64) (k : Nat) (a : BitVec 64) (n : Nat) : Prop :=
  a.toNat % 16 = 0 ∧ (∀ i < min k n, σ'.mem[a + BitVec.ofNat 64 i]? = σ.mem[p + BitVec.ofNat 64 i]?) ∧
    (∀ x, InRange p k x → ¬ InRange a n x → σ'.mem[x]? = none) ∧
    (a = p ∧ NoWrap p n ∧ σ'.live p = some n ∧
        (∀ x, InRange p n x → ¬ InRange p k x → σ.mem[x]? = none ∧ (σ'.mem[x]?).isSome) ∨
      a ≠ p ∧ FreshBlock σ σ' a n ∧ σ'.live p = none)

/-- **What each function does** to the machine (registers `m` before, `m'` after), registry `σ.live`. A failed
allocation returns null (`posix_memalign`: a nonzero EAX) and changes no block. -/
def AllocEffect (f : AllocFn) (σ σ' : CState) (m m' : MachineData) : Prop :=
  match f with
  | .malloc =>
    (reg m' .rax = 0 ∧ σ'.live = σ.live) ∨
    (FreshBlock σ σ' (reg m' .rax) (reg m .rdi).toNat ∧ (reg m' .rax).toNat % 16 = 0 ∧
      ∀ q, q ≠ reg m' .rax → σ'.live q = σ.live q)
  | .calloc =>
    (reg m' .rax = 0 ∧ σ'.live = σ.live) ∨
    ((reg m .rdi).toNat * (reg m .rsi).toNat < 2 ^ 64 ∧
      FreshBlock σ σ' (reg m' .rax) ((reg m .rdi).toNat * (reg m .rsi).toNat) ∧
      (∀ p, InRange (reg m' .rax) ((reg m .rdi).toNat * (reg m .rsi).toNat) p → σ'.mem[p]? = some 0) ∧
      (reg m' .rax).toNat % 16 = 0 ∧ ∀ q, q ≠ reg m' .rax → σ'.live q = σ.live q)
  | .posixMemalign => (reg m' .rax).toNat % 2 ^ 32 ≠ 0 ∧ σ'.live = σ.live ∨
    ∃ a, (reg m' .rax).toNat % 2 ^ 32 = 0 ∧ FreshBlock σ σ' a (reg m .rdx).toNat ∧
      a.toNat % (reg m .rsi).toNat = 0 ∧ (∀ q, q ≠ a → σ'.live q = σ.live q) ∧
      BytesAt σ'.mem (reg m .rdi) (Int.toBytes 8 (a.toNat : Int))
  | .realloc => (reg m' .rax = 0 ∧ σ'.live = σ.live) ∨
    (Moved σ σ' (reg m .rdi) (sizeAt σ.live (reg m .rdi)) (reg m' .rax) (reg m .rsi).toNat ∧
      ∀ q, q ≠ reg m' .rax → q ≠ reg m .rdi → σ'.live q = σ.live q)
  | .free =>
    (reg m .rdi = 0 ∧ σ'.live = σ.live) ∨
    ∃ n, σ.live (reg m .rdi) = some n ∧ (∀ p, InRange (reg m .rdi) n p → σ'.mem[p]? = none) ∧
      σ'.live = fun q ↦ if q = reg m .rdi then none else σ.live q

/-- The block a call of `f` frees or moves, under `live`. -/
def freedFp (live : BitVec 64 → Option Nat) (f : AllocFn) (m : MachineData) (p : BitVec 64) : Prop :=
  match f with
  | .free | .realloc => ∃ n, live (reg m .rdi) = some n ∧ InRange (reg m .rdi) n p
  | .malloc | .calloc | .posixMemalign => False

/-- **The allocator oracle**: `ext a` names the allocator function at `a`. A call by thread `i` returns at once with
the function's effect, writing nothing outside its footprint but fresh bytes, keeping its return address (unless in
the block it frees or moves), every other thread as it was. Its preconditions (null or a live block for `free`, ...)
are those of `AllocEffect`: a call outside them has no outcome and faults. -/
def allocOracle (stack : Nat) (ext : Int64 → Option AllocFn) : Oracle where
  isExt a := (ext a).isSome
  call a i σ σ' := ∃ f t t', ext a = some f ∧ σ.threads i = some t ∧
    σ'.threads = setThread σ.threads i t' ∧
    Returned (tdata t σ.mem) (tdata t' σ'.mem) t' ∧ AllocEffect f σ σ' (tdata t σ.mem) (tdata t' σ'.mem) ∧
    (∀ p, ¬ allocFp stack σ.live f (tdata t σ.mem) p → (σ.mem[p]?).isSome → σ'.mem[p]? = σ.mem[p]?) ∧
    ∀ p, InRange (rspOf t.cpu) 8 p → ¬ freedFp σ.live f (tdata t σ.mem) p → σ'.mem[p]? = σ.mem[p]?

/-- **The allocator, keeping the domain**: `allocOracle`, a call unmapping only the block it frees or moves (and then
changing its entry) and keeping the caller's `%fs` base and spurious-wake-up budget. -/
def allocOracleD (stack : Nat) (ext : Int64 → Option AllocFn) : Oracle where
  isExt a := (ext a).isSome
  call a i σ σ' := (allocOracle stack ext).call a i σ σ' ∧ (∀ f t, ext a = some f → σ.threads i = some t →
    ∀ p, (σ.mem[p]?).isSome → σ'.mem[p]? = none → freedFp σ.live f (tdata t σ.mem) p ∧
      σ'.live (reg t.cpu .rdi) ≠ σ.live (reg t.cpu .rdi)) ∧
    ∀ t t', σ.threads i = some t → σ'.threads i = some t' → t'.fs = t.fs ∧ t'.spur = t.spur

/-- An allocator call's success, on the registers it returns with: a nonnull result (`malloc`, `calloc`, `realloc`),
EAX zero (`posix_memalign`); `free` always. -/
def AllocOk (f : AllocFn) (m : MachineData) : Prop :=
  match f with
  | .malloc | .calloc | .realloc => reg m .rax ≠ 0
  | .posixMemalign => (reg m .rax).toNat % 2 ^ 32 = 0
  | .free => True

/-- Thread `i`, which is `t`, ends the process: Abort. -/
def abortAt (σ : CState) (i : Nat) (t : Thread) : CState :=
  { σ with threads := setThread σ.threads i { t with status := .aborted } }

/-- **What an allocator call needs** of the caller `t` in `σ`: its stack window and return address data memory, and
`posix_memalign`'s word. -/
def AllocNeeds (stack : Nat) (f : AllocFn) (σ : CState) (t : Thread) : Prop :=
  Mapped σ.mem (rspOf t.cpu - BitVec.ofNat 64 stack) (stack + 8) ∧
    (f = .posixMemalign → Mapped σ.mem (reg t.cpu .rdi) 8)

/-- **The allocator with Abort**: a call meeting `AllocNeeds` (else it has no outcome, a fault) returns, an
allocation only on success (`allocOracleD`'s outcomes with `AllocOk`), or an allocation ends the process (Abort: the
allocation request failed, and the binary's immediate-abort handling ends the process); `free` returns. -/
def allocOracleA (stack : Nat) (ext : Int64 → Option AllocFn) : Oracle where
  isExt a := (ext a).isSome
  call a i σ σ' := (∃ f t, ext a = some f ∧ σ.threads i = some t ∧ AllocNeeds stack f σ t) ∧
    (((allocOracleD stack ext).call a i σ σ' ∧ ∀ f t', ext a = some f → σ'.threads i = some t' → AllocOk f t'.cpu) ∨
      ∃ f t, ext a = some f ∧ f ≠ .free ∧ σ.threads i = some t ∧ σ' = abortAt σ i t)

/-! ## The pool's functions -/

/-- The pool's external functions. -/
inductive PoolFn where
  | syscall
  | attrInit
  | attrSetStack
  | attrDestroy
  | create

/-- `SYS_futex`. -/
def sysFutex : BitVec 64 := 202
/-- `FUTEX_WAIT | FUTEX_PRIVATE_FLAG`. -/
def futexWaitOp : BitVec 64 := 0x80
/-- `FUTEX_WAKE | FUTEX_PRIVATE_FLAG`. -/
def futexWakeOp : BitVec 64 := 0x81
/-- `INT_MAX`: wake every waiter. -/
def wakeAll : BitVec 64 := 0x7fffffff
/-- `sizeof(pthread_attr_t)`. -/
def attrSize : Nat := 56
/-- `PTHREAD_STACK_MIN`. -/
def stackMin : Nat := 16384

/-- The futex word at `a`, unsigned, if its 4 bytes are data memory. -/
def futexWord (m : DataMem) (a : BitVec 64) : Option Int := Mem.loadInt m a 4

/-- The value a futex wait expects: ECX. -/
def futexVal (t : Thread) : Int := ((reg t.cpu .rcx).toNat % 2 ^ 32 : Nat)

/-- A wake on `a`: a thread blocked on `a` runs again. -/
def wakeStatus (a : BitVec 64) : Status → Status
  | .futexWait b => if b = a then .run else .futexWait b
  | s => s

/-- Every thread blocked on `a` runs again. -/
def wakeThreads (a : BitVec 64) (ts : Nat → Option Thread) : Nat → Option Thread :=
  fun j ↦ (ts j).map fun u ↦ { u with status := wakeStatus a u.status }

/-- **A call's footprint**: the caller's scratch bytes, and the attr or the id slot at RDI. -/
def poolFp (scratch : Thread → BitVec 64 → Prop) (f : PoolFn) (t : Thread) (p : BitVec 64) : Prop :=
  scratch t p ∨ match f with
    | .attrInit | .attrSetStack | .attrDestroy => InRange (reg t.cpu .rdi) attrSize p
    | .create => InRange (reg t.cpu .rdi) 8 p
    | .syscall => False

/-- The caller `t` after its call returned from `σ` (its return address read there), in run state `st`: pc at the
return address, `%fs` kept, RSP 8 above, callee-saved registers, DF and the spurious-wake-up budget kept. -/
def RetThread (σ : CState) (t t' : Thread) (st : Status) : Prop :=
  t'.pc = retOf (tdata t σ.mem) ∧ t'.fs = t.fs ∧ t'.status = st ∧ rspOf t'.cpu = rspOf t.cpu + 8#64 ∧
    (∀ r, calleeSaved r = true → t'.cpu.regs.get64 r = t.cpu.regs.get64 r) ∧ t'.cpu.df = t.cpu.df ∧
    t'.spur = t.spur

/-- **A spurious wake-up**: the caller `t` of a futex wait whose word holds the expected value returns at once, RAX 0
or `-1`, one unit of its budget spent. -/
def Spurious (σ : CState) (t t' : Thread) : Prop :=
  0 < t.spur ∧ RetThread σ { t with spur := t.spur - 1 } t' .run ∧ (reg t'.cpu .rax = 0 ∨ reg t'.cpu .rax = -1#64)

/-- The memory after a call that writes only `fp` (keeping its bytes data memory) and makes no byte data memory. -/
def WritesIn (fp : BitVec 64 → Prop) (σ σ' : CState) : Prop :=
  σ'.live = σ.live ∧ (∀ p, ¬ fp p → σ'.mem[p]? = σ.mem[p]?) ∧
    ∀ p, fp p → ((σ'.mem[p]?).isSome ↔ (σ.mem[p]?).isSome)

/-- **A new thread** `u` made by `pthread_create` from the caller `t` in `σ` to `σ'`: at `start` (RDX) with `arg`
(RCX), DF clear, running, a fresh stack of `stk` bytes below its RSP plus the return address, a fresh TLS block
holding `img` just below its `%fs`, the two apart. Its spurious-wake-up budget is any. -/
structure NewThread (stk : Nat) (img : List UInt8) (σ σ' : CState) (t u : Thread) : Prop where
  pc : u.pc = Int64.ofBitVec (reg t.cpu .rdx)
  arg : reg u.cpu .rdi = reg t.cpu .rcx
  run : u.status = .run
  df : u.cpu.df = false
  align : (rspOf u.cpu).toNat % 16 = 8
  stackNw : stk ≤ (rspOf u.cpu).toNat ∧ (rspOf u.cpu).toNat + 8 ≤ 2 ^ 64
  tlsNw : img.length ≤ u.fs.toNat
  apart : Apart (rspOf u.cpu - BitVec.ofNat 64 stk) (stk + 8) (u.fs - BitVec.ofNat 64 img.length) img.length
  stack : ∀ p, InRange (rspOf u.cpu - BitVec.ofNat 64 stk) (stk + 8) p →
    σ.mem[p]? = none ∧ (σ'.mem[p]?).isSome
  tlsFresh : ∀ p, InRange (u.fs - BitVec.ofNat 64 img.length) img.length p → σ.mem[p]? = none
  tls : BytesAt σ'.mem (u.fs - BitVec.ofNat 64 img.length) img

/-- The new thread's bytes. -/
def newBytes (stk : Nat) (img : List UInt8) (u : Thread) (p : BitVec 64) : Prop :=
  InRange (rspOf u.cpu - BitVec.ofNat 64 stk) (stk + 8) p ∨ InRange (u.fs - BitVec.ofNat 64 img.length) img.length p

/-- **What thread `i`, which is `t`, does by calling `f`** from `σ` to `σ'`. -/
def PoolEffect (stk : Nat) (img : List UInt8) (scratch : Thread → BitVec 64 → Prop) (f : PoolFn) (i : Nat)
    (σ : CState) (t : Thread) (σ' : CState) : Prop :=
  match f with
  | .syscall =>
    reg t.cpu .rdi = sysFutex ∧ WritesIn (scratch t) σ σ' ∧
    ((reg t.cpu .rdx = futexWaitOp ∧ reg t.cpu .r8 = 0 ∧ ∃ v, futexWord σ.mem (reg t.cpu .rsi) = some v ∧
        ∃ t', σ'.threads = setThread σ.threads i t' ∧
          (v = futexVal t → (RetThread σ t t' (.futexWait (reg t.cpu .rsi)) ∧ reg t'.cpu .rax = 0) ∨
            Spurious σ t t') ∧
          (v ≠ futexVal t → RetThread σ t t' .run ∧ reg t'.cpu .rax = -1#64)) ∨
      (reg t.cpu .rdx = futexWakeOp ∧ reg t.cpu .rcx = wakeAll ∧
        ∃ t', σ'.threads = setThread (wakeThreads (reg t.cpu .rsi) σ.threads) i t' ∧ RetThread σ t t' .run))
  | .attrInit | .attrDestroy =>
    Mapped σ.mem (reg t.cpu .rdi) attrSize ∧ WritesIn (poolFp scratch f t) σ σ' ∧
      ∃ t', σ'.threads = setThread σ.threads i t' ∧ RetThread σ t t' .run ∧ reg t'.cpu .rax = 0
  | .attrSetStack =>
    stackMin ≤ (reg t.cpu .rsi).toNat ∧ Mapped σ.mem (reg t.cpu .rdi) attrSize ∧
      WritesIn (poolFp scratch f t) σ σ' ∧
      ∃ t', σ'.threads = setThread σ.threads i t' ∧ RetThread σ t t' .run ∧ reg t'.cpu .rax = 0
  | .create =>
    Mapped σ.mem (reg t.cpu .rdi) 8 ∧
    ((σ'.live = σ.live ∧
      ∃ k t' u, k ≠ i ∧ σ.threads k = none ∧ σ'.threads = setThread (setThread σ.threads i t') k u ∧
        RetThread σ t t' .run ∧ reg t'.cpu .rax = 0 ∧ NewThread stk img σ σ' t u ∧
        (∀ p, poolFp scratch f t p → ((σ'.mem[p]?).isSome ↔ (σ.mem[p]?).isSome)) ∧
        ∀ p, ¬ poolFp scratch f t p → ¬ newBytes stk img u p → σ'.mem[p]? = σ.mem[p]?) ∨
      σ' = abortAt σ i t)

/-- **The pool's oracle**: `ext a` names the function at `a`. -/
def poolOracle (stk : Nat) (img : List UInt8) (scratch : Thread → BitVec 64 → Prop) (ext : Int64 → Option PoolFn) :
    Oracle where
  isExt a := (ext a).isSome
  call a i σ σ' := ∃ f t, ext a = some f ∧ σ.threads i = some t ∧ PoolEffect stk img scratch f i σ t σ'

/-- **The pool's oracle as the binary calls it**: `poolOracle` with the caller's stack window (`stack` bytes below RSP)
and `errno` bytes as its scratch, a call needing them and its return address data memory. -/
def poolOracleR (stk : Nat) (img : List UInt8) (errno : BitVec 64 → BitVec 64 → Prop) (stack : Nat)
    (ext : Int64 → Option PoolFn) : Oracle where
  isExt a := (ext a).isSome
  call a i σ σ' :=
    (poolOracle stk img (fun t p ↦ InRange (rspOf t.cpu - BitVec.ofNat 64 stack) stack p ∨ errno t.fs p) ext).call
      a i σ σ' ∧
    ∃ t, σ.threads i = some t ∧ Mapped σ.mem (rspOf t.cpu - BitVec.ofNat 64 stack) (stack + 8) ∧
      ∀ p, errno t.fs p → (σ.mem.get? p).isSome

/-! ## The binary's oracle -/

/-- Two oracles over disjoint names: the first's functions, then the second's. -/
def Oracle.join (O1 O2 : Oracle) : Oracle where
  isExt a := O1.isExt a ∨ O2.isExt a
  call a i σ σ' := (O1.isExt a → O1.call a i σ σ') ∧ (¬ O1.isExt a → O2.call a i σ σ')

/-- An oracle's outcomes restricted to those `G` allows (of the caller `i`). -/
def Oracle.guard (O : Oracle) (G : Nat → CState → CState → Prop) : Oracle where
  isExt := O.isExt
  call a i σ σ' := O.call a i σ σ' ∧ G i σ σ'

/-- **`O`, each call also writing the caller's `errno`**: an outcome of `O`, then any bytes of the caller's `errno`
(data memory before and after) written. -/
def Oracle.errnoW (errno : BitVec 64 → BitVec 64 → Prop) (O : Oracle) : Oracle where
  isExt := O.isExt
  call a i σ σ' := ∃ t σ1, σ.threads i = some t ∧ (∀ p, errno t.fs p → (σ.mem[p]?).isSome) ∧ O.call a i σ σ1 ∧
    σ'.threads = σ1.threads ∧ WritesIn (errno t.fs) σ1 σ'

/-- **User-space blocks**: every block a call makes live lies above the null page and below `2^47`. -/
def AllocGuard (_i : Nat) (σ σ' : CState) : Prop :=
  ∀ q n, σ'.live q = some n → σ.live q ≠ some n → 4096 ≤ q.toNat ∧ q.toNat + n < 2 ^ 47

section

variable [Labels]

/-- **The binary's allocator functions** by label. -/
def binAllocExt (a : Int64) : Option AllocFn :=
  if a = Labels.label "malloc" then some .malloc
  else if a = Labels.label "calloc" then some .calloc
  else if a = Labels.label "posix_memalign" then some .posixMemalign
  else if a = Labels.label "realloc" then some .realloc
  else if a = Labels.label "free" then some .free
  else none

/-- **The binary's pool functions** by label. -/
def binPoolExt (a : Int64) : Option PoolFn :=
  if a = Labels.label "syscall" then some .syscall
  else if a = Labels.label "pthread_attr_init" then some .attrInit
  else if a = Labels.label "pthread_attr_setstacksize" then some .attrSetStack
  else if a = Labels.label "pthread_attr_destroy" then some .attrDestroy
  else if a = Labels.label "pthread_create" then some .create
  else none

/-- **The binary's oracle**: the pool's functions with `stk` bytes of a new thread's stack, the TLS image `img` and
`errno` at `errno fs` for a thread whose `%fs` base is `fs`, then the allocator's, writing `errno` too, at the program's
trap labels; a call of either may use `stack` bytes of stack. -/
def endOracle (stk : Nat) (img : List UInt8) (errno : BitVec 64 → BitVec 64 → Prop) (stack : Nat) : Oracle :=
  (poolOracleR stk img errno stack binPoolExt).join (((allocOracleA stack binAllocExt).guard AllocGuard).errnoW errno)

end

end

end X86.Conc
