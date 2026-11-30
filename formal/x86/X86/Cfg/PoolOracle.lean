module

public import X86.Cfg.TsoOracle
public import X86.Cfg.TsoRed3Fix

/-!
# The pool's external functions as an oracle

`stable_parallel`'s pool (commit 3d9e9a750d) reaches the operating system through five functions: libc's `syscall`
for the futex calls (`syscall(202, word, 0x80, expected, NULL)`, wait; `syscall(202, word, 0x81, INT_MAX)`, wake
every waiter) and `pthread_attr_init`, `pthread_attr_setstacksize`, `pthread_create`, `pthread_attr_destroy`.
`poolOracle` is their semantics on the machine of `ConcState`, each call one atomic step:

* **futex wait**: the word at RSI (4 bytes, mapped) is compared with ECX; if equal the caller blocks
  (`futexWait`), its return already taken (RAX 0), else it returns at once (RAX `-1`). A blocked thread runs again
  only when a wake on its word wakes it: no spurious wake-up, no signal (the assumption that lets every schedule
  terminate, `pool-proof-plan.md`).
* **futex wake** with `INT_MAX`: every thread blocked on the word runs again; the caller returns.
* **the attr calls**: write only the 56-byte `pthread_attr_t` at RDI and return 0 (`setstacksize` for a size of at
  least `PTHREAD_STACK_MIN`).
* **`pthread_create(id, attr, start, arg)`**: a new thread at an index with no thread: pc `start`, RDI `arg`, DF
  clear, RSP ABI-aligned and 8 below the top of a fresh stack of `stk` bytes (the usable part of the 2 MiB stack the
  pool asks for, a parameter), a fresh TLS block holding the TLS image `img` just below its `%fs`; the 8-byte id
  written at RDI; returns 0. It never fails (a failure would reach the pool's `assert!`, a fault: `ConcState` has
  no Abort).
* Any other request has no outcome (a fault). Each call may also write the caller's `scratch` bytes (libc's
  per-thread state: `errno`).

**Proved**: every call changes no other running thread (`keepsRunning_poolOracle`, the hypothesis of
`tsoReduction3`), also with the allocator (`keepsRunning_allocOracle`, `KeepsRunning.join`); every call writes only
its footprint and bytes that were not data memory, and keeps every byte of data memory (`poolOracle_frame`,
`poolOracle_kept`); the futex calls the pool makes and the attr calls have outcomes (`PoolOracleTotal`).
-/

namespace X86.Conc

open Std

@[expose] public section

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
return address, `%fs` kept, RSP 8 above, callee-saved registers and DF kept. -/
def RetThread (σ : CState) (t t' : Thread) (st : Status) : Prop :=
  t'.pc = retOf (tdata t σ.mem) ∧ t'.fs = t.fs ∧ t'.status = st ∧ rspOf t'.cpu = rspOf t.cpu + 8#64 ∧
    (∀ r, calleeSaved r = true → t'.cpu.regs.get64 r = t.cpu.regs.get64 r) ∧ t'.cpu.df = t.cpu.df

/-- The memory after a call that writes only `fp` (keeping its bytes data memory) and makes no byte data memory. -/
def WritesIn (fp : BitVec 64 → Prop) (σ σ' : CState) : Prop :=
  σ'.live = σ.live ∧ (∀ p, ¬ fp p → σ'.mem[p]? = σ.mem[p]?) ∧
    ∀ p, fp p → ((σ'.mem[p]?).isSome ↔ (σ.mem[p]?).isSome)

/-- **A new thread** `u` made by `pthread_create` from the caller `t` in `σ` to `σ'`: at `start` (RDX) with `arg`
(RCX), DF clear, running, a fresh stack of `stk` bytes below its RSP plus the return address, a fresh TLS block
holding `img` just below its `%fs`, the two apart. -/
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
          (v = futexVal t → RetThread σ t t' (.futexWait (reg t.cpu .rsi)) ∧ reg t'.cpu .rax = 0) ∧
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
    Mapped σ.mem (reg t.cpu .rdi) 8 ∧ σ'.live = σ.live ∧
      ∃ k t' u, k ≠ i ∧ σ.threads k = none ∧ σ'.threads = setThread (setThread σ.threads i t') k u ∧
        RetThread σ t t' .run ∧ reg t'.cpu .rax = 0 ∧ NewThread stk img σ σ' t u ∧
        (∀ p, poolFp scratch f t p → ((σ'.mem[p]?).isSome ↔ (σ.mem[p]?).isSome)) ∧
        ∀ p, ¬ poolFp scratch f t p → ¬ newBytes stk img u p → σ'.mem[p]? = σ.mem[p]?

/-- **The pool's oracle**: `ext a` names the function at `a`. -/
def poolOracle (stk : Nat) (img : List UInt8) (scratch : Thread → BitVec 64 → Prop) (ext : Int64 → Option PoolFn) :
    Oracle where
  isExt a := (ext a).isSome
  call a i σ σ' := ∃ f t, ext a = some f ∧ σ.threads i = some t ∧ PoolEffect stk img scratch f i σ t σ'

/-- Two oracles over disjoint names: the first's functions, then the second's. -/
def Oracle.join (O1 O2 : Oracle) : Oracle where
  isExt a := O1.isExt a ∨ O2.isExt a
  call a i σ σ' := (O1.isExt a → O1.call a i σ σ') ∧ (¬ O1.isExt a → O2.call a i σ σ')

/-! ## Other running threads are kept -/

theorem setThread_ne {ts : Nat → Option Thread} {i j : Nat} {t : Thread} (h : j ≠ i) : setThread ts i t j = ts j := by
  simp [setThread, h]

theorem wakeThreads_run {a : BitVec 64} {ts : Nat → Option Thread} {k : Nat} {u : Thread} (h : ts k = some u)
    (hr : u.status = .run) : wakeThreads a ts k = some u := by
  simp only [wakeThreads, h, Option.map_some, hr, wakeStatus]
  rw [← hr]

/-- **The pool's calls leave every other running thread as it was.** -/
theorem keepsRunning_poolOracle (stk : Nat) (img : List UInt8) (scratch : Thread → BitVec 64 → Prop)
    (ext : Int64 → Option PoolFn) : KeepsRunning (poolOracle stk img scratch ext) := by
  rintro a i σ σ' ⟨f, t, -, -, he⟩ k hk u hu hr
  cases f with
  | syscall =>
    obtain ⟨-, -, ⟨-, -, v, -, t', hth, -⟩ | ⟨-, -, t', hth, -⟩⟩ := he
    · rw [hth, setThread_ne hk, hu]
    · rw [hth, setThread_ne hk, wakeThreads_run hu hr]
  | attrInit | attrDestroy =>
    obtain ⟨-, -, t', hth, -⟩ := he
    rw [hth, setThread_ne hk, hu]
  | attrSetStack =>
    obtain ⟨-, -, -, t', hth, -⟩ := he
    rw [hth, setThread_ne hk, hu]
  | create =>
    obtain ⟨-, -, k', t', u', hk', hnone, hth, -⟩ := he
    have : k ≠ k' := fun h ↦ by subst h; rw [hu] at hnone; cases hnone
    rw [hth, setThread_ne this, setThread_ne hk, hu]

/-- **The allocator's calls leave every other thread as it was.** -/
theorem keepsRunning_allocOracle (stack : Nat) (ext : Int64 → Option AllocFn) :
    KeepsRunning (allocOracle stack ext) := by
  rintro a i σ σ' ⟨f, t, t', -, -, hth, -⟩ k hk u hu -
  rw [hth, setThread_ne hk, hu]

theorem KeepsRunning.join {O1 O2 : Oracle} (h1 : KeepsRunning O1) (h2 : KeepsRunning O2) :
    KeepsRunning (O1.join O2) := by
  rintro a i σ σ' ⟨c1, c2⟩
  by_cases ha : O1.isExt a
  · exact h1 a i σ σ' (c1 ha)
  · exact h2 a i σ σ' (c2 ha)

/-! ## The frame -/

/-- **A call writes only its footprint and bytes that were not data memory.** -/
theorem poolOracle_frame {stk : Nat} {img : List UInt8} {scratch : Thread → BitVec 64 → Prop}
    {ext : Int64 → Option PoolFn} {a : Int64} {i : Nat} {σ σ' : CState} {f : PoolFn} {t : Thread}
    (hf : ext a = some f) (ht : σ.threads i = some t) (h : (poolOracle stk img scratch ext).call a i σ σ') :
    σ'.live = σ.live ∧ ∀ p, (σ.mem[p]?).isSome → ¬ poolFp scratch f t p → σ'.mem[p]? = σ.mem[p]? := by
  obtain ⟨f', t', hf', ht', he⟩ := h
  rw [hf] at hf'
  cases hf'
  rw [ht] at ht'
  cases ht'
  cases f with
  | syscall =>
    obtain ⟨-, ⟨hl, hw, -⟩, -⟩ := he
    exact ⟨hl, fun p _ hp ↦ hw p fun hs ↦ hp (.inl hs)⟩
  | attrInit | attrDestroy =>
    obtain ⟨-, ⟨hl, hw, -⟩, -⟩ := he
    exact ⟨hl, fun p _ hp ↦ hw p hp⟩
  | attrSetStack =>
    obtain ⟨-, -, ⟨hl, hw, -⟩, -⟩ := he
    exact ⟨hl, fun p _ hp ↦ hw p hp⟩
  | create =>
    obtain ⟨-, hl, k, t', u, -, -, -, -, -, hnew, -, hw⟩ := he
    refine ⟨hl, fun p hm hp ↦ hw p hp fun hn ↦ ?_⟩
    rcases hn with hn | hn
    · rw [(hnew.stack p hn).1] at hm
      cases hm
    · rw [hnew.tlsFresh p hn] at hm
      cases hm

/-- **A call keeps every byte of data memory.** -/
theorem poolOracle_kept {stk : Nat} {img : List UInt8} {scratch : Thread → BitVec 64 → Prop}
    {ext : Int64 → Option PoolFn} {a : Int64} {i : Nat} {σ σ' : CState}
    (h : (poolOracle stk img scratch ext).call a i σ σ') : Kept σ.mem σ'.mem := by
  obtain ⟨f, t, hf, ht, he⟩ := h
  have hfr := (poolOracle_frame hf ht ⟨f, t, hf, ht, he⟩).2
  intro p hp
  rw [ExtHashMap.get?_eq_getElem?] at hp ⊢
  have hp' : (σ.mem[p]?).isSome := hp
  by_cases hfp : poolFp scratch f t p
  · cases f with
    | syscall =>
      obtain ⟨-, ⟨-, -, hd⟩, -⟩ := he
      rcases hfp with hs | hs
      · exact (hd p hs).2 hp'
      · exact hs.elim
    | attrInit | attrDestroy =>
      obtain ⟨-, ⟨-, -, hd⟩, -⟩ := he
      exact (hd p hfp).2 hp'
    | attrSetStack =>
      obtain ⟨-, -, ⟨-, -, hd⟩, -⟩ := he
      exact (hd p hfp).2 hp'
    | create =>
      obtain ⟨-, -, k, t', u, -, -, -, -, -, -, hd, -⟩ := he
      exact (hd p hfp).2 hp'
  · rw [hfr p hp' hfp]
    exact hp'

end

end X86.Conc
