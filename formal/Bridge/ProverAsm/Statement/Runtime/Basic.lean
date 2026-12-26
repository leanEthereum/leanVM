module

public import Bridge.Elf.X64.Spec.Got

/-!
# What the runtime's contracts share

The prover's machine code calls code that its proofs do not cover: the C library (`memcpy`, the
allocator, `syscall`), the loader (`__tls_get_addr`) and the thread pool's dispatch
(`parallel::drain`). Each such callee has a contract, a `NativeRustcX64.Spec` hypothesis at the
callee's label (`Runtime/Libc.lean`, `Runtime/Alloc.lean`, `Runtime/Pool.lean`, collected in
`Runtime.lean`). This module holds what the contracts share:

- Words: `wordOf d a n` is the little-endian number in the `n` bytes from `a`, and `WordAt d a n v`
  says that those bytes are data memory and hold `v`.
- The scratch stack: `scratch m S` is the `S` bytes below RSP, which a callee may overwrite, and
  `UpToScratch S Q` is the postcondition `Q` up to such writes. `scratchRet m S` adds the return
  address's 8 bytes at RSP: what the callee's own memory, and the caller's objects it receives,
  must be apart from.
- The runtime's memory: `RtState` is the memory the runtime owns and the heap blocks it has handed
  out, and `Runtime` is an invariant on that memory that every write outside it keeps. `RtPre` and
  `RtPost` frame a call that may write the runtime's memory.
- The stop entries: `stopEntries` lists the panic and abort entries, from which control never comes
  back to the caller, and `SpecOrStop` is a contract whose run may end at one of them (`SpecOrStopIn`:
  only in a given set of the states there).
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- The little-endian number in the `n` bytes of `d` from `a` (an unmapped byte reads `0`). -/
def wordOf (d : DataMem) (a : BitVec 64) (n : Nat) : Nat :=
  ((List.range n).map fun i ↦ ((d.get? (a + BitVec.ofNat 64 i)).getD 0).toNat * 256 ^ i).sum

/-- The `n` bytes of `d` from `a` are data memory and hold `v`, little-endian. -/
def WordAt (d : DataMem) (a : BitVec 64) (n v : Nat) : Prop :=
  Mapped d a n ∧ wordOf d a n = v

/-- The address `p` is one of the `S` bytes below RSP: the stack a callee may use and leave
overwritten. -/
def scratch (m : MachineData) (S : Nat) (p : BitVec 64) : Prop :=
  InRange (rspOf m - BitVec.ofNat 64 S) S p

/-- The address `p` is one of the `S` bytes below RSP or one of the return address's 8 bytes at
RSP: the call's own stack, which no object that the callee reads or writes for its caller may
share. -/
def scratchRet (m : MachineData) (S : Nat) (p : BitVec 64) : Prop :=
  InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) p

/-- `Q` up to writes to the scratch stack: `Q` relates `m` to `m'` with some bytes in place of the
`S` bytes below `m`'s RSP, and `m'` keeps `m`'s data memory mapped. -/
def UpToScratch (S : Nat) (Q : MachineData → MachineData → Prop) (m m' : MachineData) : Prop :=
  (∃ d, Q m { m' with dmem := d } ∧ SameOutside d m'.dmem (scratch m S)) ∧ Kept m.dmem m'.dmem

/-- The runtime's ghost state. `own` is the memory that the runtime (the C library, the loader and
the allocator) owns: its data, the allocator's free memory and its bookkeeping. `live` is the heap
blocks that the allocator has handed out and not taken back, each an address and a byte count. -/
structure RtState where
  own : BitVec 64 → Prop
  live : List (BitVec 64 × Nat)
  /-- The thread-local storage of the prover's module in each thread: the dispatcher's block at `tls 0`, the pool's
  worker `i`'s at `tls i`, numbered in the order of their creation, `0` for an `i` with no thread. Other threads of the process have no number (`TCB-runtime.md`, ThreadNumbers). The runtime's own memory lists its threads, so
  it determines them (`Runtime.inv_tls`): no proof chooses them. Only the pool's setup, which creates the threads,
  changes them. -/
  tls : Nat → BitVec 64
  /-- The pool's worker `i`'s thread record (`std`'s `Arc` of the thread, `threadBytes`): the spawn allocates it, so it is
  there before the worker starts and sets its handle. The runtime's invariant names it (`Runtime.inv_tls`): the creation makes the thread one of the state's
  when the runtime takes the start block, whose first word is the record's address. The invariant ties it to the memory (`Runtime.inv_rec`). No call changes it. -/
  thr : Nat → BitVec 64
  /-- The argument that `pthread_create` was called with for the pool's worker `i`, the address of its start block, kept in the thread's descriptor. Only
  `ThreadRec` speaks of it, and only while the thread is PENDING (its `CURRENT` is `0`); after that the block may be freed and used again, and the address says nothing. -/
  arg : Nat → BitVec 64

/-- Two runtime states name the same threads: their blocks of thread-local storage and their records. (`arg` is not among them: `ThreadRec`
fixes what it says of a pending thread, and it says nothing of a started one.) -/
def SameThreads (σ σ' : RtState) : Prop := σ'.tls = σ.tls ∧ σ'.thr = σ.thr

/-- **The record that `σ` names for the pool's worker `i` is its real one**, in the memory `d`; `cur` is the offset of std's `CURRENT` in a thread's block of
thread-local storage. By cases on the thread's `CURRENT`, a word of the runtime's memory:
- not `0`, the thread has set it: it holds the record's address plus `16`. The start block is not read: it may be freed and used again;
- `0`, the thread is pending: the start block that the thread was created with (`σ.arg i`) is the runtime's, and its first word is the record's address. -/
def ThreadRec (cur : BitVec 64) (σ : RtState) (d : DataMem) (i : Nat) : Prop :=
  (∀ q, InRange (σ.tls i + cur) 8 q → σ.own q) ∧ ∃ v, WordAt d (σ.tls i + cur) 8 v ∧
    (v ≠ 0 → v = (σ.thr i + 16#64).toNat) ∧
    (v = 0 → (∀ q, InRange (σ.arg i) 8 q → σ.own q) ∧ WordAt d (σ.arg i) 8 (σ.thr i).toNat)

/-- The runtime: `Inv σ d` says that the runtime's data in `d` matches `σ`. A write outside the
memory the runtime owns keeps it (`inv_frame`), so the prover writes its own memory freely. The invariant names the
threads' blocks of thread-local storage and their records (`inv_tls`): two states that both match `d` and name the thread `i` (`tls i ≠ 0`) have the
same for it. A state need not name every thread. The code of a worker's START sees its own stack, its
`CURRENT` and its start block as its own memory, so in its view it is not named; that view is for its own calls only. The contracts are trusted at the CALLER's view: a state that names every
thread but the caller. In a claim Lean asks more: a call starts from the machine's own ghost state (`Runtime.at`), which names all the workers. Outside a dispatch the caller is the dispatcher, and that its proof takes no worker's view is
trusted (`TCB-runtime.md`, LibraryView): at such a view a block that the worker has freed is not the runtime's, and `malloc` can return it. The C
library that the prover is linked with is one runtime; the contracts hold for any runtime. -/
structure Runtime where
  /-- The stack that the C library's functions may use below their RSP: a call taken as one step in a claim has at
  least this, and `Contracts` holds only at budgets of at least this. -/
  budget : Nat
  /-- The offset of std's thread-local `CURRENT` in a thread's block: `Contracts` asks that it is the `@DTPOFF` operand of the pinned code (`RuntimeFits`). -/
  current : BitVec 64
  /-- The states from which a call that a CLAIM takes may start. No contract speaks of it: for the library it is every state (`RuntimeFits`), and the pool's machine
  narrows it to its own ghost state (`Runtime.at`). -/
  pre : RtState → Prop
  Inv : RtState → DataMem → Prop
  inv_frame : ∀ σ d d', Inv σ d → (∀ p, σ.own p → d'.get? p = d.get? p) → Inv σ d'
  /-- **The record law**: a state that names the pool's worker `i` (`tls i ≠ 0`) names its real record (`ThreadRec`). A contract's post
  gives `Inv` of the new state, so each call of the library keeps this; no post says it again.
  Why the real process has it. The creation: the caller wrote the record's address in the block's first word and passed the block to `pthread_create`; a state names the thread
  only once the block is the runtime's. The contract of `pthread_create` says this, and `PoolInitSpec`'s post, `tls i ≠ 0` for each worker, is where the setup's proof hands it on.
  While the thread is pending: the descriptor keeps the argument until the start uses it (glibc 2.41, commit 74f59e9271cb, `nptl/pthread_create.c`: stored at 685 to 692, read for the
  start's call at 432 to 449; not checked: the binary of the host's package), and the library neither writes nor frees the block. The start: it sets `CURRENT`
  (`prover-x86v3clmul.s`, 406695) BEFORE it frees the block (406757), and no pool's thread clears `CURRENT`. So a call of the library may hand out the freed block at once: in the view
  `CURRENT` is then set. -/
  inv_rec : ∀ σ d, Inv σ d → ∀ i, 0 < i → σ.tls i ≠ 0 → ThreadRec current σ d i
  /-- One memory gives one block of thread-local storage and one record for each thread that both states name. This is uniqueness only: `inv_rec` says WHICH record it is. -/
  inv_tls : ∀ σ σ' d, Inv σ d → Inv σ' d → ∀ i, σ.tls i ≠ 0 → σ'.tls i ≠ 0 → σ'.tls i = σ.tls i ∧ σ'.thr i = σ.thr i

/-- **The runtime `rt`, a claim's calls starting from the state `σ₀`**: the pool's machine takes it at its own ghost state (`Safe.move`), so all claims' calls start from one
common state, which names every worker, the caller too, with its block of thread-local storage and its record. -/
def Runtime.at (rt : Runtime) (σ₀ : RtState) : Runtime := { rt with pre := (· = σ₀) }

/-- A call that a claim takes from `σ`, with `S` bytes of stack: the stack is enough, and `σ` is a state from which a claim's call may start (`Runtime.pre`). -/
def Runtime.Takes (rt : Runtime) (S : Nat) (σ : RtState) : Prop := rt.budget ≤ S ∧ rt.pre σ

/-- The live heap blocks are pairwise apart: two blocks handed out, in one call or in two, share no
byte. -/
def LiveDisjoint (σ : RtState) : Prop :=
  σ.live.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2

/-- Every live heap block is data memory in `d` that does not wrap around, at a nonzero address,
of fewer than `2 ^ 63` bytes and at least one, ending strictly below `2 ^ 64`: the allocator hands
out only such blocks (a null pointer is a failure, glibc's allocators refuse a size above
`PTRDIFF_MAX`, the allocators' contracts ask for a positive size, and glibc's chunks end below the
top of the address space), and a live block stays mapped until it is freed. -/
def LiveMapped (σ : RtState) (d : DataMem) : Prop :=
  ∀ b ∈ σ.live, Mapped d b.1 b.2 ∧ NoWrap b.1 b.2 ∧ b.1 ≠ 0 ∧ b.2 < 2 ^ 63 ∧
    0 < b.2 ∧ b.1.toNat + b.2 < 2 ^ 64

/-- No live heap block holds a byte that the runtime owns, the live blocks are pairwise apart
(`LiveDisjoint`), and each is data memory in `d` that does not wrap around (`LiveMapped`). -/
def LiveApart (σ : RtState) (d : DataMem) : Prop :=
  (∀ b ∈ σ.live, ∀ i < b.2, ¬ σ.own (b.1 + BitVec.ofNat 64 i)) ∧ LiveDisjoint σ ∧ LiveMapped σ d

/-- **The stack's `n` bytes from `a` are off the live heap blocks**: every live block is apart from them. The
allocator hands out blocks from the heap, never from a thread's stack, so a frame on the stack is apart from every
block live while it is. -/
def StackOffLive (σ : RtState) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ b ∈ σ.live, Apart b.1 b.2 a n

/-- The runtime's functions that the prover calls through their GOT slots: directly
(`callq *sym@GOTPCREL(%rip)` in the pinned assembly), or through the procedure linkage table entry
that jumps through the slot (`callq __tls_get_addr@PLT`, `PltJmp`). The prover ships as a static
library and the consumer's link makes the slots: `__tls_get_addr`'s is a `.got.plt` jump slot,
which the dynamic loader fills lazily, on the first call, unless the final link binds eagerly
(`-z now`, `DF_BIND_NOW`). The contracts assume a slot holds its function before the program runs,
so the final link must bind eagerly. -/
def runtimeSyms : List Label :=
  ["malloc", "calloc", "realloc", "posix_memalign", "free", "memcpy", "memmove", "memset", "bcmp",
    "syscall", "log10", "__cxa_thread_atexit_impl", "__tls_get_addr"]

/-- The `n` bytes from `a` hold no byte of the runtime's GOT slots. -/
def GotApart [Kraken.Labels] (a : BitVec 64) (n : Nat) : Prop :=
  ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ InRange a n (gotAddr l + BitVec.ofNat 64 i)

/-- **The runtime's GOT slots**: the slot of each of `runtimeSyms` (`gotAddr`) is data memory that
holds the function's address, does not wrap around, and is neither the runtime's memory nor in a
live heap block; the slots are pairwise apart (an ELF's GOT has one 8-byte entry per symbol). -/
def GotSlots [Kraken.Labels] (σ : RtState) (d : DataMem) : Prop :=
  (∀ l ∈ runtimeSyms, WordAt d (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat ∧
    NoWrap (gotAddr l) 8 ∧ ∀ i < 8, ¬ σ.own (gotAddr l + BitVec.ofNat 64 i)) ∧
    (∀ b ∈ σ.live, GotApart b.1 b.2) ∧
    runtimeSyms.Pairwise (fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8)

/-- **A procedure linkage table entry**: `l@PLT`, the stub that `callq l@PLT` calls, jumps through
`l`'s GOT slot (`jmpq *slot(%rip)`): from the stub's address, in a state whose slot holds `l`'s
address, the machine reaches `l` in the same state. The stub is the linker's, not the pinned
assembly's, so this is a hypothesis on the host, as its placement of the program is. Once the
prover's ELF host exists, a checked section labelled `l@PLT` that decodes as
`jmpq *slot(%rip)` will discharge it. -/
def PltJmp [Host] (l : Label) : Prop :=
  ∀ m : MachineData, WordAt m.dmem (gotAddr l) 8 (Kraken.label! l).toBitVec.toNat →
    Eventually (step1 Host.exe) (fun st ↦ st = ⟨m, Kraken.label! l⟩)
      ⟨m, Kraken.label! (l ++ "@PLT")⟩

/-- **The runtime's state in memory `d`**: its invariant holds for `σ`, the live blocks are apart
from its memory and from each other, and mapped (`LiveApart`), and its GOT slots hold its functions
(`GotSlots`). `RtPre` is this with a stack; code that calls no runtime function itself (the pool's
dispatch) keeps it. -/
def RtAt [Kraken.Labels] (rt : Runtime) (σ : RtState) (d : DataMem) : Prop :=
  rt.Inv σ d ∧ LiveApart σ d ∧ GotSlots σ d

/-- The runtime's GOT slots are off the call's stack: the `S` bytes below RSP and the return
address. -/
def GotOffStack [Kraken.Labels] (m : MachineData) (S : Nat) : Prop :=
  ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ scratchRet m S (gotAddr l + BitVec.ofNat 64 i)

/-- A call into the runtime: the stack has `S` bytes below RSP, which with the return address are
apart from the runtime's memory, the runtime's invariant holds for `σ`, the live blocks are apart
from the runtime's memory and from each other, and mapped, and the runtime's GOT slots hold its
functions (`GotSlots`), off the stack (`GotOffStack`). -/
def RtPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  StackOk m S ∧ rt.Inv σ m.dmem ∧ LiveApart σ m.dmem ∧ (∀ p, scratchRet m S p → ¬ σ.own p) ∧
    GotSlots σ m.dmem ∧ GotOffStack m S

/-- **The hole**: the bytes from `2 ^ 62` to `2 ^ 63`, which the runtime (the allocator, the
thread-local storage loader, the pool) never maps (`HoleKept`, `TCB-runtime.md`). The
prover's Merkle sink keeps its model's flags there (user decision 11). -/
def InHole (p : BitVec 64) : Prop := 2 ^ 62 ≤ p.toNat ∧ p.toNat < 2 ^ 63

/-- No byte of the hole is data memory in `d`. -/
def HoleUnmapped (d : DataMem) : Prop := ∀ p, InHole p → (d.get? p).isNone

/-- **The runtime leaves the hole alone** across a call from `m` to `m'`: a byte of the hole that
was not data memory in `m` is still not in `m'`. Every trusted runtime contract whose post lets the
runtime write, take or hand out bytes that were unmapped adds this, so that the contracts alone say
that the runtime never maps the hole: a block it hands out is data memory (`Handed`), so it holds
no byte of the hole that was unmapped. -/
def HoleKept (m m' : MachineData) : Prop :=
  ∀ p, InHole p → (m.dmem.get? p).isNone → (m'.dmem.get? p).isNone

/-- Every byte of data memory of `d` outside `R` is still data memory in `d'`. -/
def KeptOff (R : BitVec 64 → Prop) (d d' : DataMem) : Prop :=
  ∀ p, ¬ R p → (d.get? p).isSome → (d'.get? p).isSome

/-- `m'` holds the callee-saved registers of `m`, and every byte of data memory of `m` outside `R`. -/
def SavedOff (R : BitVec 64 → Prop) (m m' : MachineData) : Prop :=
  (∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r) ∧ KeptOff R m.dmem m'.dmem

/-- The return of a call into the runtime that takes it from `σ` to `σ'`, to which the caller
gives `G`, and which may release the bytes `Rel` to the operating system. The callee-saved
registers are kept, and every mapped byte but the runtime's memory and `Rel` stays mapped: the C
library may unmap its own pages (glibc's `free` returns the top chunk with `sbrk`, and a thread's
heap or an mmapped chunk with `munmap`). Memory changes only where the runtime owns it, on the
scratch stack, in `G`, and where it was unmapped. The invariant holds for `σ'`, the live blocks are
apart from the runtime's memory and from each other and mapped, and the runtime owns only what it
owned, what was unmapped, and `G`. The runtime's GOT slots still hold its functions. -/
def RtPostRel [Kraken.Labels] (rt : Runtime) (S : Nat) (σ σ' : RtState) (G Rel : BitVec 64 → Prop)
    (m m' : MachineData) : Prop :=
  SavedOff (fun p ↦ σ.own p ∨ Rel p) m m' ∧ rt.Inv σ' m'.dmem ∧ LiveApart σ' m'.dmem ∧
    SameOutside m.dmem m'.dmem
      (fun p ↦ σ.own p ∨ scratch m S p ∨ G p ∨ (m.dmem.get? p).isNone) ∧
    (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ G p) ∧ GotSlots σ' m'.dmem ∧
    SameThreads σ σ'

/-- `RtPostRel` of a call that releases nothing but the runtime's own memory. -/
def RtPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ σ' : RtState) (G : BitVec 64 → Prop)
    (m m' : MachineData) : Prop :=
  RtPostRel rt S σ σ' G (fun _ ↦ False) m m'

/-- The call gives the runtime nothing: at its return the runtime owns only what it owned or what
was unmapped at its entry `m`. A contract whose `RtPost` names bytes `G` that the call only writes
(an out word, a static it initializes), not a block handed back to the allocator, adds this. -/
def NoGift (σ σ' : RtState) (m : MachineData) : Prop :=
  ∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone

/-- The runtime keeps every live heap block live. -/
def KeepsLive (σ σ' : RtState) : Prop := ∀ b ∈ σ.live, b ∈ σ'.live

/-- The panic and abort entries of the pinned prover (`rustc_prover/shim/asm`) that its code calls.
Each is a Rust function of type `!` or a C function that does not return (`abort`,
`_Unwind_Resume`): control that reaches one never comes back to its caller, and the run fails (the
process aborts, or the unwinding ends at the C entry point's error path). -/
def stopEntries : List Label := [
    "abort",
    "_Unwind_Resume",
    "_RNvCs5fGHjzWXRav_7___rustc26___rust_alloc_error_handler",
    "_RNvCs5fGHjzWXRav_7___rustc18___rust_start_panic",
    "_RNvCs5fGHjzWXRav_7___rustc17rust_begin_unwind",
    "_RNvCs5fGHjzWXRav_7___rustc10rust_panic",
    "_RNvNtCsgFX3jaOk65H_5alloc5alloc18handle_alloc_error",
    "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec17capacity_overflow",
    "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error",
    "_RNvNtCskADBYZwJmSU_4core4cell22panic_already_borrowed",
    "_RNvNtNtNtCskADBYZwJmSU_4core3num3imp9int_log1030panic_for_nonpositive_argument",
    "_RNvNtCskADBYZwJmSU_4core6option13expect_failed",
    "_RNvNtCskADBYZwJmSU_4core6option13unwrap_failed",
    "_RINvNtCskADBYZwJmSU_4core9panicking13assert_failedTjjEBM_ECs98BHyqgxN8V_20keccak256_x86v3clmul",
    "_RINvNtCskADBYZwJmSU_4core9panicking13assert_failedllECs8ZKwes1zzDd_3std",
    "_RINvNtCskADBYZwJmSU_4core9panicking13assert_failedNtNtNtCs7VU6Pm764Vb_21primitives_x86v3clmul5field8gf2_64x34F192BM_ECsfRVUItdVKpH_23lean_vm_core_x86v3clmul",
    "_RINvNtCskADBYZwJmSU_4core9panicking13assert_failedyyEB4_",
    "_RINvNtCskADBYZwJmSU_4core9panicking13assert_failedjjEB4_",
    "_RNvNtCskADBYZwJmSU_4core9panicking19assert_failed_inner",
    "_RNvNtCskADBYZwJmSU_4core9panicking5panic",
    "_RNvNtCskADBYZwJmSU_4core9panicking18panic_bounds_check",
    "_RNvNtCskADBYZwJmSU_4core9panicking19panic_cannot_unwind",
    "_RNvNtNtCskADBYZwJmSU_4core9panicking11panic_const23panic_const_div_by_zero",
    "_RNvNtNtCskADBYZwJmSU_4core9panicking11panic_const23panic_const_rem_by_zero",
    "_RNvNtCskADBYZwJmSU_4core9panicking9panic_fmt",
    "_RNvNtCskADBYZwJmSU_4core9panicking16panic_in_cleanup",
    "_RNvNtCskADBYZwJmSU_4core9panicking14panic_nounwind",
    "_RNvNtCskADBYZwJmSU_4core9panicking18panic_nounwind_fmt",
    "_RNvNtCskADBYZwJmSU_4core9panicking26panic_nounwind_nobacktrace",
    "_RNvNtCskADBYZwJmSU_4core6result13unwrap_failed",
    "_RNvNvNtCskADBYZwJmSU_4core5slice20copy_from_slice_impl17len_mismatch_fail",
    "_RNvNtNtCskADBYZwJmSU_4core5slice5index16slice_index_fail",
    "_RNvNtNtNtNtCskADBYZwJmSU_4core5slice4sort6shared9smallsort22panic_on_ord_violation",
    "_RNvNtCskADBYZwJmSU_4core3str16slice_error_fail",
    "_RNvNtCskADBYZwJmSU_4core3str19slice_error_fail_rt",
    "_RNvNtCs8ZKwes1zzDd_3std5alloc8rust_oom",
    "_RNvNtCs8ZKwes1zzDd_3std5panic13resume_unwind",
    "_RINvNtCs8ZKwes1zzDd_3std9panicking11begin_panicReEB4_",
    "_RNvNtCs8ZKwes1zzDd_3std9panicking15panic_with_hook",
    "_RNvNtCs8ZKwes1zzDd_3std9panicking13resume_unwind",
    "_RNvNtCs8ZKwes1zzDd_3std7process5abort",
    "_RNvNtNtCs8ZKwes1zzDd_3std6thread5local18panic_access_error"]

/-- The stop entries that end the process at once (std's allocation failure does: `std::alloc::rust_oom` aborts). -/
def abortEntries : List Label := [
    "_RNvNtCsgFX3jaOk65H_5alloc5alloc18handle_alloc_error",
    "_RNvCs5fGHjzWXRav_7___rustc26___rust_alloc_error_handler", "_RNvNtCs8ZKwes1zzDd_3std5alloc8rust_oom", "_RNvNtCs8ZKwes1zzDd_3std7process5abort"]

/-- `alloc::raw_vec::handle_error`. -/
def rawVecHandleErrorLabel : Label := "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error"

/-- `std::panic::resume_unwind`, which each dispatch site calls when a claim has panicked. -/
def resumeUnwindLabel : Label := "_RNvNtCs8ZKwes1zzDd_3std5panic13resume_unwind"

/-- The machine is at a stop entry. -/
def AtStop [Kraken.Labels] (st : MachineState) : Prop := ∃ l ∈ stopEntries, st.pc = Kraken.label! l

/-- **A contract whose run may stop**: from `entry`, in any state `m` satisfying `P`, the machine
inevitably either returns as in `Spec` (to `retOf m`, with RSP 8 above, in a state `m'` with
`Q m m'`) or reaches a stop entry. -/
def SpecOrStop [Host] (entry : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨ AtStop st)
    ⟨m, entry⟩

/-- **A contract whose run may stop only in `Stp`**: as `SpecOrStop`, and the state at the stop entry is one
of `Stp`. A state of `Stp` that is at no stop entry (`AtStop`) does not count as an end of the run. -/
def SpecOrStopIn [Host] (Stp : MachineState → Prop) (entry : Int64) (P : MachineData → Prop)
    (Q : MachineData → MachineData → Prop) : Prop :=
  ∀ m, P m → Eventually (step1 Host.exe)
    (fun st ↦ (st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧ Q m st.data) ∨
      (AtStop st ∧ Stp st))
    ⟨m, entry⟩

end

end ProverAsm.Runtime
