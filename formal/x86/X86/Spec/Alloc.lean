module

public import X86.Spec.Frame

/-!
# The allocator's contracts

`malloc`, `calloc`, `posix_memalign`, `realloc` and `free` are libc's, outside the binary: traps in the program, where
the machine takes one step of their contracts (`XHost0.ext`, `stepX`). `Libc` says the host's external functions are
these contracts: an allocation returns only on success (`Success`, `PmSuccess`), or aborts the run, an allocation
request failed (the binary's immediate-abort handling ends the process, `Contract.aborts`). From it,
`Libc.mallocOk : Spec (Labels.label "malloc") MallocPre (Success MallocPost)`, its weakening `Libc.malloc` to
`MallocPost`, and so on are theorems. `free` of a live block returns only if the registry can drop the block
(`Libc.freeOk`, a property of the model).

The model: `DataMem` is the program's view of memory, as for CompCert's external calls. The C library's own state is not
in it: the allocator's bookkeeping (chunk headers, arenas, free lists) and the thread's `errno`, which glibc's allocator
may set on success. The model faults on any access to a byte that is not data memory, so a proof of a contract
certifies that the program never touches them. An allocation makes bytes data memory that were not; `free` makes a
live block's bytes not data memory again, so a later allocation may reuse them. Which blocks are live, and their sizes,
is ghost state: `AllocModel.live`, read from a ghost region (`AllocModel.base`, `size`) where no program data lives, so
a program write elsewhere keeps it (`live_congr`); the null address is never live (`live_null`). Each call may also
write `AllocModel.stack` bytes below its entry RSP. An allocation returns a block with no entry before (`Adds.was`,
`ReallocPost`'s last clause). `RegInv`, the registry's invariant, is what the end statement assumes of the registry at
its entry.
-/

namespace X86

@[expose] public section

/-- The allocator's ghost state and stack use. -/
class AllocModel where
  /-- The ghost region holding the registry of live blocks. -/
  base : BitVec 64
  size : Nat
  base_nw : NoWrap base size
  /-- The live block at an address, its requested size. -/
  live : DataMem → BitVec 64 → Option Nat
  live_congr : ∀ {d d' : DataMem},
    (∀ i < size, d'.get? (base + BitVec.ofNat 64 i) = d.get? (base + BitVec.ofNat 64 i)) → live d' = live d
  /-- The bytes of stack below its entry RSP an allocator call may write. -/
  stack : Nat
  /-- The null address is no block (an allocation's success is nonnull). -/
  live_null : ∀ d, live d 0 = none

namespace Alloc

open AllocModel

variable [AllocModel]

/-- The stack an allocator call may use: `stack` bytes below RSP, then the return address. -/
def win (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 stack

/-- What every allocator call needs: its stack and return address data memory, not wrapping, apart from the
registry; DF clear, as at a call. -/
structure Base (m : MachineData) : Prop where
  sp : stack ≤ (rspOf m).toNat
  wMap : Mapped m.dmem (win m) (stack + 8)
  wNw : NoWrap (win m) (stack + 8)
  wG : Apart (win m) (stack + 8) base size
  df : m.df = false

/-- A live block's bytes data memory, not wrapping, apart from the registry and the call's stack. -/
def Owned (m : MachineData) (p : BitVec 64) (n : Nat) : Prop :=
  live m.dmem p = some n ∧ Mapped m.dmem p n ∧ NoWrap p n ∧ Apart p n base size ∧ Apart p n (win m) (stack + 8)

/-- A fresh block: `n` bytes at `p`, not data memory before, data memory after, not wrapping, apart from the
registry. -/
def Fresh (d d' : DataMem) (p : BitVec 64) (n : Nat) : Prop :=
  NoWrap p n ∧ (∀ i < n, d.get? (p + BitVec.ofNat 64 i) = none) ∧ Mapped d' p n ∧ Apart p n base size

/-- The registry the same. -/
def Same (d d' : DataMem) : Prop := ∀ q, live d' q = live d q

/-- The registry gains `p ↦ n`, every other entry kept; `p` had no entry (an allocator never returns a live block).
`.1` and `.2` are the first two fields, as when this was a conjunction. -/
structure Adds (d d' : DataMem) (p : BitVec 64) (n : Nat) : Prop where
  new : live d' p = some n
  keep : ∀ q, q ≠ p → live d' q = live d q
  was : live d p = none

/-- **The registry's invariant**: every live block's first byte and its bytes data memory, and no other entry inside
it. Libc's allocator keeps it (allocations of nonzero size, `free`, `realloc`). -/
def RegInv (d : DataMem) : Prop :=
  ∀ p n, live d p = some n →
    (d.get? p).isSome ∧ Mapped d p n ∧ ∀ q, q ≠ p → InRange p n q → live d q = none

/-- A call's frame: every byte outside `R`, the registry and the call's stack as it was. -/
def AFrame (m m' : MachineData) (R : BitVec 64 → Prop) : Prop :=
  SameOutside m.dmem m'.dmem (fun q => R q ∨ InRange base size q ∨ InRange (win m) stack q)

/-- What a call that may free keeps: the callee-saved registers, DF, and every byte outside `R` that was data memory. -/
def SavedOut (m m' : MachineData) (R : BitVec 64 → Prop) : Prop :=
  (∀ r, calleeSaved r = true → reg m' r = reg m r) ∧
    (∀ q, ¬R q → (m.dmem.get? q).isSome → (m'.dmem.get? q).isSome) ∧ m'.df = m.df

/-- `malloc(n)`. -/
def MallocPre (m : MachineData) : Prop := Base m

/-- Null with nothing allocated, or a fresh block of `n` bytes, 16-byte aligned (glibc's `MALLOC_ALIGNMENT`). -/
def MallocPost (m m' : MachineData) : Prop :=
  (reg m' .rax = 0 → Same m.dmem m'.dmem ∧ AFrame m m' fun _ => False) ∧
  (reg m' .rax ≠ 0 → Fresh m.dmem m'.dmem (reg m' .rax) (reg m .rdi).toNat ∧ (reg m' .rax).toNat % 16 = 0 ∧
    Adds m.dmem m'.dmem (reg m' .rax) (reg m .rdi).toNat ∧ AFrame m m' (InRange (reg m' .rax) (reg m .rdi).toNat)) ∧
  Saved m m'

/-- `calloc(k, s)`. -/
def CallocPre (m : MachineData) : Prop := Base m

/-- As `malloc` of `k * s` bytes (null if that overflows), the bytes zero. -/
def CallocPost (m m' : MachineData) : Prop :=
  (reg m' .rax = 0 → Same m.dmem m'.dmem ∧ AFrame m m' fun _ => False) ∧
  (reg m' .rax ≠ 0 → (reg m .rdi).toNat * (reg m .rsi).toNat < 2 ^ 64 ∧
    Fresh m.dmem m'.dmem (reg m' .rax) ((reg m .rdi).toNat * (reg m .rsi).toNat) ∧
    (∀ i < (reg m .rdi).toNat * (reg m .rsi).toNat, m'.dmem.get? (reg m' .rax + BitVec.ofNat 64 i) = some 0) ∧
    (reg m' .rax).toNat % 16 = 0 ∧ Adds m.dmem m'.dmem (reg m' .rax) ((reg m .rdi).toNat * (reg m .rsi).toNat) ∧
    AFrame m m' (InRange (reg m' .rax) ((reg m .rdi).toNat * (reg m .rsi).toNat))) ∧
  Saved m m'

/-- `posix_memalign(memptr, align, n)`: the result's word data memory, apart from the call's stack and the
registry. -/
structure PosixMemalignPre (m : MachineData) : Prop where
  call : Base m
  pMap : Mapped m.dmem (reg m .rdi) 8
  pNw : NoWrap (reg m .rdi) 8
  pW : Apart (reg m .rdi) 8 (win m) (stack + 8)
  pG : Apart (reg m .rdi) 8 base size

/-- EAX zero: `*memptr` a fresh nonnull block of `n` bytes, aligned to `align` when that is a power of two and a
multiple of 8; else nothing allocated and `*memptr` untouched. -/
def PosixMemalignPost (m m' : MachineData) : Prop :=
  ((reg m' .rax).toNat % 2 ^ 32 = 0 → word m'.dmem (reg m .rdi) ≠ 0 ∧
    Fresh m.dmem m'.dmem (word m'.dmem (reg m .rdi)) (reg m .rdx).toNat ∧
    ((reg m .rsi).toNat = 2 ^ (reg m .rsi).toNat.log2 → 8 ∣ (reg m .rsi).toNat →
      (word m'.dmem (reg m .rdi)).toNat % (reg m .rsi).toNat = 0) ∧
    Adds m.dmem m'.dmem (word m'.dmem (reg m .rdi)) (reg m .rdx).toNat ∧
    AFrame m m' (fun q => InRange (reg m .rdi) 8 q ∨ InRange (word m'.dmem (reg m .rdi)) (reg m .rdx).toNat q)) ∧
  ((reg m' .rax).toNat % 2 ^ 32 ≠ 0 → Same m.dmem m'.dmem ∧ AFrame m m' fun _ => False) ∧
  Saved m m'

/-- `free(p)`: null, or a live block. -/
def FreePre (m : MachineData) : Prop :=
  Base m ∧ (reg m .rdi = 0 ∨ ∃ n, Owned m (reg m .rdi) n)

/-- Null: nothing. A live block: its bytes no longer data memory, its entry gone, every other byte as it was. -/
def FreePost (m m' : MachineData) : Prop :=
  (reg m .rdi = 0 → Same m.dmem m'.dmem ∧ AFrame m m' (fun _ => False) ∧ SavedOut m m' fun _ => False) ∧
  (∀ n, live m.dmem (reg m .rdi) = some n → reg m .rdi ≠ 0 →
    (∀ i < n, m'.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) = none) ∧ live m'.dmem (reg m .rdi) = none ∧
    (∀ q, q ≠ reg m .rdi → live m'.dmem q = live m.dmem q) ∧ AFrame m m' (InRange (reg m .rdi) n) ∧
    SavedOut m m' (InRange (reg m .rdi) n))

/-- `realloc(p, n)`: `n` nonzero (Rust's `GlobalAlloc::realloc` contract); `p` null or a live block. -/
def ReallocPre (m : MachineData) : Prop :=
  Base m ∧ (reg m .rsi) ≠ 0 ∧ (reg m .rdi = 0 ∨ ∃ old, Owned m (reg m .rdi) old)

/-- The old block's size, zero for null. -/
def oldOf (m : MachineData) : Nat := ((live m.dmem (reg m .rdi)).getD 0)

/-- Null: the old block kept, nothing else. Else a 16-byte aligned block of `n` bytes at RAX holding the old block's
first `min old n` bytes; its bytes past the old block were not data memory; the old block's bytes past it no longer
are; the registry moves the entry, and a moved block's address had no entry (an allocator never returns a live
block). -/
def ReallocPost (m m' : MachineData) : Prop :=
  (reg m' .rax = 0 → Same m.dmem m'.dmem ∧ AFrame m m' (fun _ => False) ∧ SavedOut m m' fun _ => False) ∧
  (reg m' .rax ≠ 0 →
    NoWrap (reg m' .rax) (reg m .rsi).toNat ∧ Mapped m'.dmem (reg m' .rax) (reg m .rsi).toNat ∧
    Apart (reg m' .rax) (reg m .rsi).toNat base size ∧ (reg m' .rax).toNat % 16 = 0 ∧
    (∀ i < min (oldOf m) (reg m .rsi).toNat,
      m'.dmem.get? (reg m' .rax + BitVec.ofNat 64 i) = m.dmem.get? (reg m .rdi + BitVec.ofNat 64 i)) ∧
    (∀ i < (reg m .rsi).toNat, ¬InRange (reg m .rdi) (oldOf m) (reg m' .rax + BitVec.ofNat 64 i) →
      m.dmem.get? (reg m' .rax + BitVec.ofNat 64 i) = none) ∧
    (∀ i < oldOf m, ¬InRange (reg m' .rax) (reg m .rsi).toNat (reg m .rdi + BitVec.ofNat 64 i) →
      m'.dmem.get? (reg m .rdi + BitVec.ofNat 64 i) = none) ∧
    live m'.dmem (reg m' .rax) = some (reg m .rsi).toNat ∧
    (reg m .rdi ≠ 0 → reg m .rdi ≠ reg m' .rax → live m'.dmem (reg m .rdi) = none) ∧
    (∀ q, q ≠ reg m .rdi → q ≠ reg m' .rax → live m'.dmem q = live m.dmem q) ∧
    AFrame m m' (fun q => InRange (reg m .rdi) (oldOf m) q ∨ InRange (reg m' .rax) (reg m .rsi).toNat q) ∧
    SavedOut m m' (InRange (reg m .rdi) (oldOf m)) ∧
    (reg m' .rax ≠ reg m .rdi → live m.dmem (reg m' .rax) = none))

/-! ## libc's allocator as the host's external functions -/

/-- An allocation's success: its postcondition with a nonnull result. -/
def Success (Q : MachineData → MachineData → Prop) (m m' : MachineData) : Prop := Q m m' ∧ reg m' .rax ≠ 0

/-- `posix_memalign`'s success: its postcondition with EAX zero. -/
def PmSuccess (m m' : MachineData) : Prop := PosixMemalignPost m m' ∧ (reg m' .rax).toNat % 2 ^ 32 = 0

variable [XHost0]

/-- A libc call's postcondition `Q` with the caller's `%fs` base kept: no libc function the program calls moves the
thread's thread-local storage. -/
def FsKept (Q : MachineData → MachineData → Prop) (m m' : MachineData) : Prop :=
  Q m m' ∧ m'.regs.fsBase = m.regs.fsBase

/-- **libc's allocator**: the host's external functions at `malloc`, `calloc`, `posix_memalign` and `realloc` return
only on success and may abort the run (an allocation request failed); `free` returns, from every state of its
precondition (`freeOk`: the registry can drop a live block). Each keeps the caller's `%fs` base (`FsKept`), as does
every external function of the host (`fsKept`). -/
structure Libc : Prop where
  mallocC : XHost0.ext (Labels.label "malloc") = some ⟨MallocPre, FsKept (Success MallocPost), true⟩
  callocC : XHost0.ext (Labels.label "calloc") = some ⟨CallocPre, FsKept (Success CallocPost), true⟩
  posixMemalignC : XHost0.ext (Labels.label "posix_memalign") = some ⟨PosixMemalignPre, FsKept PmSuccess, true⟩
  reallocC : XHost0.ext (Labels.label "realloc") = some ⟨ReallocPre, FsKept (Success ReallocPost), true⟩
  freeC : XHost0.ext (Labels.label "free") = some ⟨FreePre, FsKept FreePost, false⟩
  freeOk : ∀ m, FreePre m → ∃ d, FsKept FreePost m d ∧ rspOf d = rspOf m + 8#64
  fsKept : ∀ a c, XHost0.ext a = some c → ∀ m m', c.post m m' → m'.regs.fsBase = m.regs.fsBase

theorem Libc.mallocOk (h : Libc) : Spec (Labels.label "malloc") MallocPre (Success MallocPost) :=
  Spec.of_ext h.mallocC nofun fun _ _ _ hq => hq.1

theorem Libc.malloc (h : Libc) : Spec (Labels.label "malloc") MallocPre MallocPost :=
  Spec.of_ext h.mallocC nofun fun _ _ _ hq => hq.1.1

theorem Libc.callocOk (h : Libc) : Spec (Labels.label "calloc") CallocPre (Success CallocPost) :=
  Spec.of_ext h.callocC nofun fun _ _ _ hq => hq.1

theorem Libc.calloc (h : Libc) : Spec (Labels.label "calloc") CallocPre CallocPost :=
  Spec.of_ext h.callocC nofun fun _ _ _ hq => hq.1.1

theorem Libc.posixMemalignOk (h : Libc) : Spec (Labels.label "posix_memalign") PosixMemalignPre PmSuccess :=
  Spec.of_ext h.posixMemalignC nofun fun _ _ _ hq => hq.1

theorem Libc.posixMemalign (h : Libc) : Spec (Labels.label "posix_memalign") PosixMemalignPre PosixMemalignPost :=
  Spec.of_ext h.posixMemalignC nofun fun _ _ _ hq => hq.1.1

theorem Libc.reallocOk (h : Libc) : Spec (Labels.label "realloc") ReallocPre (Success ReallocPost) :=
  Spec.of_ext h.reallocC nofun fun _ _ _ hq => hq.1

theorem Libc.realloc (h : Libc) : Spec (Labels.label "realloc") ReallocPre ReallocPost :=
  Spec.of_ext h.reallocC nofun fun _ _ _ hq => hq.1.1

theorem Libc.free (h : Libc) : Spec (Labels.label "free") FreePre FreePost :=
  Spec.of_ext h.freeC (fun _ => h.freeOk) fun _ _ _ hq => hq.1

end Alloc

end

end X86
