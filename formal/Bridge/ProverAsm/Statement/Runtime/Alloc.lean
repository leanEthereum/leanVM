module

public import Bridge.ProverAsm.Statement.Runtime.Basic

/-!
# The allocator's contracts

The pinned prover links the C library's allocator. Rust's allocation entries (`__rust_alloc`,
`__rust_alloc_zeroed`, `__rust_realloc`) are code in the pinned assembly, and the prover inlines
`__rust_dealloc` (a call of `free`) and most calls of `__rust_alloc` (a call of `malloc`). So the
contracts this module assumes are the C library's, at the labels its code calls: `malloc`,
`calloc`, `realloc`, `posix_memalign` and `free`. Each is stated for every runtime state `σ`
(`Runtime/Basic.lean`): the memory the runtime owns and the live heap blocks. Each takes and leaves
the direction flag clear (`m.df = false`), as the System V ABI requires at a call and a return.

- An allocation can fail: it returns a null pointer (or a nonzero error code, for
  `posix_memalign`), the live blocks are unchanged, and the caller keeps its memory. The prover
  then calls `handle_alloc_error`, a stop entry (`stopEntries`).
- An allocation asks for a positive size: glibc's `malloc(0)` hands out a block of no bytes, which
  `RtPost`'s `LiveMapped` rules out among the live blocks.
- A block handed out (`Handed`) comes from the runtime's memory or from memory that was unmapped,
  is data memory that does not wrap around, and leaves the runtime's memory and the scratch stack.
  Its alignment is the C library's: `malloc`'s result is aligned to each power of two up to `16`
  that is at most the size (`MallocAligned`), as Rust's `System` allocator assumes. Like every
  live block (`LiveMapped`, which `RtPost` states of the new runtime state), it is nonempty and
  ends strictly below `2 ^ 64`.
- `free` takes back a live block: the runtime may own its bytes afterwards.
- Every call leaves the hole alone (`HoleKept`): it maps no byte of `[2^62, 2^63)` that was
  unmapped, so no block it hands out holds one.

Rust's allocation entries have contracts in the shape of Rust's `GlobalAlloc` (`RustAllocSpec`,
`RustAllocZeroedSpec`, `RustReallocSpec`). They are not assumed, and their proofs belong to the
prover's proofs. All three follow from the C library's contracts and the entries' code.
`RustAllocZeroedSpec` has a corrected precondition (issue #17): an alignment of at most the size is
at most `16`. It is proved (`rust_alloc_zeroed_spec`, `ProverAsm/Runtime/X64/RustAllocZeroed.lean`);
its status and the open point at one of its calls are in `TCB-runtime.md`. Like the C library's,
each takes and leaves the direction flag clear.
-/

namespace ProverAsm.Runtime

open NativeRustcX64

@[expose] public section

/-- The `n` bytes from `p` were handed out by a call from `m` to `m'` that took the runtime from
`σ` to `σ'`, the caller giving it `G`: they are data memory in `m'` that does not wrap around, each
was the runtime's, unmapped in `m` or in `G`, and none is the runtime's in `σ'`, on the scratch
stack of `S` bytes or in the return address. -/
def Handed (S : Nat) (σ σ' : RtState) (G : BitVec 64 → Prop) (m m' : MachineData)
    (p : BitVec 64) (n : Nat) : Prop :=
  Mapped m'.dmem p n ∧ NoWrap p n ∧ ∀ i < n,
    (σ.own (p + BitVec.ofNat 64 i) ∨ (m.dmem.get? (p + BitVec.ofNat 64 i)).isNone ∨
      G (p + BitVec.ofNat 64 i)) ∧
    ¬ σ'.own (p + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (p + BitVec.ofNat 64 i)

/-- `p` is aligned to every power of two up to `16` that is at most `n`. -/
def MallocAligned (n : Nat) (p : BitVec 64) : Prop :=
  ∀ k ≤ 4, 2 ^ k ≤ n → p.toNat % 2 ^ k = 0

/-- An allocation of `n` bytes from `m` to `m'`, with the result `p`, took the runtime from `σ` to
`σ'`: either it failed (`p` is `0`, the caller gives nothing, the live blocks are unchanged), or `p`
is a handed-out block of `n` bytes aligned to `align` that is now live, so `0 < n < 2 ^ 63` and the
block ends strictly below `2 ^ 64` (`RtPost`'s `LiveMapped`: glibc fails on a size above
`PTRDIFF_MAX`). Either way the hole is left alone (`HoleKept`). -/
def Allocated [Kraken.Labels] (rt : Runtime) (S : Nat) (σ σ' : RtState) (m m' : MachineData)
    (p : BitVec 64) (n : Nat) (align : BitVec 64 → Prop) : Prop :=
  RtPost rt S σ σ' (fun _ ↦ False) m m' ∧
    ((p = 0 ∧ σ'.live = σ.live) ∨
      (p ≠ 0 ∧ Handed S σ σ' (fun _ ↦ False) m m' p n ∧ align p ∧ σ'.live = (p, n) :: σ.live)) ∧
    HoleKept m m'

/-- `malloc(n)` (RDI) of `n > 0` bytes. -/
def MallocSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "malloc")
    (fun m ↦ RtPre rt S σ m ∧ 0 < (reg m .rdi).toNat ∧ m.df = false)
    (fun m m' ↦ (∃ σ', Allocated rt S σ σ' m m' (reg m' .rax) (reg m .rdi).toNat
      (MallocAligned (reg m .rdi).toNat)) ∧ m'.df = false)

/-- `calloc(k, n)`'s postcondition (RDI, RSI): as `malloc(k * n)`, and a block handed out holds
zeros. If `k * n` overflows, the call fails. -/
def CallocPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  let n := (reg m .rdi).toNat * (reg m .rsi).toNat; let p := reg m' .rax
  ∃ σ', Allocated rt S σ σ' m m' p n (MallocAligned n) ∧
    (p ≠ 0 → n < 2 ^ 64 ∧ BytesAt m'.dmem p (List.replicate n 0))

/-- `calloc(k, n)` (RDI, RSI) of `k * n > 0` bytes. -/
def CallocSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "calloc")
    (fun m ↦ RtPre rt S σ m ∧ 0 < (reg m .rdi).toNat * (reg m .rsi).toNat ∧ m.df = false)
    (fun m m' ↦ CallocPost rt S σ m m' ∧ m'.df = false)

/-- `realloc(p, n)` (RDI, RSI) of the live block of `n0` bytes at `p`, data memory that does not
wrap around (the caller's: the runtime does not own a live block) and apart from the scratch stack
and the return address (`scratchRet`), to `n > 0` bytes. On failure
(RAX is `0`) the block stays live and unchanged. Otherwise RAX is a handed-out block of `n` bytes,
which may reuse the old block's bytes, holding the old block's first `min n0 n` bytes; it replaces
the old block among the live blocks, whose bytes outside the new block may be unmapped. Either way the hole is left alone (`HoleKept`). -/
def ReallocSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ n0, Spec (Kraken.label! "realloc")
    (fun m ↦ RtPre rt S σ m ∧ (reg m .rdi, n0) ∈ σ.live ∧ Mapped m.dmem (reg m .rdi) n0 ∧
      NoWrap (reg m .rdi) n0 ∧ (∀ i < n0, ¬ scratchRet m S (reg m .rdi + BitVec.ofNat 64 i)) ∧
      0 < (reg m .rsi).toNat ∧ m.df = false)
    (fun m m' ↦ let p := reg m .rdi; let n := (reg m .rsi).toNat; let q := reg m' .rax
      (∃ σ', ((q = 0 ∧ RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live) ∨
        (q ≠ 0 ∧ RtPostRel rt S σ σ' (InRange p n0) (InRange p n0) m m' ∧ Handed S σ σ' (InRange p n0) m m' q n ∧
          MallocAligned n q ∧ BytesAt m'.dmem q (bytesOf m.dmem p (min n0 n)) ∧
          σ'.live = (q, n) :: σ.live.erase (p, n0))) ∧ HoleKept m m') ∧ m'.df = false)

/-- `posix_memalign(out, align, n)` (RDI, RSI, RDX), with `align` a power of two and a multiple of
`8`, `n > 0`, and the 8 bytes at `out` the caller's, apart from the scratch stack and the return
address (`scratchRet`) and from the runtime's GOT slots. On success (EAX is `0`) `out` holds a handed-out
block of `n` bytes aligned to `align`, now live; the call writes `out` but does not give it to the
runtime (`NoGift`). On failure memory is as `RtPost` allows and the live
blocks are unchanged. Either way the hole is left alone (`HoleKept`). -/
def PosixMemalignPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m : MachineData) : Prop :=
  let out := reg m .rdi; let a := (reg m .rsi).toNat
  RtPre rt S σ m ∧ (∃ k, 3 ≤ k ∧ a = 2 ^ k) ∧ Mapped m.dmem out 8 ∧ NoWrap out 8 ∧
    (∀ i < 8, ¬ σ.own (out + BitVec.ofNat 64 i) ∧ ¬ scratchRet m S (out + BitVec.ofNat 64 i)) ∧
    GotApart out 8 ∧ 0 < (reg m .rdx).toNat

def PosixMemalignPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (m m' : MachineData) : Prop :=
  let out := reg m .rdi; let a := (reg m .rsi).toNat; let n := (reg m .rdx).toNat
  ∃ σ', (((reg m' .rax).setWidth 32 = 0 ∧ ∃ q : BitVec 64,
      RtPost rt S σ σ' (InRange out 8) m m' ∧ NoGift σ σ' m ∧ WordAt m'.dmem out 8 q.toNat ∧
      Handed S σ σ' (fun _ ↦ False) m m' q n ∧ q.toNat % a = 0 ∧
      σ'.live = (q, n) :: σ.live) ∨
    ((reg m' .rax).setWidth 32 ≠ 0 ∧ RtPost rt S σ σ' (fun _ ↦ False) m m' ∧
      σ'.live = σ.live)) ∧ HoleKept m m'

def PosixMemalignSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! "posix_memalign")
    (fun m ↦ PosixMemalignPre rt S σ m ∧ m.df = false)
    (fun m m' ↦ PosixMemalignPost rt S σ m m' ∧ m'.df = false)

/-- `free(p)`'s precondition (RDI): a null pointer, or the live block of `n` bytes at `p`, data
memory that does not wrap around, off the callee's stack and the return address (`free` writes its bookkeeping into
the block, or unmaps it). -/
def FreePre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (n : Nat) (m : MachineData) : Prop :=
  let p := reg m .rdi
  RtPre rt S σ m ∧ (p = 0 ∨ ((p, n) ∈ σ.live ∧ Mapped m.dmem p n ∧ NoWrap p n ∧
    ∀ i < n, ¬ scratchRet m S (p + BitVec.ofNat 64 i)))

/-- `free(p)`'s postcondition: the runtime takes the block back, may unmap it with pages of its own, and leaves the hole alone
(`HoleKept`). -/
def FreePost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (n : Nat) (m m' : MachineData) :
    Prop :=
  let p := reg m .rdi
  ∃ σ', ((p = 0 ∧ RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live) ∨
    (p ≠ 0 ∧ RtPostRel rt S σ σ' (InRange p n) (InRange p n) m m' ∧ σ'.live = σ.live.erase (p, n))) ∧
    HoleKept m m'

/-- `free(p)` (RDI) of a null pointer, or of the live block of `n` bytes at `p`, which the runtime
takes back. -/
def FreeSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ n, Spec (Kraken.label! "free") (fun m ↦ FreePre rt S σ n m ∧ m.df = false)
    (fun m m' ↦ FreePost rt S σ n m m' ∧ m'.df = false)

/-- `__rust_alloc`'s label in the pinned prover. -/
def rustAllocLabel : Label := "_RNvCs5fGHjzWXRav_7___rustc12___rust_alloc"

/-- `__rust_alloc_zeroed`'s label in the pinned prover. -/
def rustAllocZeroedLabel : Label := "_RNvCs5fGHjzWXRav_7___rustc19___rust_alloc_zeroed"

/-- `__rust_realloc`'s label in the pinned prover. -/
def rustReallocLabel : Label := "_RNvCs5fGHjzWXRav_7___rustc14___rust_realloc"

/-- A Rust layout's alignment: a power of two. -/
def PowTwo (a : Nat) : Prop := ∃ k, a = 2 ^ k

/-- `__rust_alloc(size, align)` (RDI, RSI), `GlobalAlloc::alloc` of a layout of nonzero size: a
failure or a live block of `size` bytes aligned to `align`. The direction flag is clear at the call
and at the return, as the System V ABI requires and the C library's contracts take it. -/
def RustAllocSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! rustAllocLabel)
    (fun m ↦ RtPre rt S σ m ∧ 0 < (reg m .rdi).toNat ∧ PowTwo (reg m .rsi).toNat ∧ m.df = false)
    (fun m m' ↦ (∃ σ', Allocated rt S σ σ' m m' (reg m' .rax) (reg m .rdi).toNat
      (fun p ↦ p.toNat % (reg m .rsi).toNat = 0)) ∧ m'.df = false)

/-- `__rust_alloc_zeroed(size, align)` (RDI, RSI): as `__rust_alloc`, and the block holds zeros.
An alignment of at most the size is at most `16`: the pinned code of `__rust_alloc_zeroed`
(`ProverX64V3Clmul.Isa.RustcRustAllocZeroed`) tests `align ≤ size` alone (`cmpq %rdi, %rsi`,
`jbe`) before its tail call of `calloc(size, 1)`, and `calloc`'s block is aligned only to the
powers of two up to `16` (`MallocAligned`). An alignment above the size goes to `posix_memalign`,
for any power of two. -/
def RustAllocZeroedSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! rustAllocZeroedLabel)
    (fun m ↦ RtPre rt S σ m ∧ 0 < (reg m .rdi).toNat ∧ PowTwo (reg m .rsi).toNat ∧
      ((reg m .rsi).toNat ≤ (reg m .rdi).toNat → (reg m .rsi).toNat ≤ 16) ∧ m.df = false)
    (fun m m' ↦ let n := (reg m .rdi).toNat; let p := reg m' .rax
      (∃ σ', Allocated rt S σ σ' m m' p n (fun p ↦ p.toNat % (reg m .rsi).toNat = 0) ∧
        (p ≠ 0 → BytesAt m'.dmem p (List.replicate n 0))) ∧ m'.df = false)

/-- `__rust_realloc(p, old, align, n)` (RDI, RSI, RDX, RCX), `GlobalAlloc::realloc` of the live
block of `old` bytes at `p`, data memory that does not wrap around and apart from the scratch stack
and the return address, to `n > 0` bytes: as `realloc`, with the block aligned to `align`, the hole
left alone (`HoleKept`). -/
def RustReallocSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ, Spec (Kraken.label! rustReallocLabel)
    (fun m ↦ RtPre rt S σ m ∧ (reg m .rdi, (reg m .rsi).toNat) ∈ σ.live ∧
      Mapped m.dmem (reg m .rdi) (reg m .rsi).toNat ∧ NoWrap (reg m .rdi) (reg m .rsi).toNat ∧
      (∀ i < (reg m .rsi).toNat, ¬ scratchRet m S (reg m .rdi + BitVec.ofNat 64 i)) ∧
      0 < (reg m .rcx).toNat ∧ PowTwo (reg m .rdx).toNat ∧ m.df = false)
    (fun m m' ↦ let p := reg m .rdi; let n0 := (reg m .rsi).toNat; let n := (reg m .rcx).toNat
      let q := reg m' .rax
      (∃ σ', ((q = 0 ∧ RtPost rt S σ σ' (fun _ ↦ False) m m' ∧ σ'.live = σ.live) ∨
        (q ≠ 0 ∧ RtPostRel rt S σ σ' (InRange p n0) (InRange p n0) m m' ∧ Handed S σ σ' (InRange p n0) m m' q n ∧
          q.toNat % (reg m .rdx).toNat = 0 ∧ BytesAt m'.dmem q (bytesOf m.dmem p (min n0 n)) ∧
          σ'.live = (q, n) :: σ.live.erase (p, n0))) ∧ HoleKept m m') ∧ m'.df = false)

end

end ProverAsm.Runtime
