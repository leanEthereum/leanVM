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
  back to the caller, and `SpecOrStop` is a contract whose run may end at one of them.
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

/-- The runtime: `Inv σ d` says that the runtime's data in `d` matches `σ`. A write outside the
memory the runtime owns keeps it (`inv_frame`), so the prover writes its own memory freely. The C
library that the prover is linked with is one runtime; the contracts hold for any runtime. -/
structure Runtime where
  Inv : RtState → DataMem → Prop
  inv_frame : ∀ σ d d', Inv σ d → (∀ p, σ.own p → d'.get? p = d.get? p) → Inv σ d'

/-- The live heap blocks are pairwise apart: two blocks handed out, in one call or in two, share no
byte. -/
def LiveDisjoint (σ : RtState) : Prop :=
  σ.live.Pairwise fun b b' ↦ Apart b.1 b.2 b'.1 b'.2

/-- Every live heap block is data memory in `d` that does not wrap around, at a nonzero address,
of fewer than `2 ^ 63` bytes and at least one, ending strictly below `2 ^ 64`: the allocator hands
out only such blocks (a null pointer is a failure, glibc's allocators refuse a size above
`PTRDIFF_MAX`, the allocators' contracts ask for a positive size, and glibc's chunks end below the
top of the address space), and memory once mapped stays mapped. -/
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

theorem HoleKept.refl (m : MachineData) : HoleKept m m := fun _ _ h => h

theorem HoleKept.trans {m m' m'' : MachineData} (h : HoleKept m m') (h' : HoleKept m' m'') :
    HoleKept m m'' := fun p hp hn => h' p hp (h p hp hn)

/-- **A change of memory only on bytes mapped at the start leaves the hole alone**: a walk, whose
writes are to its regions, data memory, or a contract writing its pre's regions and the stack. -/
theorem HoleKept.of_sameOutside {m m' : MachineData} {R : BitVec 64 → Prop}
    (hs : SameOutside m.dmem m'.dmem R) (hR : ∀ p, R p → (m.dmem.get? p).isSome) : HoleKept m m' :=
  fun p _ hn => by
    rw [hs p fun hr => by have := hR p hr; rw [Option.isNone_iff_eq_none.mp hn] at this; cases this]
    exact hn

/-- The return of a call into the runtime that takes it from `σ` to `σ'` and to which the caller
gives `G`. The callee-saved registers and the mapped memory are kept. Memory changes only where the
runtime owns it, on the scratch stack, in `G`, and where it was unmapped. The invariant holds for
`σ'`, the live blocks are apart from the runtime's memory and from each other and mapped, and the
runtime owns only what it owned, what was unmapped, and `G`. The runtime's GOT slots still hold its
functions. -/
def RtPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ σ' : RtState) (G : BitVec 64 → Prop)
    (m m' : MachineData) : Prop :=
  Saved m m' ∧ rt.Inv σ' m'.dmem ∧ LiveApart σ' m'.dmem ∧
    SameOutside m.dmem m'.dmem
      (fun p ↦ σ.own p ∨ scratch m S p ∨ G p ∨ (m.dmem.get? p).isNone) ∧
    (∀ p, σ'.own p → σ.own p ∨ (m.dmem.get? p).isNone ∨ G p) ∧ GotSlots σ' m'.dmem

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

end

end ProverAsm.Runtime
