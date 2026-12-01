module

public import X86.Spec.Alloc
public import X86.Spec.Image

/-!
# The end statement of the x86 proofs (design skeleton)

What the proofs about the binary `fv_entry` are to conclude, stated over parameters that stand for what this project
cannot import yet: the end statement's target, `formal/`'s executable specification of `leanvm_fv_prove`
(`LeanVM.FvEntry.fvProve`, `formal/lean_vm/LeanVM/FvEntry/Prove.lean`), and the canonical guest's bytes. Nothing here
is proved; the statement is a `Prop` (`EndStatement`), and the theorem that proves it lives in the bridge project
that imports both this project and `formal/lean_vm` (see `end-design.md`).

**The statement.** Run from `leanvm_fv_prove`'s entry, with the canonical guest's bytes as its guest argument, any input
of at most `maxInputBytes` bytes (the deployed limit) and any output capacity, `stackBytes` of stack below the return
address, the program's data loaded at its addresses in the binary, and the pool idle with a thread count of at most 1,
on every input where the specification does not answer `Error::Prove` (which covers every input it proves), the machine
returns, or an allocation request failed (Abort, `X86.Contract.aborts`: the binary's immediate-abort handling ends the
process), and on return:

* if the specification writes `out`, RAX is `out`'s length and the output buffer starts with `out`;
* if it answers another error (`Decode`, `OutputTooSmall`, `Guest`), RAX is that error's code;
* the callee-saved registers and DF are kept, and every byte that was data memory is unchanged outside the output
  buffer, the stack below the entry RSP and the allocator's ghost registry. Data memory excludes the C library's own
  state, glibc's `errno` included (`X86/Spec/Alloc.lean`).

`fvProve` is `guestProve` over Keccak-f[1600] with the nonces below `2^64 - 1` (those `grind_from` tries) per proof
of work on the node `aggregate` builds (`formal/lean_vm/LeanVM/FvEntry/Node.lean`), so on the inputs it proves, the
binary writes the honest guest prover's proof bytes (`Proof.toBytes`), and `formal/`'s completeness
(`GuestProverComplete`) applies to that proof.

`Error::Prove` is excluded because it is also where the binary may never return: a proof-of-work search that finds no
nonce below `2^64 - 1` (`fvProve` answers `prove`, the Rust panics or loops), which `Spec`, a total-correctness
contract, cannot express.

**The assumptions** (`Assumptions`), hypotheses and never axioms, as `formal/AGENTS.md` asks of code outside the
binary:

* the host's external functions are libc's allocator (`Alloc.Libc`: an allocation returns on success or aborts;
  every external function keeps the caller's `%fs` base);
* the allocator model: its calls use at most `allocStackBytes` of stack (part of the entry's `stackBytes`), every
  live block ends below `2^47` (user-space addresses, so no block ends at the top of the address space) and starts
  above the null page, its ghost registry is not empty (`0 < size`) and lies above the null page (`4096 ≤ base`).

**The pool.** `stable_parallel::dispatch` is the program's own code, as are its worker loop and the spawn: the
statement assumes nothing of them. It reads the thread count (`NUM_THREADS`, which `main` sets before
`leanvm_fv_prove`) and the pool's state (`POOL`), both writable statics outside the image (`X86.Code.statics`), and
the calling thread's `IN_TASK` byte, at its `%fs` base plus the symbol's offset from the thread pointer
(`Labels.tpoff`). At the entry (`Args`) the pool is idle and unlocked with no worker spawned, `IN_TASK` is clear, and
all three are data memory apart from everything the run may write or reads as input. This statement is about a thread
count of at most 1 (`PreS`), where `dispatch` runs `call(data, 0, n)` inline on the dispatcher's stack;
`fv_entry`'s `main` sets one thread per core, so it covers the binary's runs only where that count is 1. On several
threads `dispatch` spawns workers (`pthread_create`, a trap here with no contract), which the multithreaded machine
(`X86.Cfg.ConcState`) models.

**The registry at the entry** (`Args.reg`): every live block's bytes data memory and no other entry inside a block
(`Alloc.RegInv`), which libc's allocator keeps.

**The null page** (addresses below 4096) holds no stack (`Args.stackLo`), no data memory at the entry
(`Args.nullPage`), no live block at any point (`Assumptions.liveHi`) and not the allocator's registry
(`Assumptions.baseLo`), as on Linux, which maps nothing there (`vm.mmap_min_addr`). An empty Rust vector's dangling
pointer (its alignment, at most 4095) is then apart from all four.

**Sizes.** The stack sizes are constants, not existentials (a size of `2^64` would make `Pre` empty and the statement
vacuous). The gate `X86.Pilot.EndGate.args_satisfiable` builds a state of `Args` with the image loaded, for any guest,
input and capacity up to `2^32`, in a host of the program with libc's allocator, and
`X86.Pilot.EndGateAssume.assumptions_hold` shows `Assumptions` in that host.
-/

namespace X86.End

open X86.Alloc X86.AllocModel

@[expose] public section

/-! ## The target -/

/-- **What the end statement is about**, as parameters. The bridge project instantiates them with `formal/`'s:
`Err := LeanVM.FvEntry.FvError`, `code := LeanVM.FvEntry.FvError.code`, `proveErr := .prove`,
`fvProve := LeanVM.FvEntry.fvProve`, and `guestBytes` the canonical guest's encoding (`Program::to_bytes` of
`aggregation::unified_guest`, as a literal the guest export writes), and `image := X86.Code.image`, the program's data
as `lake exe ingest` writes it, and `statics := X86.Code.statics`, its writable statics. -/
structure Target where
  /-- Why the binary wrote no proof (`fv_entry::Error`). -/
  Err : Type
  /-- The code `leanvm_fv_prove` returns for an error. -/
  code : Err → Int
  /-- `Error::Prove`, which the statement excludes. -/
  proveErr : Err
  /-- The bytes the binary writes for the input bytes into a buffer of the given capacity, or its error. -/
  fvProve : List UInt8 → Nat → Except Err (List UInt8)
  /-- The canonical guest's bytes. -/
  guestBytes : List UInt8
  /-- The program's data items, each with its label (`X86.Code.image`). -/
  image : DataTree
  /-- The program's writable statics, each with its label (`X86.Code.statics`). -/
  statics : DataTree

/-! ## The arguments (`leanvm_fv_prove(guest, guest_len, input, input_len, out, out_cap)`) -/

/-- **The stack the entry may use** below its return address: 4 MiB, half of Linux's default main-thread stack. The
allocator's calls take up to `allocStackBytes` of it. -/
def stackBytes : Nat := 2 ^ 22

/-- **The stack an allocator call may use** below its entry RSP (`AllocModel.stack`): 64 KiB. -/
def allocStackBytes : Nat := 2 ^ 16

/-- **The stack `dispatch` and a task may use together** below `dispatch`'s return address: 1 MiB, half of a pool
worker's stack (`stable_parallel`'s `STACK`, 2 MiB). -/
def poolStackBytes : Nat := 2 ^ 20

/-- **The deployed input limit**: `leanvm_fv_prove` is called with at most `2^32` bytes of input. The decoder bounds no
total length (each count it reads is a `u32`, their sum is not bounded), so the statement is about the deployed inputs
only, and the node's counts fit `u32` on them. -/
def maxInputBytes : Nat := 2 ^ 32

/-- The input bytes: `input_len` (RCX) bytes from `input` (RDX). -/
def inputOf (m : MachineData) : List UInt8 := bytesOf m.dmem (reg m .rdx) (reg m .rcx).toNat

/-- The output buffer: `out` (R8). -/
def outOf (m : MachineData) : BitVec 64 := reg m .r8

/-- The output capacity: `out_cap` (R9). -/
def capOf (m : MachineData) : Nat := (reg m .r9).toNat

/-- The stack window of a call that may use `S` bytes below its return address. -/
def stackWin (S : Nat) (m : MachineData) : BitVec 64 := rspOf m - BitVec.ofNat 64 S

/-- Every byte that was data memory in `d` and lies outside `R` holds what it held. Bytes allocated and freed
during the call are not data memory before or after; a block left allocated would be new data memory, which this
does not forbid. -/
def KeptOutside (d d' : DataMem) (R : BitVec 64 → Prop) : Prop :=
  ∀ p, (d.get? p).isSome → ¬ R p → d'.get? p = d.get? p

section

variable [AllocModel]

/-- The bytes a call may change: the output buffer, the stack window and the allocator's registry. -/
def Changes (S : Nat) (m : MachineData) (p : BitVec 64) : Prop :=
  InRange (outOf m) (capOf m) p ∨ InRange (stackWin S m) S p ∨ InRange base size p

end

/-! ## The pool's statics -/

/-- `stable_parallel::POOL`, the pool's state: 72 bytes, the job at `0x00..0x20`, `counter` at `0x20`, `panic` at
`0x28`, the dispatchers' lock at `0x30`, `published` at `0x34`, `sleeping` at `0x38`, `running` at `0x3c`,
`started` at `0x40`. -/
def poolLabel : Label := "_RNvCs6Asrera4wPK_15stable_parallel4POOL"

/-- `stable_parallel::NUM_THREADS`, the thread count (8 bytes). -/
def numThreadsLabel : Label := "_RNvCs6Asrera4wPK_15stable_parallel11NUM_THREADS"

/-- `stable_parallel::IN_TASK`, a byte of each thread's thread-local storage: set while the thread runs a task. -/
def inTaskLabel : Label := "_RNvNCNKNvCs6Asrera4wPK_15stable_parallel7IN_TASK0s_023___RUST_STD_INTERNAL_VAL"

section

variable [Labels]

/-- `POOL`'s address. -/
def poolAddr : BitVec 64 := (Labels.label poolLabel).toBitVec

/-- `NUM_THREADS`'s address. -/
def numThreadsAddr : BitVec 64 := (Labels.label numThreadsLabel).toBitVec

/-- The `IN_TASK` byte of the thread in `m`: its `%fs` base plus the symbol's offset from the thread pointer. -/
def inTaskAddr (m : MachineData) : BitVec 64 := m.regs.fsBase.toBitVec + (Labels.tpoff inTaskLabel).toBitVec

/-- The thread count. -/
def numThreads (m : MachineData) : Nat := (word m.dmem numThreadsAddr).toNat

/-- `POOL`'s bytes that are zero while it is idle, unlocked, with no job published and no worker spawned: `panic`,
the lock, `published`, `sleeping`, `running` and `started` (`0x28..0x41`). -/
def poolIdleOff (i : Nat) : Prop := 0x28 ≤ i ∧ i < 0x41

/-- The statics' regions in `m`: `POOL`, `NUM_THREADS`, the thread's `IN_TASK` byte. -/
def staticsOf (m : MachineData) : List (BitVec 64 × Nat) := [(poolAddr, 72), (numThreadsAddr, 8), (inTaskAddr m, 1)]

end

section

variable [AllocModel]

/-- **The entry's arguments**: the guest's bytes the canonical ones, the input and output buffers data memory, none
wrapping, the output apart from the inputs, all three apart from the stack window and the allocator's registry, the
stack (`S` bytes below the return address) data memory and apart from the registry, RSP as the ABI has it at an entry,
DF clear, and the program's image loaded: every data item at its address in the binary (`AtBinary`, which the loader
gives and `link_check.py` checks), its bytes there (`X86.Code.ImageLoaded` for `T.image := X86.Code.image`), and apart
from the stack window, the allocator's registry and the output buffer, the bytes the binary writes; every label of the
program below `2^32` (the binary is linked to load below 4 GiB, which `link_check.py` checks of its symbols, so a label
fits a `movl` immediate); each buffer's length below `2^63`, as a Rust slice's (`slice::from_raw_parts`), and the
input's at most `maxInputBytes` (the deployed limit); the registry's invariant (`Alloc.RegInv`: each live block's bytes
data memory, no entry inside another block); the null page (addresses below 4096) neither stack nor data memory; the
pool's statics (`staticsOf`: `POOL`, `NUM_THREADS`, the thread's `IN_TASK` byte) data memory, not wrapping, pairwise
apart and apart from the stack window, the registry, the three buffers and the image, the pool idle (`poolIdleOff`) and
`IN_TASK` clear, and apart from every block the allocator has live (`staticsLive`); the writable statics at their
addresses in the binary (`staticsAtBinary`, for `T.statics := X86.Code.statics`). -/
structure Args [Host] (T : Target) (S : Nat) (m : MachineData) : Prop where
  guest : BytesAt m.dmem (reg m .rdi) T.guestBytes
  guestLen : (reg m .rsi).toNat = T.guestBytes.length
  input : Mapped m.dmem (reg m .rdx) (reg m .rcx).toNat
  out : Mapped m.dmem (outOf m) (capOf m)
  guestNw : NoWrap (reg m .rdi) T.guestBytes.length
  inputNw : NoWrap (reg m .rdx) (reg m .rcx).toNat
  outNw : NoWrap (outOf m) (capOf m)
  outGuest : Apart (outOf m) (capOf m) (reg m .rdi) T.guestBytes.length
  outInput : Apart (outOf m) (capOf m) (reg m .rdx) (reg m .rcx).toNat
  guestStack : Apart (reg m .rdi) T.guestBytes.length (stackWin S m) (S + 8)
  inputStack : Apart (reg m .rdx) (reg m .rcx).toNat (stackWin S m) (S + 8)
  outStack : Apart (outOf m) (capOf m) (stackWin S m) (S + 8)
  guestG : Apart (reg m .rdi) T.guestBytes.length base size
  inputG : Apart (reg m .rdx) (reg m .rcx).toNat base size
  outG : Apart (outOf m) (capOf m) base size
  stack : StackOk m S
  stackG : Apart (stackWin S m) (S + 8) base size
  align : (rspOf m).toNat % 16 = 8
  df : m.df = false
  image : Loaded T.image m.dmem
  atBinary : T.image.AtBinary
  staticsAtBinary : T.statics.AtBinary
  stackImage : T.image.All fun l ds _ => Apart (Labels.label l).toBitVec (usizes ds) (stackWin S m) (S + 8)
  gImage : T.image.All fun l ds _ => Apart (Labels.label l).toBitVec (usizes ds) base size
  outImage : T.image.All fun l ds _ => Apart (Labels.label l).toBitVec (usizes ds) (outOf m) (capOf m)
  labelsLow : ∀ (l : Label) (k : Nat), Host.prog[k]? = some (.label l) → (Labels.label l).toBitVec.toNat < 2 ^ 32
  guestLt : T.guestBytes.length < 2 ^ 63
  inputLt : (reg m .rcx).toNat < 2 ^ 63
  inputMax : (reg m .rcx).toNat ≤ maxInputBytes
  outLt : capOf m < 2 ^ 63
  reg : Alloc.RegInv m.dmem
  stackLo : 4096 ≤ (stackWin S m).toNat
  nullPage : ∀ p : BitVec 64, p.toNat < 4096 → m.dmem.get? p = none
  statics : ∀ a n, (a, n) ∈ staticsOf m → Mapped m.dmem a n ∧ NoWrap a n ∧ Apart a n (stackWin S m) (S + 8) ∧
    Apart a n base size ∧ Apart a n (outOf m) (capOf m) ∧ Apart a n (X86.reg m .rdi) T.guestBytes.length ∧
    Apart a n (X86.reg m .rdx) (X86.reg m .rcx).toNat ∧
    T.image.All fun l ds _ => Apart (Labels.label l).toBitVec (usizes ds) a n
  staticsApart : Apart poolAddr 72 numThreadsAddr 8 ∧ Apart poolAddr 72 (inTaskAddr m) 1 ∧
    Apart numThreadsAddr 8 (inTaskAddr m) 1
  poolIdle : ∀ i, poolIdleOff i → m.dmem.get? (poolAddr + BitVec.ofNat 64 i) = some 0
  inTask : m.dmem.get? (inTaskAddr m) = some 0
  /-- The statics apart from every live block: `POOL` and `NUM_THREADS` are in `.data` and `.bss`, the `IN_TASK` byte
  in the thread's static TLS block, which the loader maps before the allocator's first block, and the allocator
  returns none of them. -/
  staticsLive : ∀ q n, AllocModel.live m.dmem q = some n → ∀ a k, (a, k) ∈ staticsOf m → Apart a k q n

/-- **The precondition**: the arguments, on an input where the specification does not answer `Error::Prove`. -/
def Pre [Host] (T : Target) (S : Nat) (m : MachineData) : Prop :=
  Args T S m ∧ T.fvProve (inputOf m) (capOf m) ≠ .error T.proveErr

/-- **The single-thread precondition**: `Pre`, with a thread count of at most 1. -/
def PreS [Host] (T : Target) (S : Nat) (m : MachineData) : Prop :=
  Pre T S m ∧ numThreads m ≤ 1

/-- **The result**: the specification's bytes in the output buffer and their length in RAX, or its error's code. -/
def Result (T : Target) (m m' : MachineData) : Prop :=
  match T.fvProve (inputOf m) (capOf m) with
  | .ok out => reg m' .rax = BitVec.ofNat 64 out.length ∧ BytesAt m'.dmem (outOf m) out
  | .error e => reg m' .rax = BitVec.ofInt 64 (T.code e)

/-- **The postcondition**: the result, the callee-saved registers and DF kept, and every byte of data memory
unchanged outside what the call may change. -/
def Post (T : Target) (S : Nat) (m m' : MachineData) : Prop :=
  Result T m m' ∧ Saved m m' ∧ KeptOutside m.dmem m'.dmem (Changes S m)

end

/-! ## The assumptions -/

section

variable [XHost] [AllocModel]

/-- `stable_parallel::dispatch`'s label. -/
def dispatchLabel : Label := "_RNvCs6Asrera4wPK_15stable_parallel8dispatch"

/-- **Everything the end statement assumes**: libc's allocator; the allocator model's stack within
`allocStackBytes`, its live blocks below `2^47` and above the null page, its registry nonempty and above the null
page. -/
structure Assumptions : Prop where
  libc : Alloc.Libc
  allocStack : AllocModel.stack ≤ allocStackBytes
  liveLow : ∀ d p n, AllocModel.live d p = some n → p.toNat + n < 2 ^ 47
  liveHi : ∀ d p n, AllocModel.live d p = some n → 4096 ≤ p.toNat
  regSize : 0 < AllocModel.size
  baseLo : 4096 ≤ AllocModel.base.toNat

/-! ## The end statement -/

/-- **The end statement**: under the assumptions, `leanvm_fv_prove` at `entry`, with `stackBytes` of stack (the
allocator's calls included) and a thread count of at most 1, returns with the specification's result or aborts (an
allocation request failed).

This is the statement, not a proof of it. The bridge project reduces it, at `entry := Host.addrOf
X86.Code.F.Leanvm_fv_prove.offset` under `Host.prog = X86.Code.prog`, for the target of `formal/`'s definitions
(`X86Bridge.EndSpec.fvEndStatementG`), to `leanvm_fv_prove`'s whole contract at every host of the program
(`X86Open`, assumed: no contract of `leanvm_fv_prove` is proved on the x86 side yet), the node model's agreement with
`formal/`'s aggregation (`NodeRel`, open) and the model's `count` being the image's `g_pow` (`CountOk`). The pool is
the program's own code (`stable_parallel::dispatch`, ingested), its single-thread path proved, not assumed. `NodeRel`
and a model faithful to the binary agree only where `formal/`'s `daPick` and the binary's `da_pick` do, which the
bridge's end theorem (`X86Bridge.EndSpec.fvEndStatementP`) takes as its hypothesis `X86Bridge.Wit.NoZeroDa`. -/
def EndStatement (T : Target) (entry : Int64) : Prop :=
  Assumptions → Spec entry (PreS T stackBytes) (Post T stackBytes)

end

end

end X86.End
