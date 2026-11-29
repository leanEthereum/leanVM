module

public import X86.Spec.Alloc

/-!
# The end statement of the x86 proofs (design skeleton)

What the proofs about the binary `fv_entry` are to conclude, stated over parameters that stand for what this project
cannot import yet: the end statement's target, `formal/`'s executable specification of `leanvm_fv_prove`
(`LeanVM.FvEntry.fvProve`, `formal/lean_vm/LeanVM/FvEntry/Prove.lean`), and the canonical guest's bytes. Nothing here
is proved; the statement is a `Prop` (`EndStatement`), and the theorem that proves it lives in the bridge project
that imports both this project and `formal/lean_vm` (see `end-design.md`).

**The statement.** Run from `leanvm_fv_prove`'s entry, with the canonical guest's bytes as its guest argument, any
input bytes and any output capacity, on every input where the specification does not answer `Error::Prove` (which
covers every input it proves), the machine returns, and:

* if the specification writes `out`, RAX is `out`'s length and the output buffer starts with `out`;
* if it answers another error (`Decode`, `OutputTooSmall`, `Guest`), RAX is that error's code;
* the callee-saved registers and DF are kept, and every byte that was data memory is unchanged outside the output
  buffer, the stack below the entry RSP and the allocator's ghost registry.

`fvProve` is `guestProve` over Keccak-f[1600] with `2^64` nonces per proof of work on the node `aggregate` builds
(`formal/lean_vm/LeanVM/FvEntry/Node.lean`), so on the inputs it proves, the binary writes the honest guest prover's
proof bytes (`Proof.toBytes`), and `formal/`'s completeness (`GuestProverComplete`) applies to that proof.

`Error::Prove` is excluded because it is also where the binary may never return: a proof-of-work search that finds no
nonce below `2^64` (`fvProve` answers `prove`, the Rust panics or loops), which `Spec`, a total-correctness contract,
cannot express.

**The assumptions** (`Assumptions`), hypotheses and never axioms, as `formal/AGENTS.md` asks of code outside the
binary: libc's allocator with successful allocations (the `MallocKit.NonNull` and `RustAllocNN.PmOk` forms, restated
here so this module imports no generated code), and the two functions of `stable_parallel` that `reach.py` and
`ingest` leave out, `dispatch` (`PoolContract`) and `num_threads` (`NumThreadsContract`).
-/

namespace X86.End

open X86.Alloc X86.AllocModel

@[expose] public section

/-! ## The target -/

/-- **What the end statement is about**, as parameters. The bridge project instantiates them with `formal/`'s:
`Err := LeanVM.FvEntry.FvError`, `code := LeanVM.FvEntry.FvError.code`, `proveErr := .prove`,
`fvProve := LeanVM.FvEntry.fvProve`, and `guestBytes` the canonical guest's encoding (`Program::to_bytes` of
`aggregation::unified_guest`, as a literal the guest export writes). -/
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

/-! ## The arguments (`leanvm_fv_prove(guest, guest_len, input, input_len, out, out_cap)`) -/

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

/-- **The entry's arguments**: the guest's bytes the canonical ones, the input and output buffers data memory, none
wrapping, the output apart from the inputs, all three apart from the stack window and the allocator's registry, the
stack (`S` bytes below the return address) data memory and apart from the registry, RSP as the ABI has it at an
entry, DF clear. -/
structure Args (T : Target) (S : Nat) (m : MachineData) : Prop where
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

/-- **The precondition**: the arguments, on an input where the specification does not answer `Error::Prove`. -/
def Pre (T : Target) (S : Nat) (m : MachineData) : Prop :=
  Args T S m ∧ T.fvProve (inputOf m) (capOf m) ≠ .error T.proveErr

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

/-- A contract's postcondition with a nonnull result (`MallocKit.NonNull`, restated). -/
def NonNull (Q : MachineData → MachineData → Prop) (m m' : MachineData) : Prop := Q m m' ∧ reg m' .rax ≠ 0

section

variable [Host] [AllocModel]

/-- `posix_memalign`'s contract with success (`RustAllocNN.PmOk`, restated). -/
def PmOk (m m' : MachineData) : Prop := PosixMemalignPost m m' ∧ (reg m' .rax).toNat % 2 ^ 32 = 0

/-- **libc's allocator**, every allocation succeeding: the assumption that memory suffices. -/
structure Libc : Prop where
  malloc : Spec (Labels.label "malloc") MallocPre (NonNull MallocPost)
  calloc : Spec (Labels.label "calloc") CallocPre (NonNull CallocPost)
  posixMemalign : Spec (Labels.label "posix_memalign") PosixMemalignPre PmOk
  realloc : Spec (Labels.label "realloc") ReallocPre (NonNull ReallocPost)
  free : Spec (Labels.label "free") FreePre FreePost

/-- `stable_parallel::dispatch`'s label. -/
def dispatchLabel : Label := "_RNvCskx1YA40d1Ny_15stable_parallel8dispatch"

/-- `stable_parallel::num_threads`' label. -/
def numThreadsLabel : Label := "_RNvCskx1YA40d1Ny_15stable_parallel11num_threads"

/-- **The task's entry**: `m1` enters the task that `dispatch(n_tasks, call, data)` got in `m` (RDI `n_tasks`, RSI
`call`, RDX `data`, as the binary passes the erased `Task`) the way `Task::run(0, n_tasks)` does: `call(data, 0,
n_tasks)` (RDI, RSI, RDX), on a stack at most `D` bytes below `m`'s, ABI-aligned, every byte above that stack as in
`m`, DF clear. -/
structure TaskEntry (D : Nat) (m m1 : MachineData) : Prop where
  data : reg m1 .rdi = reg m .rdx
  start : reg m1 .rsi = 0
  stop : reg m1 .rdx = reg m .rdi
  below : (stackWin D m).toNat ≤ (rspOf m1).toNat ∧ (rspOf m1).toNat + 8 ≤ (rspOf m).toNat
  stack : StackOk m1 ((rspOf m1).toNat - (stackWin D m).toNat)
  align : (rspOf m1).toNat % 16 = 8
  mem : ∀ p, ¬ InRange (rspOf m1) ((rspOf m).toNat - (rspOf m1).toNat) p → m1.dmem.get? p = m.dmem.get? p
  df : m1.df = false

/-- **The pool's contract** (`stable_parallel::dispatch`, with `D` bytes of stack): for any task whose function,
entered as `Task::run(0, n_tasks)` enters it, returns with `TQ m`, `dispatch` returns with the memory of some such
return outside its stack window, the callee-saved registers and DF kept; with no task, memory unchanged outside the
window. This is the single-thread path (`num_threads() <= 1`). On several threads the pool calls the task on ranges
tiling `0..n_tasks`; that the effect is the same is the obligation of each task's contract (its writes disjoint per
range, the ranges' effects composing), which `end-design.md` describes. -/
def PoolContract (D : Nat) : Prop :=
  ∀ (P : MachineData → Prop) (TQ : MachineData → MachineData → Prop),
    (∀ m, P m → StackOk m D ∧ m.df = false) →
    (∀ m, P m → reg m .rdi ≠ 0 →
      Spec (Int64.ofBitVec (reg m .rsi)) (TaskEntry D m) (fun _ m2 ↦ TQ m m2)) →
    Spec (Labels.label dispatchLabel) P (fun m m' ↦
      (reg m .rdi = 0 → SameOutside m.dmem m'.dmem (InRange (stackWin D m) D)) ∧
      (reg m .rdi ≠ 0 → ∃ m2, TQ m m2 ∧
        ∀ p, ¬ InRange (stackWin D m) D p → m'.dmem.get? p = m2.dmem.get? p) ∧
      (∀ r, calleeSaved r = true → m'.regs.get64 r = m.regs.get64 r) ∧ m'.df = m.df)

/-- **`num_threads`' contract**: some positive count in RAX, nothing changed outside its stack window but RAX and the
caller-saved registers. Every caller's contract holds whatever the count. -/
def NumThreadsContract (D : Nat) : Prop :=
  Spec (Labels.label numThreadsLabel) (fun m ↦ StackOk m D ∧ m.df = false) (fun m m' ↦
    1 ≤ (reg m' .rax).toNat ∧ Saved m m' ∧ SameOutside m.dmem m'.dmem (InRange (stackWin D m) D))

/-- **Everything the end statement assumes**, with `D` bytes of stack for the pool's functions. -/
structure Assumptions (D : Nat) : Prop where
  libc : Libc
  pool : PoolContract D
  numThreads : NumThreadsContract D

/-! ## The end statement -/

/-- **The end statement**: under the assumptions, for some stack size, `leanvm_fv_prove` at `entry` returns with
the specification's result. The bridge project proves it at `entry := Host.addrOf
X86.Code.F.Leanvm_fv_prove.offset` under `Host.prog = X86.Code.prog`, for the target of `formal/`'s definitions. -/
def EndStatement (T : Target) (entry : Int64) : Prop :=
  ∀ D, Assumptions D → ∃ S, Spec entry (Pre T S) (Post T S)

end

end

end X86.End
