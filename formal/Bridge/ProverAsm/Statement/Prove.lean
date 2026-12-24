module

public import Bridge.ProverAsm.Statement.Layout
public import Bridge.ProverAsm.Statement.Runtime

/-!
# End statements of the pinned prover's entry points (draft)

`ProveCorrect`: on an x86-64 host holding the pinned assembly (`formal/Bridge/rustc_prover`, tier
`x86v3clmul`), under the runtime's contracts, `uint32_t leanvm_prover_prove(input, output)` called
on an input that spells a valid `x` (`InputAt`, `ValidInput`) returns a status (`ProveOutcome`):

- `OK` (`0`): the buffer holds `Input.proof`'s bytes, `LeanVM.Prover.prove` with Keccak-f[1600] in
  `Id` on the execution `Exec.execute` gives, and `length` their count;
- `BUFFER_TOO_SMALL` (`3`): the statement's prover makes a proof longer than the capacity, and
  `length` is its length;
- `INVALID_RATE` (`16`): exactly when the rate is not `1` to `4`;
- `UNCONSTRAINED_READS` (`17`): `Exec.execute` fails on an unwritten cell;
- `WITNESS_OUT_OF_RANGE`, `GRIND_FAILED` (`18`, `19`): `Exec.execute` gives an execution and the
  statement's prover makes no proof;
- a fault (`32` to `41`): `Exec.execute` fails, with that fault at the pc `fault_pc` holds, or on an
  unwritten cell, which the deployed executor reads as zero and runs on from;
- `ALLOC_FAILED` (`4`), or the run stops at the allocation error handler: an allocation failed.

`BAD_INPUT` (`1`) and `BAD_PROGRAM` (`2`) are not among the outcomes: an input that spells a valid
`x` never gets them. The converse, that an input spelling no valid `x` gets one of them, is not
stated.

`ExecuteCorrect`: `leanvm_prover_execute(input, output)` on the same inputs returns `OK` with the
buffer holding `executionWords` of `Exec.execute`'s execution, or, when `Exec.execute` fails on an
unwritten cell, an execution with unconstrained reads; `BUFFER_TOO_SMALL` with the length those
words need; a fault as for `prove`; or an allocation failure (`ExecuteOutcome`).

A valid input (`ValidInput`) is one where the statement's executor and the deployed one agree
(`Spec/Prover/Execute.lean`, its module doc): a program of fewer than `2^30` instructions that all
decode, hints at pcs inside the program, one list a pc, of the shapes the compiler emits, and
streams of distinct names. An input spells it (`InputAt`) only if each of its fields fits its word.

The runtime enters through its contracts (`RuntimeOk`: `ProverAsm.Runtime.Contracts` and
`RtPre`, `RuntimeContracts`) at the stack budget `S`, `drain`'s up to the workers' `Sw`. The placement of the pinned functions on
the host (`placed`) is a parameter of this draft, until the ingested code lands. The entries get
`S + frames` bytes of stack: `frames` above the runtime's budget for their own frames, a parameter
until a proof bounds them (`Theorems`).
-/

namespace ProverAsm.Statement

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
open LeanVM.Prover.Exec LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.Compile

@[expose] public section

/-! ## The input -/

/-- A hint of a shape the compiler emits, on which the two executors agree: bit and digit counts of
at most `64` where the deployed executor shifts by them unchecked, at most `192` bits where it
checks them against a word (for `windowsExp`, its windows' end), each window of `windowsExp` at most `64`
bits wide (the deployed executor shifts by a window's bits unchecked), and one to three limbs. -/
def Hint.Shaped : Hint → Prop
  | .log2Ceil _ _ nbits _ => nbits ≤ 64
  | .bitDecompose _ _ nbits => nbits ≤ 192
  | .bitDecomposeExp _ _ nbits => nbits ≤ 64
  | .digitDecomposeExp _ _ nbits _ digitBits _ _ => nbits ≤ 64 ∧ digitBits ≤ 64
  | .windowsExp _ _ _ start width count => width ≤ 64 ∧ start + width * count ≤ 192
  | .fieldLimbs _ _ len => 1 ≤ len ∧ len ≤ 3
  | _ => True

/-- **A valid input**: where the deployed executor and `Exec.execute` agree. The program has fewer
than `2^30` instructions, all of which decode (their offsets have logarithms below `2^28`); the
hints sit at pcs inside the program, one list a pc, each of a compiled shape; and the streams have
distinct names. The rate is not part of it: `prove` reports an invalid one (`INVALID_RATE`). -/
def ValidInput (x : Input) : Prop :=
  x.prog.logSize < 30 ∧
    (∀ i, (decode (x.prog.instructions i)).isSome) ∧
    (∀ e ∈ x.adv.hints, e.1 < 2 ^ x.prog.logSize ∧ ∀ h ∈ e.2, Hint.Shaped h) ∧
    (x.adv.hints.map (·.1)).Nodup ∧
    (x.adv.streams.map (·.1)).Nodup

/-- What `Exec.execute` gives the input. -/
def Input.execution (x : Input) : Except (Nat × Fault) (Execution x.prog) :=
  execute x.prog x.input x.adv

/-- **The proof the statement's prover makes** of the input: `LeanVM.Prover.prove` with
Keccak-f[1600] in `Id`, at the rate `rho`, on the execution `Exec.execute` gives; `none` if the
execution fails or the prover makes no proof. -/
def Input.proof (x : Input) : Option Proof :=
  match x.execution with
  | .ok t => Id.run (LeanVM.Prover.prove (m := Id) keccakF1600 x.prog x.input t x.rho)
  | .error _ => none

/-- The rate is one `prove` accepts. -/
def Input.RateOk (x : Input) : Prop := 1 ≤ x.rho ∧ x.rho ≤ 4

/-! ## The statuses -/

/-- A fault's status (`FAULT_*`, `32` to `41`); none for an unwritten read, which the deployed
executor does not fault on, or an instruction that does not decode, which a valid input has none
of. -/
def faultStatus : Fault → Option Nat
  | .conflict .. => some 32
  | .wildPointer .. => some 33
  | .notInK .. => some 34
  | .notAGPower .. => some 35
  | .backSolveThroughZero => some 36
  | .witness .. => some 37
  | .outOfMemory => some 38
  | .haltOutsideMain .. => some 39
  | .stepLimit => some 40
  | .keccakInput => some 41
  | .unwrittenRead .. => none
  | .badInstruction => none

/-- `Exec.execute` fails on an unwritten cell. -/
def Input.ReadsUnwritten (x : Input) : Prop :=
  ∃ pc c, x.execution = .error (pc, .unwrittenRead c)

/-- **A fault status `s`**, with `fault_pc` holding `faultPc`: `Exec.execute` fails with the fault
of status `s` at `faultPc`, or on an unwritten cell, past which the deployed executor ran on. -/
def Input.FaultsWith (x : Input) (s faultPc : Nat) : Prop :=
  32 ≤ s ∧ s ≤ 41 ∧
    ((∃ pc f, x.execution = .error (pc, f) ∧ faultStatus f = some s ∧ faultPc = pc) ∨
      x.ReadsUnwritten)

/-- **What `leanvm_prover_prove` may return**, as status `s`, with the output's struct at `outp`
and the buffer `buf` of `cap` bytes in the memory `d` after the call. -/
def ProveOutcome (x : Input) (outp buf : BitVec 64) (cap : Nat) (d : DataMem) (s : Nat) : Prop :=
  (s = 0 ∧ ∃ bytes, x.proof = some bytes ∧ OutputWritten d outp bytes.length 0 ∧
    BytesAt d buf bytes) ∨
  (s = 3 ∧ ∃ bytes, x.proof = some bytes ∧ cap < bytes.length ∧
    OutputWritten d outp bytes.length 0) ∨
  s = 4 ∨
  (s = 16 ∧ ¬ x.RateOk ∧ OutputWritten d outp 0 0) ∨
  (s = 17 ∧ x.RateOk ∧ x.ReadsUnwritten ∧ OutputWritten d outp 0 0) ∨
  ((s = 18 ∨ s = 19) ∧ x.RateOk ∧ (∃ t, x.execution = .ok t) ∧ x.proof = none ∧
    OutputWritten d outp 0 0) ∨
  (x.RateOk ∧ ∃ faultPc, x.FaultsWith s faultPc ∧ OutputWritten d outp 0 faultPc)

/-- **What `leanvm_prover_execute` may return**, as status `s`, with the output's struct at
`outp` and the buffer `buf` of `cap` words in the memory `d` after the call. -/
def ExecuteOutcome (x : Input) (outp buf : BitVec 64) (cap : Nat) (d : DataMem) (s : Nat) : Prop :=
  (s = 0 ∧ ∃ ws, OutputWritten d outp ws.length 0 ∧ WordsAt (fun _ ↦ True) d buf ws ∧
    ((∃ t, x.execution = .ok t ∧ ws = executionWords t) ∨
      (x.ReadsUnwritten ∧ ws.getD 2 0 ≠ 0))) ∨
  (s = 3 ∧ ∃ n, cap < n ∧ OutputWritten d outp n 0 ∧
    ((∃ t, x.execution = .ok t ∧ n = (executionWords t).length) ∨ x.ReadsUnwritten)) ∨
  s = 4 ∨
  (∃ faultPc, x.FaultsWith s faultPc ∧ OutputWritten d outp 0 faultPc)

/-! ## The host and the runtime -/

/-- What the end statements take from the runtime, at the stack budget `S` its calls use and the
stack `Sw` a worker thread gives a job: on the host, for some runtime `rt`, thread-local block `tb`,
worker-id cell `cell` and `@DTPOFF` `off` of the NTT's `SCRATCH` in every thread's block, the
runtime's contracts hold (`ProverAsm.Runtime.RuntimeContracts`), the entry state `m` meets the runtime's precondition for a ghost
state `σ` (`RtPre` at `S`), and the runtime owns the memory `own` (`σ.own`). `S` and `Sw` are the end
statements' parameters, not chosen here: the entries' stack must hold their own frames above `S`. -/
def RuntimeOk [Host] (S Sw : Nat) (m : MachineData) (own : BitVec 64 → Prop) : Prop :=
  ∃ (rt : ProverAsm.Runtime.Runtime) (σ : ProverAsm.Runtime.RtState)
    (tb cell : BitVec 64) (off : Nat),
    ProverAsm.Runtime.RuntimeContracts rt S Sw tb cell off ∧ ProverAsm.Runtime.RtPre rt S σ m ∧
      own = σ.own

/-- The entry points whose reach ends a run on an allocation failure: `handle_alloc_error`, the
allocation error handler, `rust_oom`, and `raw_vec::handle_error`, which a failed growth of a
`Vec` reaches. -/
def allocFailureEntries : List Label := [
    "_RNvNtCsgFX3jaOk65H_5alloc5alloc18handle_alloc_error",
    "_RNvCs5fGHjzWXRav_7___rustc26___rust_alloc_error_handler",
    "_RNvNtCs8ZKwes1zzDd_3std5alloc8rust_oom",
    "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error"]

/-- The machine is at an allocation failure's entry. -/
def AtAllocFailure [Kraken.Labels] (st : MachineState) : Prop :=
  ∃ l ∈ allocFailureEntries, st.pc = Kraken.label! l

/-- The `prove` entry's label. -/
def proveLabel : Label := "leanvm_prover_prove"

/-- The `execute` entry's label. -/
def executeLabel : Label := "leanvm_prover_execute"

/-- The status an entry returns: the low 32 bits of RAX (`uint32_t`). -/
def status (m : MachineData) : Nat := (reg m .rax).toNat % 2 ^ 32

/-- The memory an entry may write besides the stack, the runtime's and memory unmapped at entry:
the output's words `2` and `3`, and its buffer of `cap` units of `unit` bytes. -/
def OutRegion (outp buf : BitVec 64) (cap unit : Nat) (p : BitVec 64) : Prop :=
  InRange (at' outp 16) 16 p ∨ InRange buf (unit * cap) p

/-- The common premises of both entries at `initState`, entered with the input at RDI and the
output's struct at RSI, `retAddr` at RSP: the input spells `x` in the region `R`; the output's
struct names the buffer `buf` of `cap` units of `unit` bytes; the stack is `stackSize` bytes below
RSP; the runtime's contracts hold at the stack budgets `S` and `Sw`, the runtime owning `own`; the
input, the output's struct, the buffer, the stack and `own` are apart; and no byte of the hole
`[2^62, 2^63)` is data memory (`HoleUnmapped`, user decision 11: the prover's Merkle sink keeps its
model's flags there; true of every x86-64 process, as these addresses are non-canonical with four-
and five-level paging). -/
def EntryPre [Host] (S Sw stackSize unit : Nat) (x : Input) (R own : BitVec 64 → Prop)
    (buf : BitVec 64) (cap : Nat) (initState : MachineData) (retAddr : Int64) : Prop :=
  let inp := reg initState .rdi
  let outp := reg initState .rsi
  let stack := fun p ↦ InRange (rspOf initState - BitVec.ofNat 64 stackSize) (stackSize + 8) p
  InputAt R initState.dmem inp x ∧ OutputAt initState.dmem outp buf cap unit ∧
    StackOk initState stackSize ∧
    BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)) ∧
    RuntimeOk S Sw initState own ∧
    (∀ p, R p → ¬ InRange outp 32 p ∧ ¬ InRange buf (unit * cap) p ∧ ¬ stack p ∧ ¬ own p) ∧
    (∀ p, InRange outp 32 p → ¬ InRange buf (unit * cap) p ∧ ¬ stack p ∧ ¬ own p) ∧
    (∀ p, InRange buf (unit * cap) p → ¬ stack p ∧ ¬ own p) ∧
    ProverAsm.Runtime.HoleUnmapped initState.dmem

/-- The common conclusion of both entries from `initState`: the run returns to `retAddr` with the
return address popped, in a state `m` with `post m`, the callee-saved registers and the mapped
memory kept, and memory changed only in the output's written words and buffer, the stack, the
runtime's memory and memory unmapped at entry (the heap it allocates); or it stops at an allocation
failure. -/
def Returns [Host] (entry : Label) (stackSize unit : Nat) (own : BitVec 64 → Prop)
    (buf : BitVec 64) (cap : Nat) (initState : MachineData) (retAddr : Int64)
    (post : MachineData → Prop) : Prop :=
  Eventually (step1 Host.exe)
    (fun st ↦
      (st.pc = retAddr ∧ rspOf st.data = rspOf initState + 8#64 ∧ post st.data ∧
        Saved initState st.data ∧
        SameOutside initState.dmem st.data.dmem (fun p ↦
          OutRegion (reg initState .rsi) buf cap unit p ∨
            InRange (rspOf initState - BitVec.ofNat 64 stackSize) stackSize p ∨ own p ∨
            (initState.dmem.get? p).isNone)) ∨
      AtAllocFailure st)
    ⟨initState, Kraken.label! entry⟩

/-! ## The end statements -/

/-- **Functional correctness of `leanvm_prover_prove`**, on any host placing the pinned functions
(`placed`), with the runtime's contracts at the stack budgets `S` and `Sw` and `S + frames` bytes of
stack:
called on an input that spells a valid `x` with a rate below `2^32`, it returns one of
`ProveOutcome`'s statuses (never `BAD_INPUT` or `BAD_PROGRAM`), or it stops on an allocation
failure. -/
def ProveCorrect (placed : ∀ [Host], Prop) (S Sw frames : Nat) : Prop :=
  ∀ [Host] (_hPlaced : placed) (x : Input) (_hValid : ValidInput x) (_hRate : x.rho < 2 ^ 32)
    (R own : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (initState : MachineData)
    (retAddr : Int64) (_hPre : EntryPre S Sw (S + frames) 1 x R own buf cap initState retAddr),
    Returns proveLabel (S + frames) 1 own buf cap initState retAddr
      (fun m ↦ ProveOutcome x (reg initState .rsi) buf cap m.dmem (status m))

/-- **Functional correctness of `leanvm_prover_execute`**, on the same hosts and runtime, with
`S + frames` bytes of stack: called on an input that spells a valid `x` and a buffer of fewer than
`2^32` words, it returns one of `ExecuteOutcome`'s statuses (never `BAD_INPUT` or `BAD_PROGRAM`),
or it stops on an allocation failure. -/
def ExecuteCorrect (placed : ∀ [Host], Prop) (S Sw frames : Nat) : Prop :=
  ∀ [Host] (_hPlaced : placed) (x : Input) (_hValid : ValidInput x)
    (R own : BitVec 64 → Prop) (buf : BitVec 64) (cap : Nat) (_hCap : cap < 2 ^ 32)
    (initState : MachineData) (retAddr : Int64)
    (_hPre : EntryPre S Sw (S + frames) 8 x R own buf cap initState retAddr),
    Returns executeLabel (S + frames) 8 own buf cap initState retAddr
      (fun m ↦ ExecuteOutcome x (reg initState .rsi) buf cap m.dmem (status m))

/-- **The end statements of the pinned prover**, with the runtime's contracts at the stack budget
`S` (`drain`'s up to the workers' `Sw`) and `S + frames` bytes of stack for the entries. These
parameters can make the statements vacuous: `EntryPre`'s `StackOk` asks for `S + frames ≤ RSP`, so
no entry state meets it when `S + frames` is above `2^64 - 8`, and `RuntimeOk` asks for the runtime's
contracts at `S` and `Sw`, which no real runtime meets at too small a budget. The final instance
must fix all three, with witnesses (owed): a concrete `S ≤ Sw` that `TCB-runtime.md` justifies (`S`
the stack the C library's functions use under `ProverAsm.Runtime.Contracts`, `Sw` the stack a
worker thread gives a job: the workers' stack size less the pool's frames), and a feasible
`S + frames`, with `frames` from the proof that bounds the entries' frames (the entry's own, `912`
bytes in `leanvm_prover_prove`, down the deepest call chain to a runtime call). -/
structure Theorems (placed : ∀ [Host], Prop) (S Sw frames : Nat) : Prop where
  proveCorrect : ProveCorrect placed S Sw frames
  executeCorrect : ExecuteCorrect placed S Sw frames

end

end ProverAsm.Statement
