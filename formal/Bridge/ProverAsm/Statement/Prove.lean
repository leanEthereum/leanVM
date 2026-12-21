module

public import Bridge.ProverAsm.Statement.Layout
public import Bridge.ProverAsm.Statement.Runtime

/-!
# End statements of the pinned prover's entry points (draft)

`ProveCorrect`: on an x86-64 host holding the pinned assembly (`formal/Bridge/rustc_prover`, tier
`x86v3clmul`), under the runtime's contracts, `leanvm_prover_prove(args, out)` called on a valid
input either returns, with `out` holding the bytes of `LeanVM.Prover.prove` with Keccak-f[1600] in
`Id` on the execution `Exec.execute` gives (`Ok`), or an error when that is `none` (`Err`), or stops
on an allocation failure. `ExecuteCorrect`: `leanvm_prover_execute(args, out)` returns with `out`
holding `Exec.execute`'s execution, or an error when it fails.

The input is a program, its advice (`main`'s frame, the hints by pc, the witness streams), the
public input and the rate, laid out as `Layout.lean` states. It is valid (`ValidInput`) where the
statement's executor and the deployed one agree (`Spec/Prover/Execute.lean`, its module doc): a
program of fewer than `2^30` instructions that all decode, hints at pcs inside the program and of
the shapes the compiler emits, no print hint, and streams of distinct names; and a public input
whose words have a zero top limb.

The runtime enters through its contracts (`RuntimeOk`: `ProverAsm.Runtime.Contracts` and
`RtPre`). The placement of the pinned functions on the host (`placed`) and the stack the entries
use (`stackSize`) are parameters of this draft, until the ingested code lands and a proof bounds
the stack.
-/

namespace ProverAsm.Statement

open NativeRustcX64 LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
open LeanVM.Prover.Exec LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.Compile

@[expose] public section

/-! ## The input -/

/-- What a prove or an execute is called on: the program, its advice, the public input and the
rate `2^-rho` (read by `prove` only). -/
structure Input where
  prog : LeanIsaProgram
  adv : Advice
  input : PublicInput
  rho : Nat

/-- A hint of a shape the compiler emits, on which the two executors agree: bit and digit counts of
at most `64` where the deployed executor shifts by them unchecked, at most `192` bits where it
checks them against a word, and one to three limbs. -/
def Hint.Shaped : Hint → Prop
  | .log2Ceil _ _ nbits _ => nbits ≤ 64
  | .bitDecompose _ _ nbits => nbits ≤ 192
  | .bitDecomposeExp _ _ nbits => nbits ≤ 64
  | .digitDecomposeExp _ _ nbits _ digitBits _ _ => nbits ≤ 64 ∧ digitBits ≤ 64
  | .windowsExp _ _ _ start width count => start + width * count ≤ 192
  | .fieldLimbs _ _ len => 1 ≤ len ∧ len ≤ 3
  | _ => True

/-- **A valid input**: where the deployed executor and `Exec.execute` agree. The program has fewer
than `2^30` instructions, all of which decode (their offsets have logarithms below `2^28`); the
hints sit at pcs inside the program, one list a pc, each of a compiled shape; the streams have
distinct names; and the public input's two words have their top limb zero, as `PublicInput.word0`
and `word1` give them. -/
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

/-! ## The outputs -/

/-- The tag of `Ok` in both entries' results, the niche the pinned compiler picked in the first
word: `2^64 - 1`. -/
def okTag : Nat := 2 ^ 64 - 1

/-- `Result<(Vec<u8>, isa::Stats), ProveError>` at `out`, 104 bytes, as `r` says: for a proof, the
tag `okTag` at `0` and the proof's bytes, a `Vec<u8>`, at `8` (the run's `Stats` at `32` are any);
for no proof, any other first word (a `ProveError`). -/
def ProveOutAt (d : DataMem) (out : BitVec 64) : Option Proof → Prop
  | some bytes => NatAt (fun _ ↦ True) d out 8 okTag ∧
      VecAt (fun _ ↦ True) 1 1 (fun d p b ↦ BytesAt d p [b]) d (at' out 8) bytes
  | none => ∃ w, NatAt (fun _ ↦ True) d out 8 w ∧ w ≠ okTag

/-- The cells of a page, `cpu::execute::PAGE`. -/
def pageCells : Nat := 2 ^ 16

/-- A memory image of `2^κ` cells (`cpu::Memory`, 32 bytes at `a`): its pages, a `Vec` of page
addresses at `0`, each `2^16` cells of 32 bytes, a cell's word its first 24 (`execute::Cell`,
`repr(C)`), and its length `2^κ` at `24`. A cell past the last page holds `0`. -/
def MemoryAt (d : DataMem) (a : BitVec 64) (κ : Nat) (img : MemoryImage κ) : Prop :=
  NatAt (fun _ ↦ True) d (at' a 24) 8 (2 ^ κ) ∧
    ∃ pages : List Nat, VecAt (fun _ ↦ True) 8 8 (fun d p v ↦ NatAt (fun _ ↦ True) d p 8 v) d a
        pages ∧
      ∀ i : Fin (2 ^ κ),
        match pages[i.val / pageCells]? with
        | some page =>
          F192At (fun _ ↦ True) d (BitVec.ofNat 64 (page + 32 * (i.val % pageCells))) (img i)
        | none => img i = 0

/-- `Result<Execution, ExecError>` at `out`, 296 bytes, as `r` says: for an execution `t`, an
`Execution` at `out` whose memory (at `0`) is `t`'s image, with no unconstrained read (an empty
`Vec<u32>` at `32`) and `t`'s steps (`cycles`, at `280`); for a failure, the tag `okTag` at `0`
(an `ExecError` at `8`), or an `Execution` that records an unconstrained read, which the deployed
executor reads as zero where `Exec.execute` fails. The trace is any. -/
def ExecuteOutAt {prog : LeanIsaProgram} (d : DataMem) (out : BitVec 64) :
    Except (Nat × Fault) (Execution prog) → Prop
  | .ok t => MemoryAt d out t.logMemorySize t.memory ∧
      VecAt (fun _ ↦ True) 4 4 (U32At (fun _ ↦ True)) d (at' out 32) [] ∧
      NatAt (fun _ ↦ True) d (at' out 280) 8 t.stepCount
  | .error _ => NatAt (fun _ ↦ True) d out 8 okTag ∨
      ∃ reads, reads ≠ [] ∧ VecAt (fun _ ↦ True) 4 4 (U32At (fun _ ↦ True)) d (at' out 32) reads

/-! ## The host and the runtime -/

/-- What the end statements take from the runtime: on the host, for some runtime `rt`, callee
stack budget `S`, thread-local block `tb` and worker-id cell `cell`, the runtime's contracts hold
(`ProverAsm.Runtime.Contracts`), the entry state `m` meets the runtime's precondition for a ghost
state `σ` (`RtPre`), and the runtime owns the memory `own` (`σ.own`). -/
def RuntimeOk [Host] (m : MachineData) (own : BitVec 64 → Prop) : Prop :=
  ∃ (rt : ProverAsm.Runtime.Runtime) (σ : ProverAsm.Runtime.RtState) (S : Nat)
    (tb cell : BitVec 64),
    ProverAsm.Runtime.Contracts rt S tb cell ∧ ProverAsm.Runtime.RtPre rt S σ m ∧ own = σ.own

/-- The entry points whose reach ends a run on an allocation failure: `handle_alloc_error`, the
allocation error handler, `rust_oom`, and `raw_vec::handle_error`, which a failed growth of a
`Vec` reaches. -/
def allocFailureEntries : List Label := [
    "_RNvNtCsgFX3jaOk65H_5alloc5alloc18handle_alloc_error",
    "_RNvCs5fGHjzWXRav_7___rustc26___rust_alloc_error_handler",
    "_RNvNtCs8ZKwes1zzDd_3std5alloc8rust_oom",
    "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error"]

/-- The machine is at an allocation failure's entry. -/
def AtAllocFailure [Labels] (st : MachineState) : Prop :=
  ∃ l ∈ allocFailureEntries, st.pc = label l

/-- The `prove` entry's label. -/
def proveLabel : Label := "leanvm_prover_prove"

/-- The `execute` entry's label. -/
def executeLabel : Label := "leanvm_prover_execute"

/-- The common premises of both entries at `initState`, entered with `args` in RDI and `out` in
RSI, `retAddr` at RSP: the arguments and the program they point to hold `x` in the region `R`; `out`
is `outLen` bytes of data memory; the stack is `stackSize` bytes below RSP; and `R`, `out` and the
stack are apart from each other and from the memory `own` the runtime owns. -/
def EntryPre [Host] (stackSize outLen : Nat) (x : Input) (R : BitVec 64 → Prop)
    (own : BitVec 64 → Prop) (initState : MachineData) (retAddr : Int64) : Prop :=
  let args := reg initState .rdi
  let out := reg initState .rsi
  (∃ progPtr, ArgsAt R initState.dmem args progPtr x.adv.streams x.input x.rho ∧
    progPtr.toNat % 8 = 0 ∧ progPtr ≠ 0 ∧ ProgramAt R initState.dmem progPtr x.prog x.adv) ∧
    args.toNat % 8 = 0 ∧
    Mapped initState.dmem out outLen ∧ NoWrap out outLen ∧ out.toNat % 8 = 0 ∧
    StackOk initState stackSize ∧
    BytesAt initState.dmem (rspOf initState) (wordBytes (UInt64.ofBitVec retAddr.toBitVec)) ∧
    RuntimeOk initState own ∧
    (∀ p, R p → ¬ InRange out outLen p ∧
      ¬ InRange (rspOf initState - BitVec.ofNat 64 stackSize) (stackSize + 8) p ∧ ¬ own p) ∧
    (∀ p, InRange out outLen p →
      ¬ InRange (rspOf initState - BitVec.ofNat 64 stackSize) (stackSize + 8) p ∧ ¬ own p)

/-- The common conclusion of both entries from `initState`: the run returns to `retAddr` with the
return address popped, in a state `m` where `post` holds of the memory, the callee-saved registers
and the mapped memory are kept, and memory changed only in `out`, the stack, the runtime's memory
and memory unmapped at entry (the heap it allocates); or it stops at an allocation failure. -/
def Returns [Host] (entry : Label) (stackSize outLen : Nat) (own : BitVec 64 → Prop)
    (initState : MachineData) (retAddr : Int64) (post : DataMem → Prop) : Prop :=
  Eventually (step1 Host.exe)
    (fun st ↦
      (st.pc = retAddr ∧ rspOf st.data = rspOf initState + 8#64 ∧ post st.data.dmem ∧
        Saved initState st.data ∧
        SameOutside initState.dmem st.data.dmem (fun p ↦
          InRange (reg initState .rsi) outLen p ∨
            InRange (rspOf initState - BitVec.ofNat 64 stackSize) stackSize p ∨ own p ∨
            (initState.dmem.get? p).isNone)) ∨
      AtAllocFailure st)
    ⟨initState, label entry⟩

/-! ## The end statements -/

/-- **Functional correctness of `leanvm_prover_prove`**, on any host placing the pinned functions
(`placed`) and under the runtime's contracts (`rt`): called on a valid input, it returns with `out`
holding `Ok` and the bytes of `Input.proof` when the statement's prover makes a proof, an `Err`
when it makes none; or it stops on an allocation failure. -/
def ProveCorrect (placed : ∀ [Host], Prop) (stackSize : Nat) : Prop :=
  ∀ [Host] (_hPlaced : placed) (x : Input) (_hValid : ValidInput x)
    (R own : BitVec 64 → Prop) (initState : MachineData) (retAddr : Int64)
    (_hPre : EntryPre stackSize 104 x R own initState retAddr),
    Returns proveLabel stackSize 104 own initState retAddr
      (fun d ↦ ProveOutAt d (reg initState .rsi) x.proof)

/-- **Functional correctness of `leanvm_prover_execute`**, on the same hosts and runtime: called on
a valid input, it returns with `out` holding the execution `Exec.execute` gives, or an error when it
fails; or it stops on an allocation failure. -/
def ExecuteCorrect (placed : ∀ [Host], Prop) (stackSize : Nat) : Prop :=
  ∀ [Host] (_hPlaced : placed) (x : Input) (_hValid : ValidInput x)
    (R own : BitVec 64 → Prop) (initState : MachineData) (retAddr : Int64)
    (_hPre : EntryPre stackSize 296 x R own initState retAddr),
    Returns executeLabel stackSize 296 own initState retAddr
      (fun d ↦ ExecuteOutAt d (reg initState .rsi) x.execution)

/-- **The end statements of the pinned prover.** -/
structure Theorems (placed : ∀ [Host], Prop) (stackSize : Nat) : Prop where
  proveCorrect : ProveCorrect placed stackSize
  executeCorrect : ExecuteCorrect placed stackSize

end

end ProverAsm.Statement
