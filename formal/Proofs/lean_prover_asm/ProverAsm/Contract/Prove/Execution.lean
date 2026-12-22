module

public import ProverX64V3Clmul.Shim.Contracts

/-!
# `cpu::prove`'s callees: `execute_with` and `prove_execution`, as hypotheses

`cpu::prove(res, &program, witness, len, &public, rate)` (`CpuProveSpec`, `Shim/Contracts.lean`)
checks the rate, calls `execute::execute_with(slot, &program, witness, len, &public, &mut lanes)`,
copies its `Result<Execution, ExecError>` (296 bytes), and on `Ok` tail-calls
`prove_execution(res, &program, exec, blocks, &public, rate)`, on `Err` returns
`ProveError::Execution` and frees the lanes' buffer. This module states the two callees' contracts,
against the model's `Callees.executeWith` and `Orch.proveExecution`:

* `ExecuteWithSpec`: on a `Program` holding `program` and its witness slice, with an empty
  `Vec<[u64; 25]>`, the slot holds the model's run (`ExecRepr.execAt`) or its error, as
  `cpu::prove`'s result holds `ProveError::Execution` one word further (`ResultAt`), and the `Vec`
  the model's Keccak lanes (`ExecRepr.lanesAt`).
* `ProveExecutionSpec`: on the program, a run, its lanes and the public input, at a rate in
  `1..=4`, the slot holds `proveExecBytes`, the model's `prove_execution` run from the sponge's
  seed; the run's and the lanes' blocks go back to the runtime.

How a run and the lanes sit in memory is open (`ExecRepr`), as the program's is (`ProgramRepr`):
an instance comes with `execute_with`'s proof (ExecOnce2, B2.1). Each callee writes the caller's
slots it is given and does not keep them (`SlotsKept`). `ProveExecutionSpec` is what B2.7's proof of
`prove_execution` (lane A's fragments and lane B's glue) concludes.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.End ProverAsm.Statement ProverX64V3Clmul.Shim
open LeanVM LeanVM.Prover ProverAsm.Model.Orch LeanVM.Parameters LeanVM.Semantics
open LeanVM.Protocol.Verifier LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash
open LeanVM.Extraction

@[expose] public section

/-- The caller's slots `L` are not the runtime's in `σ'`: a callee that writes them (its gift
`G`) does not keep them. -/
def SlotsKept (σ' : RtState) (L : List (BitVec 64 × Nat)) : Prop :=
  ∀ q ∈ L, ∀ i < q.2, ¬ σ'.own (q.1 + BitVec.ofNat 64 i)

/-- `execute::execute_with`. -/
def executeWithLabel : Label :=
  "_RNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu7execute12execute_with"

/-- `cpu::prove_execution`. -/
def proveExecutionLabel : Label :=
  "_RNvNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu15prove_execution"

/-- **How a run and the Keccak lanes sit in memory** (open, as `ProgramRepr`): `execAt d a e bl`,
the 296-byte `Execution` at `a` holds `e`, its heap the blocks `bl`; `lanesAt d p n ks`, the `n`
lanes `[u64; 25]` at `p` are `ks`. Each depends only on the bytes it names. A run moves
(`execAt_move`: `cpu::prove` moves it from `execute_with`'s slot to `prove_execution`'s
argument), so an instance's 296 bytes hold no pointer into themselves. -/
structure ExecRepr (Trace Block : Type) where
  execAt : DataMem → BitVec 64 → Execution (EntryTypes Trace Block) → List HeapBlock → Prop
  execAt_move : ∀ {d d' : DataMem} {a a' : BitVec 64} {e : Execution (EntryTypes Trace Block)}
    {bl : List HeapBlock}, execAt d a e bl →
    (∀ i < 296, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)) →
    (∀ b ∈ bl, ∀ i < b.2, d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)) →
    execAt d' a' e bl
  lanesAt : DataMem → BitVec 64 → Nat → Blocks → Prop
  lanesAt_frame : ∀ {d d' : DataMem} {p : BitVec 64} {n : Nat} {ks : Blocks}, lanesAt d p n ks →
    (∀ i < 200 * n, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) →
    lanesAt d' p n ks

/-- The `Vec<[u64; 25]>` at `a` (`(cap, ptr, len)`) holds the lanes `ks`, its buffer the blocks
`bl` (`vecBlock 200`). -/
def ExecRepr.vecAt {Trace Block : Type} (XR : ExecRepr Trace Block) (d : DataMem) (a : BitVec 64)
    (ks : Blocks) (bl : List HeapBlock) : Prop :=
  fieldOf d a 2 ≤ fieldOf d a 0 ∧ 200 * fieldOf d a 0 < 2 ^ 63 ∧
    XR.lanesAt d (BitVec.ofNat 64 (fieldOf d a 1)) (fieldOf d a 2) ks ∧
    bl = vecBlock 200 (fieldOf d a 0) (fieldOf d a 1)

/-- `execute_with(slot, &program, witness, len, &public, &mut lanes)`'s precondition (RDI, RSI,
RDX, RCX, R8, R9): `CpuProvePre`'s, without the rate, and an empty `Vec` (capacity and length `0`)
at R9; the slot, the program, the public input and the `Vec` apart from the runtime's memory and
the call's stack. -/
def ExecuteWithPre [Kraken.Labels] (PR : ProgramRepr) (rt : Runtime) (S : Nat) (σ : RtState)
    (x : Input) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) :
    Prop :=
  let res := reg m .rdi; let pa := reg m .rsi; let pi := reg m .r8; let v := reg m .r9
  RtPre rt S σ m ∧ m.df = false ∧ PR.programAt m.dmem pa program bl ∧ (∀ b ∈ bl, b ∈ σ.live) ∧
    (∀ b ∈ bl, ∀ i < b.2, ¬ scratchRet m S (b.1 + BitVec.ofNat 64 i)) ∧
    SliceAt 48 8 PR.witnessElem m.dmem (reg m .rdx).toNat program.decoded.witness ∧
    (∃ wbl, WitnessIn PR m.dmem (reg m .rdx).toNat program.decoded.witness wbl ∧
      ∀ b ∈ wbl, ∀ i < b.2, ¬ scratchRet m S (b.1 + BitVec.ofNat 64 i)) ∧
    (reg m .rcx).toNat = program.decoded.witness.length ∧
    (∀ j < 6, fieldOf m.dmem pi j = (publicInputWords x.input).getD j 0) ∧
    fieldOf m.dmem v 0 = 0 ∧ fieldOf m.dmem v 2 = 0 ∧
    CallerObjs σ m S [(res, 296), (pa, 216), (pi, 48), (v, 24)]

/-- `execute_with`'s postcondition: the runtime from `σ` to some `σ'`, every live block still
live, memory changed in the slot and the `Vec`; the `Vec` holds the model's lanes; the slot holds
the model's run (its first word not the error's niche `-1`) or its error, as `ResultAt` has
`ProveError::Execution` one word further. The run's and the lanes' blocks are handed out. -/
def ExecuteWithPostM [Kraken.Labels] {Trace Block : Type} (C : Callees (EntryTypes Trace Block))
    (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (σ : RtState) (x : Input)
    (program : ProverAsm.Model.Shim.Program) (m m' : MachineData) : Prop :=
  let res := reg m .rdi; let v := reg m .r9
  let run := C.executeWith program program.decoded.witness (x.input.word0, x.input.word1)
  ∃ σ', RtPostW rt S σ σ' (fun p ↦ InRange res 296 p ∨ InRange v 24 p) m m' ∧ m'.df = false ∧
    SlotsKept σ' [(res, 296), (v, 24)] ∧ KeepsLive σ σ' ∧ ∃ ebl kbl, XR.vecAt m'.dmem v run.2 kbl ∧ Owned σ m σ' (ebl ++ kbl) ∧
    match run.1 with
    | .ok e => fieldOf m'.dmem res 0 ≠ 2 ^ 64 - 1 ∧ XR.execAt m'.dmem res e ebl
    | .error e => fieldOf m'.dmem res 0 = 2 ^ 64 - 1 ∧
      ResultAt (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc)
        (fun e : (EntryTypes Trace Block).ExecError ↦ e.fault)
        (fun k ↦ fieldOf m'.dmem res (k + 1)) m'.dmem (.error (.execution e)) ebl

/-- **`execute_with`'s contract** on the input `x`. -/
def ExecuteWithSpec [Host] {Trace Block : Type} (PR : ProgramRepr)
    (C : Callees (EntryTypes Trace Block)) (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat)
    (x : Input) : Prop :=
  ∀ σ program bl, SpecOrAlloc (Kraken.label! executeWithLabel) (ExecuteWithPre PR rt S σ x program bl)
    (ExecuteWithPostM C XR rt S σ x program)

/-- **The bytes `prove_execution` writes**: the model's `prove_execution`'s transcript run from
the sponge's seed, `GrindFailed` if a grind finds no nonce (`proveBytes` past the executor). -/
def proveExecBytes {Trace Block : Type} (C : Callees (EntryTypes Trace Block))
    (prog : LeanIsaProgram) (input : PublicInput) (program : ProverAsm.Model.Shim.Program)
    (e : Execution (EntryTypes Trace Block)) (ks : Blocks) (ρ : Nat) :
    Except (ProveError (EntryTypes Trace Block)) Proof :=
  match proveExecution C program e ks (input.word0, input.word1) ρ with
  | .error err => .error err
  | .ok (S, _) =>
    match transcriptBytes prog input S with
    | some bytes => .ok bytes
    | none => .error .grindFailed

/-- `prove_execution(res, &program, exec, blocks, &public, rate)`'s precondition (RDI, RSI, RDX,
RCX, R8, R9): the runtime's; the program at RSI; the run `e` at RDX and its lanes `ks` in the `Vec`
at RCX (both moved in), their blocks live and off the call's stack; the public input; the rate `ρ`, in `1..=4`; the slot,
the program, the run, the `Vec` and the public input apart from the runtime's memory and the
call's stack. -/
def ProveExecutionPre [Kraken.Labels] {Trace Block : Type} (PR : ProgramRepr)
    (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat) (σ : RtState) (x : Input)
    (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock)
    (e : Execution (EntryTypes Trace Block)) (ks : Blocks) (ebl kbl : List HeapBlock) (ρ : Nat)
    (m : MachineData) : Prop :=
  let res := reg m .rdi; let pa := reg m .rsi; let ea := reg m .rdx; let v := reg m .rcx
  let pi := reg m .r8
  RtPre rt S σ m ∧ m.df = false ∧ PR.programAt m.dmem pa program bl ∧
    XR.execAt m.dmem ea e ebl ∧ XR.vecAt m.dmem v ks kbl ∧
    (∀ b ∈ bl ++ ebl ++ kbl, b ∈ σ.live) ∧
    (∀ b ∈ bl ++ ebl ++ kbl, ∀ i < b.2, ¬ scratchRet m S (b.1 + BitVec.ofNat 64 i)) ∧
    (∀ j < 6, fieldOf m.dmem pi j = (publicInputWords x.input).getD j 0) ∧
    (reg m .r9).toNat = ρ ∧ 1 ≤ ρ ∧ ρ ≤ 4 ∧
    CallerObjs σ m S [(res, 296), (pa, 216), (ea, 296), (v, 24), (pi, 48)]

/-- `prove_execution`'s postcondition: the runtime from `σ` to some `σ'`, memory changed in the
slot, the moved run and `Vec` and their blocks, which go back to the runtime; every other live
block that is not empty still live; the slot holds `proveExecBytes` (`ResultAt`), its blocks handed out. -/
def ProveExecutionPostM [Kraken.Labels] {Trace Block : Type}
    (C : Callees (EntryTypes Trace Block)) (rt : Runtime) (S : Nat) (σ : RtState) (x : Input)
    (program : ProverAsm.Model.Shim.Program) (e : Execution (EntryTypes Trace Block)) (ks : Blocks)
    (ebl kbl : List HeapBlock) (ρ : Nat) (m m' : MachineData) : Prop :=
  let res := reg m .rdi
  ∃ σ', RtPostW rt S σ σ' (fun p ↦ InRange res 296 p ∨ InRange (reg m .rdx) 296 p ∨
      InRange (reg m .rcx) 24 p ∨ ∃ b ∈ ebl ++ kbl, InRange b.1 b.2 p) m m' ∧ m'.df = false ∧
    SlotsKept σ' [(res, 296), (reg m .rdx, 296), (reg m .rcx, 24)] ∧
    (∀ b ∈ σ.live, 0 < b.2 → b ∉ ebl ++ kbl → b ∈ σ'.live) ∧
    ∃ rbl, ResultAt (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc)
      (fun e : (EntryTypes Trace Block).ExecError ↦ e.fault) (fieldOf m'.dmem res) m'.dmem
      (proveExecBytes C x.prog x.input program e ks ρ) rbl ∧ Owned σ m σ' rbl

/-- **`prove_execution`'s contract** on the input `x`. -/
def ProveExecutionSpec [Host] {Trace Block : Type} (PR : ProgramRepr)
    (C : Callees (EntryTypes Trace Block)) (XR : ExecRepr Trace Block) (rt : Runtime) (S : Nat)
    (x : Input) : Prop :=
  ∀ σ program bl e ks ebl kbl ρ, SpecOrAlloc (Kraken.label! proveExecutionLabel)
    (ProveExecutionPre PR XR rt S σ x program bl e ks ebl kbl ρ)
    (ProveExecutionPostM C rt S σ x program e ks ebl kbl ρ)

end

end ProverAsm.Contract.Prove
