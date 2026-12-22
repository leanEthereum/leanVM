module

public import ProverAsm.Model.End.Shim
public import ProverAsm.Model.End.Bytes
public import ProverAsm.Model.Shim.Output

/-!
# The shim's `leanvm_prover_prove` entry, past its callees

`leanvm_prover_prove` (`formal/Bridge/rustc_prover/shim/src/lib.rs`) is, around its two calls,
`start(input, output)` (decode the input, `Program::new`), the rate's `u32_of`, the buffer's
check and `cpu::prove(&program, &witness, public_input, rate)`, whose result it maps to the
output's status, words and buffer (`Shim.proveWrites`). This module states what the entry's
machine proof (its 259 instructions, the walk through `Cfg`'s cuts) is to establish, with the
callees' contracts as named hypotheses, and what follows from it for the model.

* `ProgramRepr`: the Rust values the callees pass in memory, abstract: a `Program` (216 bytes),
  one witness element `(String, Vec<Vec<F192>>)` (48 bytes), and `cpu::prove`'s
  `Result<(Vec<u8>, Stats), ProveError>`.
* `StartPost`: **`start`'s contract**, its post-state `m'` for the result slot `res` (`Started`'s
  layout, `Result<Started, u32>` in the program's first word's niche `-1`): on the words of the
  statement's input `x` (the areas `A` of `Encodes x A`, `Header.ofInput`, `Contents.ofAreas`),
  for some allocation oracle `o`, `Shim.start` either fails with `s`, which the slot holds as the
  error, or returns `program`, which the slot holds (`ProgramAt`), with its witness, `output`
  and public input.
* `CpuProvePost`: **`cpu::prove`'s contract**: called on `ProgramAt` of `program`, the witness
  slice and the public input `start` returned, at the rate `ρ`, it leaves in its result slot the
  model's `proveBytes` for that `program`.
* `EntryPost`: **what the entry establishes**: its returned status, the output's written words
  and the buffer's bytes are `entryWrites` for some oracle `o` of `start` on the input's areas,
  the `cpu::prove` result being `proveBytes` of the program `start` returned.
* `EntryPost.start`: the program `cpu::prove` is called on is the one `start` returns (`hd` of
  `modelProve_eq_specProve_start`); `entryPost_outcome`: from the model's account of
  `cpu::prove`'s bytes (`CpuProveFacts`, that theorem with `proveBytes_spec`) the entry's status
  is one of the end statement's `ProveOutcome`.

Not proved here: `EntryPost` from the contracts (the walk), and the contracts (`start`'s own
machine proof, `cpu::prove`'s).
-/

namespace ProverAsm.Model.End

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Prover
open ProverAsm.Model.Orch ProverAsm.Model.ExecOrch
open NativeRustcX64

@[expose] public section

variable {Trace Block : Type}

/-- The orchestration's types with the shim's program. -/
abbrev EntryTypes (Trace Block : Type) : Types :=
  ModelTypes ProverAsm.Model.Shim.Program Trace Block

/-! ## The Rust values in memory -/

/-- The Rust values the entry's callees pass, as predicates on memory (the pinned compiler's
layouts, which `start`'s and `cpu::prove`'s proofs fix): a `Program` of `216` bytes at an address;
a witness element, `(String, Vec<Vec<F192>>)`, `48` bytes; and `cpu::prove`'s result. -/
structure ProgramRepr (Trace Block : Type) where
  programAt : DataMem → BitVec 64 → ProverAsm.Model.Shim.Program → Prop
  witnessElem : DataMem → BitVec 64 → String × List (List E) → Prop
  resultAt : DataMem → BitVec 64 →
    Except (ProveError (EntryTypes Trace Block)) (List UInt8) → Prop

/-- `Started`'s layout in `start`'s result slot (`Result<Started<'_>, u32>`, `240 + 8 + 48`
bytes): the program at `0` (its first word the niche `-1` of the error), the witness `Vec` at
`216`, the output's address at `240`, the public input's two `F192` at `248` and `272`. The error
is the niche word `-1` and the `u32` status at `8`. -/
def startedWitness : Nat := 216
def startedOut : Nat := 240
def startedPublic : Nat := 248

/-! ## The contracts -/

open ProverAsm.Statement in
/-- **`start`'s post-state**: on the input `x`'s areas `A` (the words `start` reads, `Encodes x A`
with the areas' counts and pointers `pI … pV`) and some allocation oracle `o`, the slot `res`
holds `start`'s failure `s`, or the program it returned, its witness, the output's address and the
public input. -/
def StartPost (PR : ProgramRepr Trace Block) (x : Input) (outp res : BitVec 64)
    (m' : MachineData) : Prop :=
  ∃ (A : Areas) (pI pH pA pNB pNL pS pE pV : Nat) (o : List Bool),
    Encodes x A ∧ x.adv.mainFrame < 2 ^ 32 ∧
    ProverAsm.Model.Shim.AreaOk pI A.instructions.length 8 ∧
    ProverAsm.Model.Shim.AreaOk pH A.hints.length 8 ∧
    ProverAsm.Model.Shim.AreaOk pA A.armSizes.length 8 ∧
    ProverAsm.Model.Shim.AreaOk pNB (nameBytes A.names).length 1 ∧
    ProverAsm.Model.Shim.AreaOk pNL A.names.length 8 ∧
    ProverAsm.Model.Shim.AreaOk pS A.streams.length 8 ∧
    ProverAsm.Model.Shim.AreaOk pE A.entries.length 8 ∧
    ProverAsm.Model.Shim.AreaOk pV A.values.length 8 ∧
    match ProverAsm.Model.Shim.start
        (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV)
        (ProverAsm.Model.Shim.Contents.ofAreas A) o with
    | .error s =>
      NatAt (fun _ ↦ True) m'.dmem res 8 (2 ^ 64 - 1) ∧
        NatAt (fun _ ↦ True) m'.dmem (at' res 8) 4 s
    | .ok (program, _) =>
      PR.programAt m'.dmem res program ∧
        VecAt (fun _ ↦ True) 48 8 PR.witnessElem m'.dmem (at' res startedWitness)
          program.decoded.witness ∧
        NatAt (fun _ ↦ True) m'.dmem (at' res startedOut) 8 outp.toNat ∧
        F192At (fun _ ↦ True) m'.dmem (at' res startedPublic) program.decoded.publicInput.1 ∧
        F192At (fun _ ↦ True) m'.dmem (at' res (startedPublic + 24)) program.decoded.publicInput.2

open ProverAsm.Statement in
/-- **`cpu::prove`'s post-state** for the call the entry makes: on `ProgramAt` of `program` (the
entry's copy of it, RSI), the witness slice (RDX, RCX), the public input (R8) and the rate `ρ`
(R9), the result slot (RDI) holds `proveBytes` of that program: the orchestration's `Orch.prove`
on `program`, its witness and public input, then the transcript's bytes. -/
def CpuProvePost (PR : ProgramRepr Trace Block) (C : Callees (EntryTypes Trace Block))
    (x : Input) (program : ProverAsm.Model.Shim.Program) (ρ : Nat) (res : BitVec 64)
    (m' : MachineData) : Prop :=
  PR.resultAt m'.dmem res (proveBytes C x.prog x.input program program.decoded.witness ρ)

/-! ## The entry -/

open ProverAsm.Model.Shim (Written statusBadInput proveWrites) in
/-- **`leanvm_prover_prove`'s writes** past `start`'s result `rs` (its failure status, or its
program): the rate's `u32_of`, then the buffer's check and `cpu::prove`'s result `cpu program`
(`proveWrites`). -/
def entryWrites {T : Types} (pcOf : T.ExecError → Nat) (faultOf : T.ExecError → Execute.Fault)
    (rate buffer cap : Nat) (rs : Except Nat ProverAsm.Model.Shim.Program)
    (cpu : ProverAsm.Model.Shim.Program → Except (ProveError T) (List UInt8)) : Written :=
  match rs with
  | .error s => ⟨s, 0, 0, none⟩
  | .ok program =>
    if 2 ^ 32 ≤ rate then ⟨statusBadInput, 0, 0, none⟩
    else proveWrites pcOf faultOf buffer cap (cpu program)

/-- `start`'s result, its allocation oracle `o`: its failure or its program. -/
def startRun (hd : ProverAsm.Model.Shim.Header) (c : ProverAsm.Model.Shim.Contents)
    (o : List Bool) : Except Nat ProverAsm.Model.Shim.Program :=
  (ProverAsm.Model.Shim.start hd c).run' o

open ProverAsm.Statement in
/-- **What the entry establishes** (the walk's conclusion, from `StartPost` and `CpuProvePost`):
on the input `x` and the output at `outp` with the buffer `buf` of `cap` bytes, the memory `m'` at
the return holds the status and the words `entryWrites` gives, for some oracle `o` of `start` on
the input's areas, `cpu::prove`'s result being `proveBytes` of the program `start` returned, at
the rate word `x.rho`. -/
def EntryPost (C : Callees (EntryTypes Trace Block)) (x : Input) (outp buf : BitVec 64)
    (cap : Nat) (m' : MachineData) : Prop :=
  ∃ (A : Areas) (pI pH pA pNB pNL pS pE pV : Nat) (o : List Bool),
    Encodes x A ∧ x.adv.mainFrame < 2 ^ 32 ∧
    ProverAsm.Model.Shim.AreaOk pI A.instructions.length 8 ∧
    ProverAsm.Model.Shim.AreaOk pH A.hints.length 8 ∧
    ProverAsm.Model.Shim.AreaOk pA A.armSizes.length 8 ∧
    ProverAsm.Model.Shim.AreaOk pNB (nameBytes A.names).length 1 ∧
    ProverAsm.Model.Shim.AreaOk pNL A.names.length 8 ∧
    ProverAsm.Model.Shim.AreaOk pS A.streams.length 8 ∧
    ProverAsm.Model.Shim.AreaOk pE A.entries.length 8 ∧
    ProverAsm.Model.Shim.AreaOk pV A.values.length 8 ∧
    let w := entryWrites (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc)
        (fun e : (EntryTypes Trace Block).ExecError ↦ e.fault) x.rho buf.toNat cap
      (startRun (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV)
        (ProverAsm.Model.Shim.Contents.ofAreas A) o)
      fun program ↦ proveBytes C x.prog x.input program program.decoded.witness x.rho
    ProverAsm.Statement.status m' = w.status ∧ OutputWritten m'.dmem outp w.length w.faultPc ∧
      ∀ bs, w.bytes = some bs → BytesAt m'.dmem buf bs

/-- **The program `cpu::prove` is called on is the one `start` returns**: where `start`
succeeded in the entry (`EntryPost`'s oracle), the input `x`'s `start` is `hd` of
`modelProve_eq_specProve_start` for the program the entry's `cpu::prove` result is `proveBytes`
of. Where it failed it is with `ALLOC_FAILED`, for a valid input. -/
theorem EntryPost.start {C : Callees (EntryTypes Trace Block)}
    {x : ProverAsm.Statement.Input} {outp buf : BitVec 64} {cap : Nat} {m' : MachineData}
    (hv : ProverAsm.Statement.ValidInput x) (h : EntryPost C x outp buf cap m') :
    ∃ (A : ProverAsm.Statement.Areas) (pI pH pA pNB pNL pS pE pV : Nat) (o : List Bool),
      ProverAsm.Statement.Encodes x A ∧ x.adv.mainFrame < 2 ^ 32 ∧
      ProverAsm.Model.Shim.AreaOk pI A.instructions.length 8 ∧
      ProverAsm.Model.Shim.AreaOk pH A.hints.length 8 ∧
      ProverAsm.Model.Shim.AreaOk pA A.armSizes.length 8 ∧
      ProverAsm.Model.Shim.AreaOk pNB (ProverAsm.Statement.nameBytes A.names).length 1 ∧
      ProverAsm.Model.Shim.AreaOk pNL A.names.length 8 ∧
      ProverAsm.Model.Shim.AreaOk pS A.streams.length 8 ∧
      ProverAsm.Model.Shim.AreaOk pE A.entries.length 8 ∧
      ProverAsm.Model.Shim.AreaOk pV A.values.length 8 ∧
      ((∃ program o', ProverAsm.Model.Shim.start
          (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV)
          (ProverAsm.Model.Shim.Contents.ofAreas A) o = .ok (program, o')) ∨
        ProverAsm.Statement.status m' = ProverAsm.Model.Shim.allocFailed) := by
  obtain ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, he, hmf, hI, hH, hA, hNB, hNL, hS, hE, hV, hw⟩ := h
  refine ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, he, hmf, hI, hH, hA, hNB, hNL, hS, hE, hV, ?_⟩
  cases hs : ProverAsm.Model.Shim.start
      (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV)
      (ProverAsm.Model.Shim.Contents.ofAreas A) o with
  | ok r => exact .inl ⟨r.1, r.2, by rw [← hs]⟩
  | error s =>
    right
    have hs' := ProverAsm.Model.Shim.start_error_allocFailed hv he hmf hI hH hA hNB hNL hS hE hV
      o s hs
    have hr : startRun (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV)
        (ProverAsm.Model.Shim.Contents.ofAreas A) o = .error s := by
      simp [startRun, StateT.run', hs]
    dsimp only at hw
    have := hw.1
    rw [hr] at this
    simpa [entryWrites, hs'] using this

open ProverAsm.Statement in
/-- **The model's account of `cpu::prove`'s bytes** for the program `start` returns on the input's
areas: `ProveSpec`, the end statement's account of the result's cases. It is
`ExecOrch.prove_outcome_seg`'s and `End.proveBytes_spec`'s conclusions, on the hypotheses of
`modelProve_eq_specProve_start` (`hd` the `start` of the areas, `hex` for that program). -/
def CpuProveFacts (C : Callees (EntryTypes Trace Block)) (x : Input) : Prop :=
  ∀ (A : Areas) (pI pH pA pNB pNL pS pE pV : Nat) (o o' : List Bool)
    (program : ProverAsm.Model.Shim.Program),
    Encodes x A →
    ProverAsm.Model.Shim.start
      (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV)
      (ProverAsm.Model.Shim.Contents.ofAreas A) o = .ok (program, o') →
    ProverAsm.Model.Shim.ProveSpec (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc)
      (fun e ↦ e.fault) x (proveBytes C x.prog x.input program program.decoded.witness x.rho)

open ProverAsm.Statement in
/-- **The entry's status is one the end statement allows** (`ProveOutcome`), from what the walk
establishes (`EntryPost`) and the model's account of `cpu::prove`'s bytes (`CpuProveFacts`): on a
valid input with a rate word below `2^32` and an output whose buffer of nonzero capacity is
nonzero (`OutputAt`). A failure of `start` is `ALLOC_FAILED` (`ProveOutcome`'s `s = 4`). -/
theorem entryPost_outcome {C : Callees (EntryTypes Trace Block)} {x : Input}
    {outp buf : BitVec 64} {cap : Nat} {m' : MachineData} (hv : ValidInput x)
    (hrho : x.rho < 2 ^ 32) (hbuf : cap ≠ 0 → buf ≠ 0) (h : EntryPost C x outp buf cap m')
    (hf : CpuProveFacts C x) :
    ProveOutcome x outp buf cap m'.dmem (status m') := by
  obtain ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, he, hmf, hI, hH, hA, hNB, hNL, hS, hE, hV, hw⟩ := h
  dsimp only at hw
  obtain ⟨hst, hout, hbytes⟩ := hw
  cases hs : ProverAsm.Model.Shim.start
      (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV)
      (ProverAsm.Model.Shim.Contents.ofAreas A) o with
  | error s =>
    have hs' := ProverAsm.Model.Shim.start_error_allocFailed hv he hmf hI hH hA hNB hNL hS hE hV
      o s hs
    have hr : startRun (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV)
        (ProverAsm.Model.Shim.Contents.ofAreas A) o = .error s := by
      simp [startRun, StateT.run', hs]
    rw [hr] at hst
    simp only [entryWrites] at hst
    right; right; left
    rw [hst, hs']; rfl
  | ok r =>
    have hr : startRun (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV)
        (ProverAsm.Model.Shim.Contents.ofAreas A) o = .ok r.1 := by
      simp [startRun, StateT.run', hs]
    rw [hr] at hst hout hbytes
    simp only [entryWrites, not_le.mpr hrho] at hst hout hbytes
    obtain ⟨program, o'⟩ := r
    have hspec := hf A pI pH pA pNB pNL pS pE pV o o' program he hs
    rw [hst]
    exact ProverAsm.Model.Shim.proveWrites_outcome hspec hbuf hout hbytes

end

end ProverAsm.Model.End
