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

/-- A heap block the allocator handed out: its address and its byte count. -/
abbrev HeapBlock := BitVec 64 × Nat

/-- The 8-byte word `k` of the value at `a`, little-endian. -/
def fieldOf (d : DataMem) (a : BitVec 64) (k : Nat) : Nat :=
  ProverAsm.Runtime.wordOf d (a + BitVec.ofNat 64 (8 * k)) 8

/-- A `Vec`'s buffer of elements of `size` bytes: a block of `size · cap` bytes at `ptr`, unless
its capacity `cap` is `0` (then it owns no block). -/
def vecBlock (size cap ptr : Nat) : List HeapBlock :=
  if cap = 0 then [] else [(BitVec.ofNat 64 ptr, size * cap)]

/-- The buffers of the `n` `Vec<F192>` from the `i`th of the array at `v` (`(cap, ptr, len)`,
24 bytes each), in `drop`'s order. -/
def innerBlocks (d : DataMem) (v : BitVec 64) (i n : Nat) : List HeapBlock :=
  (List.range' i n).flatMap fun j ↦
    vecBlock 24 (fieldOf d (v + BitVec.ofNat 64 (24 * j)) 0)
      (fieldOf d (v + BitVec.ofNat 64 (24 * j)) 1)

/-- The blocks of the witness element `(String, Vec<Vec<F192>>)` at `e` (48 bytes: the name's
`(cap, ptr, len)` at `0`, the columns' at `24`), in `drop`'s order: the name's, each column's, the
columns' array. -/
def elemBlocks (d : DataMem) (e : BitVec 64) : List HeapBlock :=
  vecBlock 1 (fieldOf d e 0) (fieldOf d e 1) ++
    innerBlocks d (BitVec.ofNat 64 (fieldOf d e 4)) 0 (fieldOf d e 5) ++
    vecBlock 24 (fieldOf d e 3) (fieldOf d e 4)

/-- The blocks of the `n` witness elements from the `i`th of the array at `w`, in `drop`'s order. -/
def elemsBlocks (d : DataMem) (w : BitVec 64) (i n : Nat) : List HeapBlock :=
  (List.range' i n).flatMap fun j ↦ elemBlocks d (w + BitVec.ofNat 64 (48 * j))

/-- The blocks of the witness `Vec` at `h` (`(cap, ptr, len)`), in `drop`'s order: its elements',
then its buffer. -/
def witnessBlocks (d : DataMem) (h : BitVec 64) : List HeapBlock :=
  elemsBlocks d (BitVec.ofNat 64 (fieldOf d h 1)) 0 (fieldOf d h 2) ++
    vecBlock 48 (fieldOf d h 0) (fieldOf d h 1)

/-- The shape of the witness `Vec` at `h` that its `drop` reads: the `Vec` and each element's
columns within their capacities. -/
def WitnessShape (d : DataMem) (h : BitVec 64) : Prop :=
  fieldOf d h 2 ≤ fieldOf d h 0 ∧ ∀ i < fieldOf d h 2,
    fieldOf d (BitVec.ofNat 64 (fieldOf d h 1) + BitVec.ofNat 64 (48 * i)) 5 ≤
      fieldOf d (BitVec.ofNat 64 (fieldOf d h 1) + BitVec.ofNat 64 (48 * i)) 3

/-- The Rust values `start` returns and `cpu::prove` reads, as predicates on memory (the pinned
compiler's layouts, which `start`'s and `cpu::prove`'s proofs fix):

* `progOf d bs p bl`: the 216 bytes `bs` of a `Program` hold `p`, its heap the blocks `bl`; it
  depends on memory only in `bl` (`progOf_frame`).
* `witnessElem d e x`: the witness element `(String, Vec<Vec<F192>>)` at `e` holds `x`; it depends
  on memory only in its 48 bytes and its blocks (`witnessElem_frame`). -/
structure ProgramRepr where
  progOf : DataMem → List UInt8 → ProverAsm.Model.Shim.Program → List HeapBlock → Prop
  progOf_frame : ∀ {d d' : DataMem} {bs : List UInt8} {p : ProverAsm.Model.Shim.Program}
    {bl : List HeapBlock}, progOf d bs p bl →
    (∀ b ∈ bl, ∀ i < b.2, d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)) →
    progOf d' bs p bl
  witnessElem : DataMem → BitVec 64 → String × List (List E) → Prop
  witnessElem_frame : ∀ {d d' : DataMem} {e : BitVec 64} {x : String × List (List E)},
    witnessElem d e x →
    (∀ i < 48, d'.get? (e + BitVec.ofNat 64 i) = d.get? (e + BitVec.ofNat 64 i)) →
    (∀ b ∈ elemBlocks d e, ∀ i < b.2,
      d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)) →
    witnessElem d' e x

/-- A `Program` at `a` holding `p`, its heap the blocks `bl`: its 216 bytes and `progOf`. -/
def ProgramRepr.programAt (PR : ProgramRepr) (d : DataMem) (a : BitVec 64)
    (p : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) : Prop :=
  ∃ bs : List UInt8, bs.length = 216 ∧ BytesAt d a bs ∧ PR.progOf d bs p bl

/-- **A `Program`'s copy**: its 216 bytes copied from `a` to `a'`, its heap's blocks unchanged,
the copy holds the same program. -/
theorem ProgramRepr.programAt_copy {PR : ProgramRepr} {d d' : DataMem} {a a' : BitVec 64}
    {p : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} (h : PR.programAt d a p bl)
    (hc : ∀ i < 216, d'.get? (a' + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hb : ∀ b ∈ bl, ∀ i < b.2,
      d'.get? (b.1 + BitVec.ofNat 64 i) = d.get? (b.1 + BitVec.ofNat 64 i)) :
    PR.programAt d' a' p bl := by
  obtain ⟨bs, hlen, hbs, hp⟩ := h
  exact ⟨bs, hlen, fun i hi ↦ (hc i (hlen ▸ hi)).trans (hbs i hi), PR.progOf_frame hp hb⟩

/-- The blocks `bl` were handed out since `m`, the runtime at `σ` then (each byte the runtime's or
not data memory in `m`), each once, and are live at `σ'`. -/
def Owned (σ : ProverAsm.Runtime.RtState) (m : MachineData) (σ' : ProverAsm.Runtime.RtState)
    (bl : List HeapBlock) : Prop :=
  bl.Nodup ∧ ∀ b ∈ bl, b ∈ σ'.live ∧ ∀ i < b.2,
    σ.own (b.1 + BitVec.ofNat 64 i) ∨ (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone

/-- `Started`'s layout in `start`'s result slot (`Result<Started<'_>, u32>`, `240 + 8 + 48`
bytes): the program at `0` (its first word the niche `-1` of the error), the witness `Vec` at
`216`, the output's address at `240`, the public input's two `F192` at `248` and `272`. The error
is the niche word `-1` and the `u32` status at `8`. -/
def startedWitness : Nat := 216
def startedOut : Nat := 240
def startedPublic : Nat := 248

/-- `cpu::ProveError`'s variants but `Execution`, as the first word of `cpu::prove`'s result: the
niche `2^63 + k` of the `Execution`'s site `String`'s capacity. -/
def errTag (k : Nat) : Nat := 2 ^ 63 + k

/-- A fault's variant: its status less `32`. -/
def faultIdx (f : Execute.Fault) : Nat := ProverAsm.Model.Shim.faultStatusOf f - 32

/-- **`cpu::prove`'s result at `res`** (`Result<(Vec<u8>, Stats), ProveError>`), its heap the
blocks `bl`: the proof's bytes (the niche `-1`, then the `Vec<u8>`'s `(cap, ptr, len)`), or an
error: `Execution`'s site `String` at `0` (its capacity below `2^63`), its fault's variant at `24`
(a `u32`), a `Witness` fault's `String` at `32`, its `pc` at `96` (a `u32`);
`UnconstrainedReads`' `Vec<u32>` at `8`; the others the tag alone. -/
def ResultAt {T : Types} (pcOf : T.ExecError → Nat) (faultOf : T.ExecError → Execute.Fault)
    (d : DataMem) (res : BitVec 64) :
    Except (ProveError T) (List UInt8) → List HeapBlock → Prop
  | .ok bytes, bl => fieldOf d res 0 = 2 ^ 64 - 1 ∧ fieldOf d res 3 = bytes.length ∧
    bytes.length ≤ fieldOf d res 1 ∧ BytesAt d (BitVec.ofNat 64 (fieldOf d res 2)) bytes ∧
    bl = vecBlock 1 (fieldOf d res 1) (fieldOf d res 2)
  | .error (.invalidRate _), bl => fieldOf d res 0 = errTag 0 ∧ bl = []
  | .error (.execution e), bl => fieldOf d res 0 < 2 ^ 63 ∧
    fieldOf d res 3 % 2 ^ 32 = faultIdx (faultOf e) ∧ fieldOf d res 12 % 2 ^ 32 = pcOf e ∧
    bl = vecBlock 1 (fieldOf d res 0) (fieldOf d res 1) ++
      (if faultIdx (faultOf e) = 5 then vecBlock 1 (fieldOf d res 4) (fieldOf d res 5) else [])
  | .error (.unconstrainedReads _), bl => fieldOf d res 0 = errTag 2 ∧
    bl = vecBlock 4 (fieldOf d res 1) (fieldOf d res 2)
  | .error (.witnessOutOfRange _), bl => fieldOf d res 0 = errTag 3 ∧ bl = []
  | .error .grindFailed, bl => fieldOf d res 0 = errTag 4 ∧ bl = []

/-! ## The contracts -/

open ProverAsm.Statement in
/-- **`start`'s post-state**: on the input `x`'s areas `A` (the words `start` reads, `Encodes x A`
with the areas' counts and pointers `pI … pV`) and some allocation oracle `o`, the slot `res` in
`d'` holds `start`'s failure `s`, or the program it returned with its heap's blocks `bl`, its
witness, the output's address and the public input; the program's and the witness's blocks were
handed out since the call `m` (the runtime at `σ`) and are live at `σ'`. -/
def StartPost (PR : ProgramRepr) (x : Input) (outp res : BitVec 64)
    (σ : ProverAsm.Runtime.RtState) (m : MachineData) (σ' : ProverAsm.Runtime.RtState)
    (d' : DataMem) : Prop :=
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
    | .error s => fieldOf d' res 0 = 2 ^ 64 - 1 ∧ fieldOf d' res 1 % 2 ^ 32 = s
    | .ok (program, _) => fieldOf d' res 0 ≠ 2 ^ 64 - 1 ∧ ∃ bl,
      PR.programAt d' res program bl ∧
        VecAt (fun _ ↦ True) 48 8 PR.witnessElem d' (at' res startedWitness)
          program.decoded.witness ∧
        WitnessShape d' (at' res startedWitness) ∧
        fieldOf d' res (startedOut / 8) = outp.toNat ∧
        F192At (fun _ ↦ True) d' (at' res startedPublic) program.decoded.publicInput.1 ∧
        F192At (fun _ ↦ True) d' (at' res (startedPublic + 24)) program.decoded.publicInput.2 ∧
        Owned σ m σ' (bl ++ witnessBlocks d' (at' res startedWitness))

open ProverAsm.Statement in
/-- **`cpu::prove`'s post-state** for the call the entry makes: on `ProgramAt` of `program` (the
entry's copy of it, RSI), the witness slice (RDX, RCX), the public input (R8) and the rate `ρ`
(R9), the result slot `res` (RDI) in `d'` holds `proveBytes` of that program (the orchestration's
`Orch.prove` on `program`, its witness and public input, then the transcript's bytes), its blocks
handed out since the call `m` (the runtime at `σ`) and live at `σ'`. -/
def CpuProvePost (C : Callees (EntryTypes Trace Block)) (x : Input)
    (program : ProverAsm.Model.Shim.Program) (ρ : Nat) (res : BitVec 64)
    (σ : ProverAsm.Runtime.RtState) (m : MachineData) (σ' : ProverAsm.Runtime.RtState)
    (d' : DataMem) : Prop :=
  ∃ bl, ResultAt (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc)
      (fun e : (EntryTypes Trace Block).ExecError ↦ e.fault) d' res
      (proveBytes C x.prog x.input program program.decoded.witness ρ) bl ∧ Owned σ m σ' bl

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
`ExecOrch.prove_outcome`'s and `End.proveBytes_spec`'s conclusions, on the hypotheses of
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
