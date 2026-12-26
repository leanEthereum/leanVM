module

public import ProverX64V3Clmul.Shim.Inv
public import ProverX64V3Clmul.Shim.Cuts

/-!
# `leanvm_prover_prove`: the run, its writes and its end

- `Run`, `RunOk`: what `start` returned (the model's areas, oracle and program, the program's
  bytes and blocks, the witness's `Vec`, the memory `dh` right after `start`, where the heap's
  values are read);
- `Run.W`: the writes the entry is to make (`entryWrites`), from the run;
- `Final`: the entry's end: the return with `EntryPost`, the callee-saved registers, memory changed
  only in the output's words and buffer, the stack, the runtime's memory and memory that was not
  data memory; or an allocation failure;
- `final_of`: `Final` from the return's facts.
-/

namespace ProverX64V3Clmul.Shim

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Model.End
open ProverAsm.Statement LeanVM LeanVM.Prover ProverAsm.Model.Orch

@[expose] public section

/-- **What `start` returned**: the model's areas, pointers and oracle, the program; the program's
216 bytes and its heap's blocks; the memory right after `start`; the witness's buffer, length and
capacity. -/
structure Run where
  A : Areas
  pI : Nat
  pH : Nat
  pA : Nat
  pNB : Nat
  pNL : Nat
  pS : Nat
  pE : Nat
  pV : Nat
  o : List Bool
  program : ProverAsm.Model.Shim.Program
  bl : List HeapBlock
  pbytes : List UInt8
  dh : DataMem
  wptr : Nat
  wlen : Nat
  wcap : Nat

namespace Run

/-- The header `start` decodes. -/
def hd (x : Input) (r : Run) : ProverAsm.Model.Shim.Header :=
  ProverAsm.Model.Shim.Header.ofInput x r.A r.pI r.pH r.pA r.pNB r.pNL r.pS r.pE r.pV

/-- The witness's buffer. -/
def wb (r : Run) : List HeapBlock := vecBlock 48 r.wcap r.wptr

/-- The witness's elements from the `i`th. -/
def elems (r : Run) (i : Nat) : List HeapBlock :=
  elemsBlocks r.dh (BitVec.ofNat 64 r.wptr) i (r.wlen - i)

end Run

/-- `start`'s result slot, `40(%rsp)`: the frame's offset `48`. -/
def Ctx.res (c : Ctx) : BitVec 64 := c.base + BitVec.ofNat 64 48

section
variable {Trace Block : Type}

/-- **The run is `start`'s**: the model's preconditions, `start` returning the program, the
program's bytes (in the slot) and blocks (its layout's), the witness's elements, their shape, the
blocks fresh and distinct. -/
structure RunOk [Kraken.Labels] (PR : ProgramRepr) (c : Ctx) (x : Input) (r : Run) : Prop where
  encodes : Encodes x r.A
  mainFrame : x.adv.mainFrame < 2 ^ 32
  areas : ProverAsm.Model.Shim.AreaOk r.pI r.A.instructions.length 8 ∧
    ProverAsm.Model.Shim.AreaOk r.pH r.A.hints.length 8 ∧
    ProverAsm.Model.Shim.AreaOk r.pA r.A.armSizes.length 8 ∧
    ProverAsm.Model.Shim.AreaOk r.pNB (nameBytes r.A.names).length 1 ∧
    ProverAsm.Model.Shim.AreaOk r.pNL r.A.names.length 8 ∧
    ProverAsm.Model.Shim.AreaOk r.pS r.A.streams.length 8 ∧
    ProverAsm.Model.Shim.AreaOk r.pE r.A.entries.length 8 ∧
    ProverAsm.Model.Shim.AreaOk r.pV r.A.values.length 8
  start : ∃ q, startRun (r.hd x) (ProverAsm.Model.Shim.Contents.ofAreas r.A) r.o = .ok q ∧
    HintPerm q r.program
  pbytes : r.pbytes.length = 216
  prog : PR.progOf r.dh r.pbytes r.program r.bl
  pslot : BytesAt r.dh c.res r.pbytes
  pok : ProgramOk r.dh c.res
  pbl : r.bl = programBlocks r.dh c.res
  witness : SliceAt 48 8 PR.witnessElem r.dh r.wptr r.program.decoded.witness
  wlen : r.wlen = r.program.decoded.witness.length
  wcap : r.wlen ≤ r.wcap ∧ r.wcap < 2 ^ 63
  wptrLt : r.wptr < 2 ^ 64
  shape : WitnessShape r.dh r.wptr r.wlen
  fresh : ∀ b ∈ r.bl ++ wBlocks r.dh r.wptr r.wlen r.wcap, FreshB c b
  nodup : (r.bl ++ wBlocks r.dh r.wptr r.wlen r.wcap).Nodup

/-- **The run's program at `a`**: its 216 bytes there, in memory that agrees with `start`'s on its
blocks. -/
theorem RunOk.programAt [Kraken.Labels] {PR : ProgramRepr} {c : Ctx} {x : Input} {r : Run}
    (hr : RunOk PR c x r) {d : DataMem} {a : BitVec 64} (hb : BytesAt d a r.pbytes)
    (hag : ∀ b ∈ r.bl, ∀ i < b.2,
      d.get? (b.1 + BitVec.ofNat 64 i) = r.dh.get? (b.1 + BitVec.ofNat 64 i)) :
    PR.programAt d a r.program r.bl :=
  ProgramRepr.programAt_copy (a := c.res) ⟨⟨r.pbytes, hr.pbytes, hr.pslot, hr.prog⟩, hr.pok, hr.pbl⟩
    (fun i hi ↦ by
      rw [hb i (by rw [hr.pbytes]; exact hi), hr.pslot i (by rw [hr.pbytes]; exact hi)]) hag

/-- **The writes the entry makes** past `start`'s success: the rate's check, the buffer's,
`cpu::prove`'s result (`proveBytes` of the program). -/
def Run.W (C : Callees (EntryTypes Trace Block)) (c : Ctx) (x : Input) (r : Run) :
    ProverAsm.Model.Shim.Written :=
  entryWrites (fun e : (EntryTypes Trace Block).ExecError ↦ e.pc)
    (fun e : (EntryTypes Trace Block).ExecError ↦ e.fault) x.rho c.buf.toNat c.cap (.ok r.program)
    fun program ↦ proveBytes C x.prog x.input program program.decoded.witness x.rho

/-- The entry's stack: the callees', the frame (the return address excluded). -/
def Ctx.Stack (c : Ctx) (a : BitVec 64) : Prop :=
  InRange (rspOf c.m0 - BitVec.ofNat 64 (frameSize + c.S)) (frameSize + c.S) a

/-- **The entry's end**: the return to the caller, RSP past the return address, the callee-saved
registers and data memory kept, the direction flag clear, `EntryPost`, memory changed only in the
output's words and buffer, the stack, the runtime's memory and memory that was not data memory; or
an allocation failure. -/
def Final [Host] (C : Callees (EntryTypes Trace Block)) (c : Ctx) (x : Input) (st : MachineState) :
    Prop :=
  (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧ SavedOff c.σ₀.own c.m0 st.data ∧
    st.data.df = false ∧ EntryPost C x c.outp c.buf c.cap st.data ∧
    SameOutside c.m0.dmem st.data.dmem (fun a ↦ OutRegion c.outp c.buf c.cap 1 a ∨ c.Stack a ∨
      c.σ₀.own a ∨ Unm c.m0 a)) ∨
    AtAllocFailure st

/-- **`EntryPost` from a run**: the status, the output's words and the buffer's bytes `W`
says. -/
theorem entryPost_of {PR : ProgramRepr} [Kraken.Labels] {C : Callees (EntryTypes Trace Block)}
    {c : Ctx} {x : Input} {r : Run} (hr : RunOk PR c x r) {m : MachineData}
    (hs : status m = (r.W C c x).status)
    (ho : OutputWritten m.dmem c.outp (r.W C c x).length (r.W C c x).faultPc)
    (hb : ∀ bs, (r.W C c x).bytes = some bs → BytesAt m.dmem c.buf bs) :
    EntryPost C x c.outp c.buf c.cap m := by
  obtain ⟨hI, hH, hA, hNB, hNL, hS, hE, hV⟩ := hr.areas
  obtain ⟨q, h, hq⟩ := hr.start
  simp only [Run.hd] at h
  refine ⟨r.A, r.pI, r.pH, r.pA, r.pNB, r.pNL, r.pS, r.pE, r.pV, r.o, fun _ ↦ r.program,
    fun q' hq' ↦ ?_, hr.encodes, hr.mainFrame, hI, hH, hA, hNB, hNL, hS, hE, hV, ?_⟩
  · rw [h] at hq'
    cases hq'
    exact hq
  simp only [h]
  exact ⟨hs, ho, hb⟩

/-- **`EntryPost` from `start`'s failure**: its status, the output's words zero. -/
theorem entryPost_err {C : Callees (EntryTypes Trace Block)} {c : Ctx} {x : Input} {A : Areas}
    {pI pH pA pNB pNL pS pE pV : Nat} {o : List Bool} (he : Encodes x A)
    (hmf : x.adv.mainFrame < 2 ^ 32)
    (hareas : ProverAsm.Model.Shim.AreaOk pI A.instructions.length 8 ∧
      ProverAsm.Model.Shim.AreaOk pH A.hints.length 8 ∧
      ProverAsm.Model.Shim.AreaOk pA A.armSizes.length 8 ∧
      ProverAsm.Model.Shim.AreaOk pNB (nameBytes A.names).length 1 ∧
      ProverAsm.Model.Shim.AreaOk pNL A.names.length 8 ∧
      ProverAsm.Model.Shim.AreaOk pS A.streams.length 8 ∧
      ProverAsm.Model.Shim.AreaOk pE A.entries.length 8 ∧
      ProverAsm.Model.Shim.AreaOk pV A.values.length 8)
    {s : Nat}
    (hs : ProverAsm.Model.Shim.start (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV)
      (ProverAsm.Model.Shim.Contents.ofAreas A) o = .error s)
    {m : MachineData} (hst : status m = s) (ho : OutputWritten m.dmem c.outp 0 0) :
    EntryPost C x c.outp c.buf c.cap m := by
  obtain ⟨hI, hH, hA, hNB, hNL, hS, hE, hV⟩ := hareas
  refine ⟨A, pI, pH, pA, pNB, pNL, pS, pE, pV, o, id, fun q _ ↦ HintPerm.refl q, he, hmf, hI, hH,
    hA, hNB, hNL, hS, hE, hV, ?_⟩
  have hr : startRun (ProverAsm.Model.Shim.Header.ofInput x A pI pH pA pNB pNL pS pE pV)
      (ProverAsm.Model.Shim.Contents.ofAreas A) o = .error s := by
    simp [startRun, StateT.run', hs]
  simp only [hr, entryWrites]
  exact ⟨hst, ho, fun _ h ↦ by cases h⟩

end

end

end ProverX64V3Clmul.Shim
