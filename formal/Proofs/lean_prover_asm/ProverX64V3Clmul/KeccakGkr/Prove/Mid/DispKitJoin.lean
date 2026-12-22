module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.DispKitPub

/-!
# `Witness::prove`'s inline dispatches: the join and the inline path (x86-64)

After the publication (`DispKitPub`) the dispatch calls `drain(pool)` or, with fewer than two tasks
or threads, the trampoline on `[0, n)`; then (`ProverX64V3Clmul.Runtime.Join`) the pool path closes
`entry`, waits for `exited`, takes and releases the panic lock and the dispatch lock, finds no
payload, and both paths clear `IN_TASK` (`DispSite.clear`) and go on at `DispSite.done`.

A site states each call's contract with the same shape (`DispPost`): the callee-saved registers
kept, the direction flag clear, the runtime stepped (`RtStep`), memory changed only on the callee's
stack, in `X` (`drain`'s counter), in the output's bytes `Bf` and in the memory the runtime may
change (`RtMem`), and the site's own facts `Val` of the result.

`disp_spec`: from the head (`AtHead`), under both contracts, the machine reaches a stop entry or
the dispatch's end (`AtDone`): `IN_TASK` clear, the pool between two dispatches, the output's bytes
those the call left, `K.outRegs`, and away from the cuts again with the runtime and the lines the
call left (`Away`), the call's new blocks among the run's.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region)

@[expose] public section

/-- **A dispatch call's postcondition** from `m` to `m'`, `S` bytes of stack, `X` bytes the callee
writes besides, `Bf` the output's bytes, `Val` the site's facts of the result (from the runtime
`σ` and the lines `lines` at the call, to the `σ'` and `lines'` it leaves). -/
def DispPost [Kraken.Labels] (S : Nat) (X Bf : BitVec 64 → Prop) (rt : Runtime) (σ : RtState)
    (T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (lines : Nat → BitVec 64 × Nat)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (m m' : MachineData) : Prop :=
  Saved m m' ∧ m'.df = false ∧
    ∃ (σ' : RtState) (lines' : Nat → BitVec 64 × Nat),
      RtStep rt T tbs off σ lines σ' lines' m m' ∧
      SameOutside m.dmem m'.dmem (fun q ↦ scratch m S q ∨ X q ∨ Bf q ∨ RtMem σ T lines m.dmem q) ∧
      Val σ lines σ' lines' m m'

/-- **New blocks of the run** from the head's `d0` (runtime `σc`, lines `lines`) to the runtime
`σ'` with the lines `lines'`: live there; their bytes the runtime's, unmapped or a line's at the
head, none of a new line's (as `RunAt.dispatch` takes them). -/
def NewBlocks [Kraken.Labels] (c : Call) (σc : RtState) (lines : Nat → BitVec 64 × Nat)
    (d0 : MachineData) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (nb : List Region) :
    Prop :=
  ∀ b ∈ nb, b ∈ σ'.live ∧ ∀ p, InRange b.1 b.2 p →
    (σc.own p ∨ (d0.dmem.get? p).isNone ∨
      ∃ i < c.X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 p) ∧
      ∀ i < c.X.T, ¬ InRange (lineBlock (lines' i)).1 (lineBlock (lines' i)).2 p

section
variable [Host]

/-- **The dispatch's end** (`K.done`), from the head's data `d0`, with the runtime `σ'` and lines
`lines'` the call left: RSP region `0`'s `16`, the direction flag clear, `K.outRegs`; the call's
states `m`, `m'` with the site's facts `Val`, memory since the call's return changed only in
`DispW`; memory since the head changed only in `DispW`, the output's bytes `Bf` and the memory the
runtime could change at the head (`RtMem`); away from the cuts since
`A` at `st0` with the frame's bytes written, for any new blocks of the run. -/
structure AtDone (K : DispSite) (k : Nat) (c : Call) (A : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st0 : MachineState)
    (W : BitVec 64 → Prop) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (σc : RtState)
    (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (d0 : MachineData) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + K.done)
  rsp : rspOf st.data = c.base + 16#64
  df : st.data.df = false
  regs : ∀ r ∈ K.outRegs, reg st.data r.1 = r.2.eval c d0
  val : ∃ m m', Val σc lines σ' lines' m m' ∧
    ∀ q, ¬ DispW K c d0 q → st.data.dmem.get? q = m'.dmem.get? q
  same : Kept d0.dmem st.data.dmem ∧ SameOutside d0.dmem st.data.dmem (fun q ↦ DispW K c d0 q ∨
    Bf q ∨ RtMem σc c.X.T lines d0.dmem q)
  away : ∀ nb, NewBlocks c σc lines d0 σ' lines' nb →
    Away k c A P g st0 (fun q ↦ W q ∨ InRange c.base 2008 q) lines' (nb ++ bl) σ' st.data

/-- **A dispatch** (the kit's theorem `disp_spec` proves it): from the head, under `drain`'s contract on the published job (`Sd` bytes of
stack for the claims, the site's precondition `PreD` from `AtDrain`) and the trampoline's (`Si`
bytes, `PreI` from `AtTramp`), each in `DispPost`'s shape with the output's bytes `Bf` (bytes of
the run's blocks, `bl`) and the site's facts `Val`, the machine reaches a stop entry or the
dispatch's end. With no task the call does not run: `Val` must then hold of the head's memory
(`hempty`). -/
def DispSpec {code : List Directive} {K : DispSite} (_D : DispCode code K) (k : Nat) (c : Call)
    (n Sd Si Sw : Nat) (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (PreD PreI : RtState → (Nat → BitVec 64 × Nat) → MachineData → Prop) : Prop :=
  Placed code k → Entry c → Sd + drainFrame + 8 ≤ c.S → Si + 8 ≤ c.S → Sw + 8 ≤ c.S →
  FutexWakeSpec Sw →
  ∀ (A : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64)
    (st0 : MachineState) (W : BitVec 64 → Prop) (lines : Nat → BitVec 64 × Nat) (bl : List Region)
    (σc : RtState) (st : MachineState),
    (∀ q, Bf q → ∃ b ∈ bl, InRange b.1 b.2 q) →
    SpecOrStop (Kraken.label! drainLabel)
      (fun m ↦ DrainPre Sd c.X.T (K.job c n) c.X.cell 0 c.X.w0 m ∧ PreD σc lines m)
      (fun m m' ↦ DispPost (Sd + drainFrame) (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8)
        Bf c.rt σc c.X.T c.X.tbs c.X.off lines Val m m') →
    (∀ st', AtDrain K k c n Sd st.data st' → PreD σc lines st'.data) →
    SpecOrStop (Kraken.label! K.tramp)
      (fun m ↦ reg m .rdi = K.e c ∧ reg m .rsi = 0#64 ∧ reg m .rdx = BitVec.ofNat 64 n ∧
        0 < n ∧ StackOk m Si ∧ (rspOf m).toNat % 16 = 8 ∧ m.df = false ∧
        WordAt m.dmem c.X.cell 8 c.X.w0 ∧ c.X.w0 < c.X.T ∧ PreI σc lines m)
      (DispPost Si (fun _ ↦ False) Bf c.rt σc c.X.T c.X.tbs c.X.off lines Val) →
    (∀ st', AtTramp K k c n st.data st' → PreI σc lines st'.data) →
    (n = 0 → Val σc lines σc lines st.data st.data) →
    AtHead K k c A P g st0 W lines bl σc n st →
    Eventually (step1 Host.exe) (fun st' ↦ AtStop st' ∨
      ∃ σ' lines', AtDone K k c A P g st0 W lines bl σc Bf Val st.data σ' lines' st') st

end

end

end ProverX64V3Clmul.KeccakGkr.Prove
