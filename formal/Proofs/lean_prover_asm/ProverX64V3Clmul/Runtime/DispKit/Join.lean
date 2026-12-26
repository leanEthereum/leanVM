module

public import ProverX64V3Clmul.Runtime.DispKit.Pub

/-!
# Inline pool dispatches: the calls' contracts and the dispatch's end (x86-64)

After the publication (`DispKit.Pub`) the dispatch calls `drain(pool)` or, with fewer than two
tasks or threads, the trampoline on `[0, n)`; then (`ProverX64V3Clmul.Runtime.Join`) the pool path
closes `entry`, waits for `exited`, takes and releases the panic lock and the dispatch lock, finds
no payload, and both paths clear `IN_TASK` (`DispSite.clear`) and go on at `DispSite.done`.

A site states each call's contract with the same shape (`DispPost`): the callee-saved registers
kept, the direction flag clear, the runtime stepped (`RtStep`), memory changed only on the callee's
stack, in `X` (`drain`'s counter), in the output's bytes `Bf` and in the memory the runtime may
change (`RtMem`), and the site's own facts `Val` of the result.

At the dispatch's end (`AtDoneK`) the kit gives what the dispatch did in three steps (`DispEff`):
the publication from the head's data `d0` to the call's entry `m` (writing only `PubSet`), the call
`m → m'` (the runtime stepped, writing only its stack, the pool's bytes, `Bf` and `RtMem`), and the
join `m' → d` (writing only `PubSet`), with the pool between two dispatches and `IN_TASK` clear at
the end. A site turns it into its own invariant (`KeccakGkr.Prove`'s `RunAt`, through
`RunAt.of_disp`).
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime

@[expose] public section

/-- **A dispatch call's postcondition** from `m` to `m'`, `S` bytes of stack, `X` bytes the callee
writes besides, `Bf` the output's bytes, `Val` the site's facts of the result (from the runtime
`σ` and the lines `lines` at the call, to the `σ'` and `lines'` it leaves). -/
def DispPost [Kraken.Labels] (S : Nat) (X Bf : BitVec 64 → Prop) (rt : Runtime) (σ : RtState)
    (T : Nat) (tbs : Nat → BitVec 64) (off : Nat) (lines : Nat → BitVec 64 × Nat)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (m m' : MachineData) : Prop :=
  SavedOff (RtMem σ T lines m.dmem) m m' ∧ m'.df = false ∧
    ∃ (σ' : RtState) (lines' : Nat → BitVec 64 × Nat),
      RtStep rt T tbs off σ lines σ' lines' m m' ∧
      SameOutside m.dmem m'.dmem (fun q ↦ scratch m S q ∨ X q ∨ Bf q ∨ RtMem σ T lines m.dmem q) ∧
      Val σ lines σ' lines' m m'

/-- The bytes `PubKeep` lets change, from the head's `d0`: `IN_TASK`, the frame, the pool's memory
(with two threads) and the callees' stack. -/
def PubSet [Kraken.Labels] (K : DispSite) (c : DispCtx) (d0 : MachineData) (q : BitVec 64) : Prop :=
  q = c.X.it ∨ InRange c.base K.fsz q ∨ (2 ≤ c.X.T ∧ PoolMem c.X.p c.X.wp c.X.T d0.dmem q) ∨
    InRange c.lo (c.S - 8) q

/-- **What a dispatch did**, from the head's data `d0` (the runtime at `σc`, the lines `lines`) to
`d`, through the call's entry `m` and its return `m'`, the call leaving the runtime at `σ'` and the
lines `lines'`:

- the publication `d0 → m`: memory kept, changed only in `PubSet`, the frame off `DispW` kept;
- the call `m → m'`: the runtime stepped (`RtStep`), memory kept, changed only in the frame's lowest
  `16` bytes, the callees' stack, the `Pool` (with two threads), the output's bytes `Bf` and the
  memory the runtime could change (`RtMem`);
- the join `m' → d`: memory kept, changed only in `PubSet`, the frame off `DispW` kept;
- at `d` the pool between two dispatches (with two threads), `Pool::entry` closed, `IN_TASK` clear, the workers'
  array the head's. -/
structure DispEff [Kraken.Labels] (K : DispSite) (c : DispCtx) (σc : RtState)
    (lines : Nat → BitVec 64 × Nat) (Bf : BitVec 64 → Prop) (d0 : MachineData) (σ' : RtState)
    (lines' : Nat → BitVec 64 × Nat) (m m' d : MachineData) : Prop where
  k1 : Kept d0.dmem m.dmem
  s1 : SameOutside d0.dmem m.dmem (PubSet K c d0)
  f1 : ∀ q, ¬ DispW K c d0 q → InRange c.base K.fsz q → m.dmem.get? q = d0.dmem.get? q
  step : RtStep c.rt c.X.T c.X.tbs c.X.off σc lines σ' lines' m m'
  k2 : KeptOff (RtMem σc c.X.T lines m.dmem) m.dmem m'.dmem
  s2 : SameOutside m.dmem m'.dmem (fun q ↦ InRange c.base 16 q ∨ InRange c.lo (c.S - 8) q ∨
    (2 ≤ c.X.T ∧ InRange c.X.p poolBytes q) ∨ Bf q ∨ RtMem σc c.X.T lines m.dmem q)
  k3 : Kept m'.dmem d.dmem
  s3 : SameOutside m'.dmem d.dmem (PubSet K c d0)
  f3 : ∀ q, ¬ DispW K c d0 q → InRange c.base K.fsz q → d.dmem.get? q = m'.dmem.get? q
  pool : 2 ≤ c.X.T → PoolAt c.X.p c.X.wp c.X.T d.dmem ∧ ∃ v, entryClosed ≤ v ∧ WordAt d.dmem (c.X.p + BitVec.ofNat 64 poolEntry) 8 v
  it : d.dmem.get? c.X.it = some 0
  arr : 2 ≤ c.X.T → ∀ q, InRange c.X.wp (workerBytes * c.X.T) q → d.dmem.get? q = d0.dmem.get? q

section
variable [Host]

/-- **The dispatch's end** (`K.done`), from the head's data `d0`, with the runtime `σ'` and lines
`lines'` the call left: RSP region `0`'s `16`, the direction flag clear, `K.outRegs`, the head's
slots; memory since the head changed only in `DispW`, the output's bytes `Bf` and the memory the
runtime could change at the head (`RtMem`); what the dispatch did (`DispEff`) through a call `m → m'`
of which the site's facts `Val` hold, memory since the call's return changed only in `DispW`. -/
structure AtDoneK (K : DispSite) (k : Nat) (c : DispCtx) (σc : RtState)
    (lines : Nat → BitVec 64 × Nat) (Bf : BitVec 64 → Prop)
    (Val : RtState → (Nat → BitVec 64 × Nat) → RtState → (Nat → BitVec 64 × Nat) →
      MachineData → MachineData → Prop)
    (d0 : MachineData) (σ' : RtState) (lines' : Nat → BitVec 64 × Nat) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + K.done)
  rsp : rspOf st.data = c.base + 16#64
  df : st.data.df = false
  regs : ∀ r ∈ K.outRegs, reg st.data r.1 = r.2.eval c d0
  slots : ∀ s ∈ K.hslots, WordAt st.data.dmem (c.base + BitVec.ofNat 64 s.1) s.2.1 (s.2.2.eval c d0).toNat
  same : KeptOff (RtMem σc c.X.T lines d0.dmem) d0.dmem st.data.dmem ∧ SameOutside d0.dmem st.data.dmem (fun q ↦ DispW K c d0 q ∨
    Bf q ∨ RtMem σc c.X.T lines d0.dmem q)
  eff : ∃ m m', Val σc lines σ' lines' m m' ∧
    (∀ q, ¬ DispW K c d0 q → st.data.dmem.get? q = m'.dmem.get? q) ∧
    DispEff K c σc lines Bf d0 σ' lines' m m' st.data

end

end

end ProverX64V3Clmul.DispKit
