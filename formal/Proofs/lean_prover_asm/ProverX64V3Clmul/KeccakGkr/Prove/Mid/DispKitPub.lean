module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Away
public import ProverX64V3Clmul.Runtime.Join

/-!
# `Witness::prove`'s inline dispatches: the publication (x86-64)

`prove` inlines three pool dispatches (`map_collect`'s `BitFold`s, `chunks_mut`'s sums,
`fold_reduce`'s accumulators; the seams' segments `702 → 883`, `883 → 1239`, `1239 → 1590`). Each
runs the sequence `ProverX64V3Clmul.Runtime.Publish` lists, with its own registers and frame slots:

1. `IN_TASK` tested clear and set (the head, `DispSite.head`);
2. `TOPOLOGY`'s `Once` word and `num_threads()`; with fewer than two tasks or threads, the inline
   path (`DispSite.inl`);
3. `POOL`'s `Once` word, the dispatch lock, `GLOBAL_PANIC_COUNT`, the poison byte, the job's words
   (`data` the frame's word at region offset `DispSite.data`, the vtable `DispSite.vt`, `n` tasks),
   the counters, `lock inc`, the workers' count;
4. the wake loop (`WakeLoop.wake_loopG`), then `drain(pool)`.

A site gives its numbers (`DispSite`) and, later, its walks with their checks (`DispCode`); this
module turns them into the publication's end: at `drain`'s entry with `DrainPre` (`AtDrain`), at
the trampoline's entry on `[0, n)` (`AtTramp`), or, with no task, at the join's last block with
`IN_TASK` still set (`AtEmpty`). Every slow path of the sequence is infeasible under `DispAt`.

The machine is away from the cuts (`Away`) throughout; the dispatch writes `IN_TASK` and the pool's
memory (the outer memory, `Out`), the frame's slots and the callees' stacks.

`DispKitJoin` takes the machine from `drain`'s or the trampoline's return through the join to the
end of the dispatch (`AtDone`).
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Mle.FillTab (Disp DispAt)
open ProverX64V3Clmul.Runtime (JoinAt)
open ProverAsm.Statement.TranscriptTier (Region)

@[expose] public section

/-! ## A site -/

/-- **A value the dispatch leaves in a register or a frame slot**, in terms of the head's machine
data `d0`: `IN_TASK`'s address, the dispatch lock's address (`p + 536`), `0`, a register kept from
the head, the head's frame word at a region offset, an address in the frame. -/
inductive DVal where
  | it
  | lock
  | zero
  | kept (r : Reg64)
  | word (o : Nat)
  | lea (o : Nat)
  deriving DecidableEq, Repr

/-- **A dispatch site's numbers**: directive indices of `WitnessProve.code` (`k`-relative), the
job's labels, and where the site keeps what the join reads back.

- `head`: the `IN_TASK` test (`cmpb $0, …`); `itS` its address in the head's state
  (`headS`: region `1` the `IN_TASK` byte, so `itS` is `RAX` plus `IN_TASK@DTPOFF` after
  `__tls_get_addr`, or a register, or a frame word);
- `nS`: the task count in the head's state (a register or a frame word);
- `inl`: the inline path's head (`testq n; je …`);
- `back`: the directive `drain`'s call returns to;
- `tback`: the directive the trampoline's call returns to;
- `clear`: the block that clears `IN_TASK` (`.LBB220_156`, …), which the join, the inline path
  and the empty path reach;
- `done`: the directive after the clear;
- `data`: the job's environment word, region `0`'s offset (code offset `+ 16`);
- `vt`, `tramp`: the closure's vtable and the trampoline. -/
structure DispSite where
  head : Nat
  inl : Nat
  back : Nat
  tback : Nat
  clear : Nat
  done : Nat
  itS : Sym
  nS : Sym
  data : Nat
  vt : Label
  tramp : Label
  /-- The frame slots the publication writes and the join reads back: region `0`'s offset, width,
  value. -/
  slots : List (Nat × Nat × DVal)
  /-- The registers at `drain`'s and the trampoline's entries the site needs after the call
  (callee-saved). -/
  callRegs : List (Reg64 × DVal)
  /-- The registers at the dispatch's end. -/
  outRegs : List (Reg64 × DVal)

namespace DVal

variable [Kraken.Labels]

/-- The value, from the head's data `d0`. -/
def eval (v : DVal) (c : Call) (d0 : MachineData) : BitVec 64 :=
  match v with
  | .it => c.X.it
  | .lock => c.X.p + BitVec.ofNat 64 poolDispatchLock
  | .zero => 0#64
  | .kept r => reg d0 r
  | .word o => BitVec.ofNat 64 (wordOf d0.dmem (c.base + BitVec.ofNat 64 o) 8)
  | .lea o => c.base + BitVec.ofNat 64 o

end DVal

namespace DispSite

variable [Kraken.Labels]

/-- The head's regions: the frame (`2016` bytes from `c.base`, RSP at its offset `16`), the
`IN_TASK` byte, `TOPOLOGY`'s `20` bytes and `POOL`'s `12` (read-only). -/
def headRegions (c : Call) : List (BitVec 64 × Nat) :=
  [(c.base, 2016), (c.X.it, 1), (addrOf topologyLabel, topoBytes),
    (addrOf poolLabel, poolStaticBytes)]

/-- The head's symbolic state: `headRegions`, RSP region `0`'s `16`, `itS` region `1`. -/
def headS (K : DispSite) : SState :=
  initRo [2, 3] [2016, 1, topoBytes, poolStaticBytes] [(.rsp, .ptr 0 16)]
    [(topologyLabel, 2), (poolLabel, 3)] [] [(K.itS, 1, 0)]

/-- The head's environment over a machine's data. -/
def headEnv (c : Call) (d : MachineData) : Env :=
  { Env.ofMachine d (headRegions c) with roRegions := [2, 3] }

/-- The job's environment: the frame's word at region offset `data`. -/
def e (K : DispSite) (c : Call) : BitVec 64 := c.base + BitVec.ofNat 64 K.data

/-- **The job** of `n` tasks. -/
def job (K : DispSite) (c : Call) (n : Nat) : Job :=
  ⟨K.e c, addrOf K.vt, n, Kraken.label! K.tramp⟩

end DispSite

/-! ## The site's code -/

/-- **A site's walks**, with the checks the kit's proofs read: `cuts` the walks stop at (the
slow paths' blocks among them). The walk fields are added with the kit's proofs. -/
structure DispCode (code : List Directive) (K : DispSite) where
  jt : List (Nat × Nat)
  cuts : List Nat

/-! ## The publication's ends

The machine leaves the cuts at the head, its data `d0` with `Away` there. Until the join clears
`IN_TASK`, `RunAt` does not hold (its `DispAt` states `IN_TASK` clear); `PubKeep` says what memory
did since `d0`. -/

section
variable [Host]

/-- **At the head** (`K.head`), `n` tasks: RSP region `0`'s `16`, `itS` `IN_TASK`'s address and
`nS` the count `n`, away from the cuts since `A` at `st0` with the run's blocks `bl`, the lines
`lines`, the runtime at `σc` (`Away`: the direction flag clear). -/
structure AtHead (K : DispSite) (k : Nat) (c : Call) (A : Cut2)
    (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64) (st0 : MachineState)
    (W : BitVec 64 → Prop) (lines : Nat → BitVec 64 × Nat) (bl : List Region) (σc : RtState)
    (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + K.head)
  rsp : rspOf st.data = c.base + 16#64
  it : K.itS.eval (DispSite.headEnv c st.data) = c.X.it
  cnt : K.nS.eval (DispSite.headEnv c st.data) = BitVec.ofNat 64 n
  nLt : n < 2 ^ 64
  away : Away k c A P g st0 W lines bl σc st.data

/-- **The bytes a dispatch itself writes** from the head's `d0`: `IN_TASK`, the frame's lowest
`16` bytes (the calls' return slot), the site's slots, the pool's memory (with two threads) and the
callees' stack below the frame. -/
def DispW [Kraken.Labels] (K : DispSite) (c : Call) (d0 : MachineData) (q : BitVec 64) : Prop :=
  q = c.X.it ∨ InRange c.base 16 q ∨ (∃ s ∈ K.slots, InRange (c.base + BitVec.ofNat 64 s.1) s.2.1 q) ∨
    (2 ≤ c.X.T ∧ PoolMem c.X.p c.X.wp c.X.T d0.dmem q) ∨ InRange c.lo (c.S - 8) q

/-- **What the publication did to memory** from the head's `d0` to `d`: data memory kept; changed
only at `IN_TASK`, the frame's bytes, the pool's memory (`PoolMem`, with two threads) and the
callees' stack below the frame; the frame but `DispW` kept; `IN_TASK` set; the frame's slots
`K.slots`. -/
structure PubKeep (K : DispSite) (c : Call) (d0 : MachineData) (d : DataMem) : Prop where
  kept : Kept d0.dmem d
  same : SameOutside d0.dmem d (fun q ↦ q = c.X.it ∨ InRange c.base 2016 q ∨
    (2 ≤ c.X.T ∧ PoolMem c.X.p c.X.wp c.X.T d0.dmem q) ∨ InRange c.lo (c.S - 8) q)
  it : d.get? c.X.it = some 1
  frame : ∀ q, ¬ DispW K c d0 q → InRange c.base 2016 q → d.get? q = d0.dmem.get? q
  slots : ∀ s ∈ K.slots, WordAt d (c.base + BitVec.ofNat 64 s.1) s.2.1 (s.2.2.eval c d0).toNat

/-- **At `drain`'s entry**, from the head's `d0`, `n` tasks, `Sd` bytes of stack for the claims:
the return address `K.back`; `DrainPre` of the job from the counter `0`; the `Pool` as `JoinAt`
states it at `drain`'s return, its bytes but at the publication's offsets (`PubOff`) the head's;
`PubKeep`; `K.callRegs`. -/
structure AtDrain (K : DispSite) (k : Nat) (c : Call) (n Sd : Nat) (d0 : MachineData)
    (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! drainLabel
  rsp : rspOf st.data = c.base + 8#64
  ret : WordAt st.data.dmem (c.base + 8#64) 8 (Host.addrOf (k + K.back)).toBitVec.toNat
  T2 : 2 ≤ c.X.T
  pre : DrainPre Sd c.X.T (K.job c n) c.X.cell 0 c.X.w0 st.data
  rdi : reg st.data .rdi = c.X.p
  join : JoinAt c.X.p st.data.dmem
  pool : ∀ i < poolBytes, ¬ ProverX64V3Clmul.Runtime.PubOff i →
    st.data.dmem.get? (c.X.p + BitVec.ofNat 64 i) = d0.dmem.get? (c.X.p + BitVec.ofNat 64 i)
  keep : PubKeep K c d0 st.data.dmem
  regs : ∀ r ∈ K.callRegs, reg st.data r.1 = r.2.eval c d0

/-- **At the trampoline's entry** on `[0, n)`, `0 < n`, as worker `w0`: the return address
`K.tback`; `e`, `0`, `n` in RDI, RSI, RDX; RSP `8` modulo `16`; `PubKeep` with the pool's memory
the head's; `K.callRegs`. -/
structure AtTramp (K : DispSite) (k : Nat) (c : Call) (n : Nat) (d0 : MachineData)
    (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! K.tramp
  rsp : rspOf st.data = c.base + 8#64
  ret : WordAt st.data.dmem (c.base + 8#64) 8 (Host.addrOf (k + K.tback)).toBitVec.toNat
  rdi : reg st.data .rdi = K.e c
  rsi : reg st.data .rsi = 0#64
  rdx : reg st.data .rdx = BitVec.ofNat 64 n
  pos : 0 < n
  df : st.data.df = false
  keep : PubKeep K c d0 st.data.dmem
  pool : ∀ q, 2 ≤ c.X.T → PoolMem c.X.p c.X.wp c.X.T d0.dmem q →
    st.data.dmem.get? q = d0.dmem.get? q
  regs : ∀ r ∈ K.callRegs, reg st.data r.1 = r.2.eval c d0

/-- **At the inline path's head** (`K.inl`, fewer than two tasks or threads): RSP region `0`'s
`16`, the direction flag clear, `PubKeep` with the pool's memory the head's, `nS` still the count,
`K.callRegs`. A site whose inline path is not a trampoline's call (`fold_reduce`'s) goes on from
here itself. -/
structure AtInl (K : DispSite) (k : Nat) (c : Call) (n : Nat) (d0 : MachineData)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + K.inl)
  rsp : rspOf st.data = c.base + 16#64
  df : st.data.df = false
  keep : PubKeep K c d0 st.data.dmem
  pool : ∀ q, 2 ≤ c.X.T → PoolMem c.X.p c.X.wp c.X.T d0.dmem q →
    st.data.dmem.get? q = d0.dmem.get? q
  regs : ∀ r ∈ K.callRegs, reg st.data r.1 = r.2.eval c d0

/-- **No task**: at `K.clear`, RSP region `0`'s `16`, the direction flag clear, `PubKeep` with the
pool's memory the head's, `K.outRegs`. -/
structure AtEmpty (K : DispSite) (k : Nat) (c : Call) (d0 : MachineData) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + K.clear)
  rsp : rspOf st.data = c.base + 16#64
  df : st.data.df = false
  keep : PubKeep K c d0 st.data.dmem
  pool : ∀ q, 2 ≤ c.X.T → PoolMem c.X.p c.X.wp c.X.T d0.dmem q →
    st.data.dmem.get? q = d0.dmem.get? q
  regs : ∀ r ∈ K.outRegs, reg st.data r.1 = r.2.eval c d0

/-- **The publication** (the kit's theorem `pub_spec` proves it): from the head, the machine reaches `drain`'s entry (two threads, two
tasks) or the inline path's head (fewer). `Sd`: the claims'
stack below `drain`'s frame, within the call's. -/
def PubSpec {code : List Directive} {K : DispSite} (_D : DispCode code K) (k : Nat) (c : Call)
    (n Sd Sw : Nat) : Prop :=
  Placed code k → Entry c → Sd + drainFrame + 8 ≤ c.S → Sw + 8 ≤ c.S → FutexWakeSpec Sw →
  ∀ (A : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64)
    (st0 : MachineState) (W : BitVec 64 → Prop) (lines : Nat → BitVec 64 × Nat) (bl : List Region)
    (σc : RtState) (st : MachineState), AtHead K k c A P g st0 W lines bl σc n st →
    Eventually (step1 Host.exe) (fun st' ↦ AtDrain K k c n Sd st.data st' ∨
      AtInl K k c n st.data st') st

end

