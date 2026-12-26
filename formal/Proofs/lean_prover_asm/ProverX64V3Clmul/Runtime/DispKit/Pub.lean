module

public import ProverX64V3Clmul.Runtime.Join
public import ProverX64V3Clmul.Runtime.WakeLoop

/-!
# Inline pool dispatches: the site, its context and the publication (x86-64)

Code that calls `parallel::for_each_chunk` (or `map_collect`, `find_first`) has the dispatch
inlined: from `__tls_get_addr`'s return it runs the sequence `ProverX64V3Clmul.Runtime.Publish`
lists, with its own registers and frame slots:

1. `IN_TASK` tested clear and set (the head, `DispSite.head`);
2. `TOPOLOGY`'s `Once` word and `num_threads()`; with fewer than two tasks or threads, the inline
   path (`DispSite.inl`);
3. `POOL`'s `Once` word, the dispatch lock, `GLOBAL_PANIC_COUNT`, the poison byte, the job's words
   (`data` the frame's word at region offset `DispSite.data`, the vtable `DispSite.vt`, `n` tasks),
   the counters, `lock inc`, the workers' count;
4. the wake loop (`WakeLoop.wake_loopG`), then `drain(pool)`.

A site gives its numbers (`DispSite`: directives, the frame's size `fsz`, the slots, the job's
labels) and its walks with their checks (`DispCode`, `InlCode` in `DispKit.Spec`). A call of the
code gives the context (`DispCtx`: the runtime, the pool's parameters `DispPool`, the frame's base
and the callees' stack below it) and, at the head, the context's facts (`HeadInv`: the frame and the
stack below it data memory, off the dispatch's shared bytes and the runtime's; the pool's and the
thread's statics as `PubPre`/`PoolPre` state them; the vtable). The kit turns them into the
publication's ends: at `drain`'s entry with `DrainPre` (`AtDrain`), at the trampoline's entry on
`[0, n)` (`AtTramp`), or at the inline path's head (`AtInl`). Every slow path of the sequence is
infeasible under `HeadInv`.

The frame is region `0` of the walks: `fsz` bytes from `base`, RSP at its offset `16` at the head,
so a call pushes its return address at `base + 8`; the callees' stack is the `S - 8` bytes below
`base` (from `lo`). The dispatch writes `IN_TASK` and the pool's memory, the frame's slots and the
callees' stack.

`DispKit.Join` takes the machine from `drain`'s or the trampoline's return through the join to the
end of the dispatch (`AtDoneK`).
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (JoinAt PubPre PubBytes)

@[expose] public section

/-! ## A call's context -/

/-- **The dispatch's parameters**: `T` threads, the pool at `p` with its workers at `wp`, the
dispatching thread's `IN_TASK` at `it`, `WORKER_ID` at `cell` holding `w0`, the workers' blocks of
thread-local storage `tbs` and `SCRATCH`'s `@DTPOFF` `off`. -/
structure DispPool where
  T : Nat
  p : BitVec 64
  wp : BitVec 64
  it : BitVec 64
  cell : BitVec 64
  w0 : Nat
  tbs : Nat → BitVec 64
  off : Nat

namespace DispPool

variable [Kraken.Labels]

/-- **The bytes the dispatch may write**: with `T ≥ 2` the pool's memory, `IN_TASK`, and the
workers' scratch lines. -/
def W (X : DispPool) (lines : Nat → BitVec 64 × Nat) (d : DataMem) (q : BitVec 64) : Prop :=
  (2 ≤ X.T ∧ PoolMem X.p X.wp X.T d q) ∨ InRange X.it 1 q ∨
    ∃ i < X.T, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q

/-- **The dispatch's shared bytes**: what it writes (`W`), the statics, `IN_TASK`, `WORKER_ID`. -/
def Shared (X : DispPool) (lines : Nat → BitVec 64 × Nat) (d : DataMem) (q : BitVec 64) : Prop :=
  X.W lines d q ∨ PubBytes X.it X.cell q

/-- **The dispatch's shared bytes but the scratches' lines.** -/
def Fixed (X : DispPool) (d : DataMem) (q : BitVec 64) : Prop :=
  (2 ≤ X.T ∧ PoolMem X.p X.wp X.T d q) ∨ InRange X.it 1 q ∨ PubBytes X.it X.cell q

/-- A fixed byte is a shared one. -/
theorem shared_of_fixed {X : DispPool} {lines : Nat → BitVec 64 × Nat} {d : DataMem} {q : BitVec 64}
    (h : X.Fixed d q) : X.Shared lines d q := by
  rcases h with h | h | h
  · exact .inl (.inl h)
  · exact .inl (.inr (.inl h))
  · exact .inr h

end DispPool

/-- **A dispatch's context**: the runtime `rt`, the pool's parameters `X`, the frame's base `base`
(region `0` of the walks, RSP `base + 16` at the head), the callees' stack's lowest byte `lo` and
its size `S` (the `S - 8` bytes from `lo` up to `base`, then the frame's lowest `16` bytes). -/
structure DispCtx where
  rt : Runtime
  X : DispPool
  base : BitVec 64
  lo : BitVec 64
  S : Nat

/-! ## A site -/

/-- **A value the dispatch leaves in a register or a frame slot**, in terms of the head's machine
data `d0`: `IN_TASK`'s address, the dispatch lock's address (`p + 536`), `0`, a register kept from
the head, the head's frame word at a region offset, an address in the frame, a register kept from
the head plus the head's frame word at a region offset, a symbolic value over the head's frame
words (`sym`, its value in `DVal.env`; a walk names it when it computes that very value from frame
words it still holds, `frameSym`). -/
inductive DVal where
  | it
  | lock
  | zero
  | kept (r : Reg64)
  | word (o : Nat)
  | lea (o : Nat)
  | addW (r : Reg64) (o : Nat)
  | sym (s : Sym)
  | lit (v : Nat)
  deriving DecidableEq, Repr

/-- **A dispatch site's numbers**: directive indices of the code (`k`-relative), the frame's size,
the job's labels, and where the site keeps what the join reads back.

- `head`: the `IN_TASK` test (`cmpb $0, …`); `itS` its address in the head's state
  (`headS`: region `1` the `IN_TASK` byte, so `itS` is `RAX` plus `IN_TASK@DTPOFF` after
  `__tls_get_addr`, or a register, or a frame word);
- `nS`: the task count in the head's state (a register or a frame word);
- `inl`: the inline path's head (`testq n; je …`);
- `back`: the directive `drain`'s call returns to;
- `tback`: the directive the trampoline's call returns to;
- `clear`: the block that clears `IN_TASK`, which the join, the inline path and the empty path
  reach;
- `done`: the directive after the clear;
- `fsz`: the frame's bytes from `base` (RSP its `16` at the head) up to the return address with it;
- `data`: the job's environment word, region `0`'s offset;
- `vt`, `tramp`: the closure's vtable and the trampoline. -/
structure DispSite where
  head : Nat
  inl : Nat
  back : Nat
  tback : Nat
  clear : Nat
  done : Nat
  fsz : Nat
  itS : Sym
  nS : Sym
  data : Nat
  vt : Label
  tramp : Label
  /-- The frame slots the publication writes and the join reads back: region `0`'s offset, width,
  value. -/
  slots : List (Nat × Nat × DVal)
  /-- The slots among `slots` the head writes before the inline path and the pool part. -/
  hslots : List (Nat × Nat × DVal)
  /-- The registers at `drain`'s and the trampoline's entries the site needs after the call
  (callee-saved). -/
  callRegs : List (Reg64 × DVal)
  /-- The registers at the dispatch's end. -/
  outRegs : List (Reg64 × DVal)
  /-- The registers the site's head cut states, in terms of the head's data (`AtHeadK.regs`), so
  that `outRegs` may name a value both paths leave (a frame word one path reloads). -/
  headRegs : List (Reg64 × DVal)
  /-- The frame word (region `0`'s offset) that holds `IN_TASK`'s address at the join: one of the
  head's slots, one of the slots the lock's walk writes (the inline path then holds the address in
  registers only), or a word the head's cut holds (`AtHeadK.itW`). Unused when `itRegs` is not
  empty. -/
  itO : Nat
  /-- The registers that hold `IN_TASK`'s address from the head through the join when no frame word
  does: `callRegs` with `.it`, kept across `drain` (`itOk`). Empty: the frame word at `itO` holds
  it at the join. -/
  itRegs : List Reg64 := []
  /-- The task count at the walks' starts (the inline path's head, `POOL`'s test): a register the
  head's walk names with `nS` (`rs`, when the head computes the count), or `nS`'s frame word. -/
  nC : Sym := nS
  /-- The inline path's test, true with no task (`.L…` to the clear): by default `nC` zero, else
  one the site relates to the count (`AtHeadK.zt`), reading the registers `zR`. -/
  cI : SBool := .cmp .eq .W64 (.bin .and .W64 nC nC) (.lit 0)
  /-- The registers the inline path's test reads, with their values in the head's state (among
  the head's walk's `rs`). -/
  zR : List (Reg64 × Sym) := []
  /-- The register that holds the job's environment (`e`, region `0`'s `data`) at `POOL`'s test,
  set before the head: the lock's walk writes the job's word from it (`lockGood`), and the head's
  leaf to `POOL`'s test names its value (`dataROk`). None: the lock's walk computes the address
  (`.ptr 0 data`). -/
  dataR : Option Reg64 := none
  /-- The registers that hold the dispatch lock's address (`DVal.lock`) from the lock's walk
  through the locks' release, which takes the lock through them (`unS`): the lock's walk sets them
  (`lockGood`), and the wake loop, `drain`'s call and the join keep them (each among `kr`, so
  callee-saved, with `(r, .lock)` among `callRegs`: `DispCode.okLR`). Empty: the release reads the
  lock's address from a frame word or computes it (`DispCode.lk`). -/
  lockRegs : List Reg64 := []
  /-- The site's own test of fewer than two tasks, when the head's walk tests a value other than
  the count `nS` (another register, or the count before a rounding that may wrap): its value at the
  head is the site's to state (`AtHeadK.nt`), and the head's walk branches on it (`HeadCode.okNt`).
  None: the head's walk tests the count itself (`HeadCode.cN_eval`). -/
  nt : Option SBool := none

/-- `x` is one of the registers `l`. -/
def regIn (l : List Reg64) (x : Reg64) : Bool := l.any fun y ↦ decide (y = x)

theorem regIn_iff {l : List Reg64} {x : Reg64} : regIn l x = true ↔ x ∈ l := by
  unfold regIn
  rw [List.any_eq_true]
  exact ⟨fun ⟨y, hy, h⟩ ↦ of_decide_eq_true h ▸ hy, fun h ↦ ⟨x, h, decide_eq_true rfl⟩⟩

theorem regIn_false {l : List Reg64} {x : Reg64} (h : x ∉ l) : regIn l x = false :=
  Bool.eq_false_iff.mpr fun h' ↦ h (regIn_iff.mp h')

namespace DVal

variable [Kraken.Labels]

/-- **The head's environment as `sym` reads it**: the head's data `d0`, region `0` the frame from
`c.base` (a symbolic value does not depend on a region's size, so the frame's size is not needed:
`frameSym_eval`). -/
def env (c : DispCtx) (d0 : MachineData) : Env := Env.ofMachine d0 [(c.base, 0)]

/-- The value, from the head's data `d0`. -/
def eval (v : DVal) (c : DispCtx) (d0 : MachineData) : BitVec 64 :=
  match v with
  | .it => c.X.it
  | .lock => c.X.p + BitVec.ofNat 64 poolDispatchLock
  | .zero => 0#64
  | .kept r => reg d0 r
  | .word o => BitVec.ofNat 64 (wordOf d0.dmem (c.base + BitVec.ofNat 64 o) 8)
  | .lea o => c.base + BitVec.ofNat 64 o
  | .addW r o => reg d0 r + BitVec.ofNat 64 (wordOf d0.dmem (c.base + BitVec.ofNat 64 o) 8)
  | .sym s => s.eval (env c d0)
  | .lit v => BitVec.ofNat 64 v

end DVal

mutual

/-- **A symbolic value over frame words**: literals and the frame's words `.load 0 o 8` with
`ok o`, under operations and choices over such values. -/
def frameSym (ok : Nat → Bool) : Sym → Bool
  | .lit _ => true
  | .reg _ => false
  | .var _ => false
  | .ptr _ _ => false
  | .label _ => false
  | .load r o n => decide (r = 0) && decide (n = 8) && ok o
  | .loadx _ _ _ _ => false
  | .retAddr => false
  | .vreg _ _ => false
  | .bin _ _ a b => frameSym ok a && frameSym ok b
  | .un _ _ a => frameSym ok a
  | .tern _ _ a b c => frameSym ok a && frameSym ok b && frameSym ok c
  | .ite c a b => frameBool ok c && frameSym ok a && frameSym ok b

/-- **A symbolic boolean over frame words** (`frameSym`), no flag. -/
def frameBool (ok : Nat → Bool) : SBool → Bool
  | .lit _ => true
  | .not b => frameBool ok b
  | .and b c => frameBool ok b && frameBool ok c
  | .or b c => frameBool ok b && frameBool ok c
  | .beq b c => frameBool ok b && frameBool ok c
  | .ite c a b => frameBool ok c && frameBool ok a && frameBool ok b
  | .cmp _ _ a b => frameSym ok a && frameSym ok b
  | .msb _ a => frameSym ok a
  | .flagCF => false
  | .flagZF => false
  | .flagSF => false
  | .flagOF => false

end

namespace DispSite

variable [Kraken.Labels]

/-- The head's regions: the frame (`fsz` bytes from `c.base`, RSP at its offset `16`), the
`IN_TASK` byte, `TOPOLOGY`'s `20` bytes (read-only). -/
def headRegions (K : DispSite) (c : DispCtx) : List (BitVec 64 × Nat) :=
  [(c.base, K.fsz), (c.X.it, 1), (addrOf topologyLabel, topoBytes)]

/-- The head's symbolic state: `headRegions`, RSP region `0`'s `16`, `itS` region `1`. -/
def headS (K : DispSite) : SState :=
  initRo [2] [K.fsz, 1, topoBytes] [(.rsp, .ptr 0 16)] [(topologyLabel, 2)] [] [(K.itS, 1, 0)]

/-- The head's environment over a machine's data. -/
def headEnv (K : DispSite) (c : DispCtx) (d : MachineData) : Env :=
  { Env.ofMachine d (K.headRegions c) with roRegions := [2] }

/-- The job's environment: the frame's word at region offset `data`. -/
def e (K : DispSite) (c : DispCtx) : BitVec 64 := c.base + BitVec.ofNat 64 K.data

/-- **The job** of `n` tasks. -/
def job (K : DispSite) (c : DispCtx) (n : Nat) : Job :=
  ⟨K.e c, addrOf K.vt, n, Kraken.label! K.tramp⟩

/-- **The call's stack**: the callees' `S - 8` bytes from `lo`, then the frame. -/
def Stk (K : DispSite) (c : DispCtx) (q : BitVec 64) : Prop := InRange c.lo (c.S - 8 + K.fsz) q

end DispSite

/-! ## The context's facts -/

/-- **The frame's numbers**: the callees' stack (`S ≥ 8`) right below the frame, the frame of more
than `16` bytes not wrapping around, its base `16`-aligned (RSP `16`-aligned at the head). -/
structure FrameOk (K : DispSite) (c : DispCtx) : Prop where
  S8 : 8 ≤ c.S
  lo : c.lo.toNat + (c.S - 8) = c.base.toNat
  top : c.base.toNat + K.fsz ≤ 2 ^ 64
  f16 : 16 < K.fsz
  al : c.base.toNat % 16 = 0

/-- **The context's facts at the head**, the runtime at `σc`, the workers' scratches holding
`lines`, in the head's data `d`: the frame's numbers; the call's stack data memory, none of the
dispatch's shared bytes, none of the runtime's, no byte of its GOT slots; the runtime (`RtAt`);
the dispatching thread's statics (`PubPre`) and, with two threads, the pool's (`PoolPre`); the
workers' scratches (`TlsScratch`); the shared bytes data memory, none of the runtime's, and off the
workers' `SCRATCH` cells none of a GOT slot's (a cell is thread-local storage, which the kit's
dispatch does not need apart from the GOT, as `Mle.FillTab.DispAt.own` states), the lines apart
from the rest of them; the closure's vtable (its `call` slot the
trampoline, the slot's bytes none of the call's stack or the shared bytes). -/
structure HeadInv [Kraken.Labels] (K : DispSite) (c : DispCtx) (σc : RtState)
    (lines : Nat → BitVec 64 × Nat) (d : MachineData) : Prop where
  fr : FrameOk K c
  stkMapped : ∀ q, K.Stk c q → (d.dmem.get? q).isSome
  stackX : ∀ q, K.Stk c q → ¬ c.X.Shared lines d.dmem q
  stkOwn : ∀ q, K.Stk c q → ¬ σc.own q
  stkGot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ K.Stk c (gotAddr l + BitVec.ofNat 64 i)
  rt : RtAt c.rt σc d.dmem
  pub : PubPre c.X.T c.X.it c.X.cell c.X.w0 σc d.dmem
  pool : 2 ≤ c.X.T → PoolPre c.X.p c.X.wp c.X.T c.X.it c.X.cell σc d.dmem
  tls : TlsScratch σc c.X.T c.X.tbs c.X.off lines d.dmem
  own : ∀ q, c.X.Shared lines d.dmem q → ¬ σc.own q ∧
    ((∀ i < c.X.T, ¬ InRange (scratchCell (c.X.tbs i) c.X.off) scratchCellBytes q) → GotApart q 1)
  mapped : ∀ q, c.X.Shared lines d.dmem q → (d.dmem.get? q).isSome
  linesApart : ∀ i < c.X.T, ∀ q, InRange (lineBlock (lines i)).1 (lineBlock (lines i)).2 q →
    ¬ c.X.Fixed d.dmem q
  vt : VtableSlotAt d.dmem (addrOf K.vt) vtableCall (Kraken.label! K.tramp) ∧
    ∀ i < 8, ¬ K.Stk c (addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) ∧
      ¬ c.X.Shared lines d.dmem (addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)

/-- **A shared byte that the dispatch's own code writes is no GOT slot's**: `IN_TASK`'s by `PubPre`,
the pool's memory's by `PoolPre`. -/
theorem HeadInv.got [Kraken.Labels] {K : DispSite} {c : DispCtx} {σc : RtState}
    {lines : Nat → BitVec 64 × Nat} {d : MachineData} (hI : HeadInv K c σc lines d) {q : BitVec 64}
    (h : q = c.X.it ∨ (2 ≤ c.X.T ∧ PoolMem c.X.p c.X.wp c.X.T d.dmem q)) : GotApart q 1 := by
  rcases h with rfl | ⟨hT, hq⟩
  · exact hI.pub.itGot
  · intro l hl i hi hin
    have e : gotAddr l + BitVec.ofNat 64 i = q := by unfold InRange at hin; bv_omega
    exact (hI.pool hT).got l hl i hi (e ▸ hq)

/-! ## The publication's ends

The machine is at the head with data `d0` and `HeadInv` there. `PubKeep` says what memory did since
`d0`. -/

section
variable [Host]

/-- **At the head** (`K.head`), `n` tasks: RSP region `0`'s `16`, `itS` `IN_TASK`'s address and
`nS` the count `n`, the context's facts (`HeadInv`, the runtime at `σc`, the lines `lines`), the
direction flag clear, `K.headRegs`, `IN_TASK`'s address in the frame word `itO` (or a slot, or
the registers `itRegs` hold it), the inline path's test `cI` true exactly with no task. -/
structure AtHeadK (K : DispSite) (k : Nat) (c : DispCtx) (σc : RtState)
    (lines : Nat → BitVec 64 × Nat) (n : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + K.head)
  rsp : rspOf st.data = c.base + 16#64
  it : K.itS.eval (K.headEnv c st.data) = c.X.it
  cnt : K.nS.eval (K.headEnv c st.data) = BitVec.ofNat 64 n
  nLt : n < 2 ^ 64
  inv : HeadInv K c σc lines st.data
  df : st.data.df = false
  regs : ∀ r ∈ K.headRegs, reg st.data r.1 = r.2.eval c st.data
  itW : (K.itO, 8, DVal.it) ∈ K.hslots ∨ (K.itO, 8, DVal.it) ∈ K.slots ∨
    WordAt st.data.dmem (c.base + BitVec.ofNat 64 K.itO) 8 c.X.it.toNat ∨ K.itRegs ≠ []
  /-- The inline path's test: `nC` zero, or true exactly with no task wherever the registers `zR`
  hold their head's values. -/
  zt : K.cI = .cmp .eq .W64 (.bin .and .W64 K.nC K.nC) (.lit 0) ∨
    ∀ env : Env, (∀ r ∈ K.zR, env.regs r.1 = r.2.eval (K.headEnv c st.data)) →
      K.cI.eval env = decide (n = 0)
  /-- The site's test of fewer than two tasks (`DispSite.nt`), in the head's environment: true
  exactly with fewer than two tasks. -/
  nt : ∀ b, K.nt = some b → b.eval (K.headEnv c st.data) = decide (n < 2) := by
    intro _ h; cases h

/-- **The bytes a dispatch itself writes** from the head's `d0`: `IN_TASK`, the frame's lowest
`16` bytes (the calls' return slot), the site's slots, the pool's memory (with two threads) and the
callees' stack below the frame. -/
def DispW [Kraken.Labels] (K : DispSite) (c : DispCtx) (d0 : MachineData) (q : BitVec 64) : Prop :=
  q = c.X.it ∨ InRange c.base 16 q ∨ (∃ s ∈ K.slots, InRange (c.base + BitVec.ofNat 64 s.1) s.2.1 q) ∨
    (2 ≤ c.X.T ∧ PoolMem c.X.p c.X.wp c.X.T d0.dmem q) ∨ InRange c.lo (c.S - 8) q

/-- **What the publication did to memory** from the head's `d0` to `d`: data memory kept; changed
only at `IN_TASK`, the frame's bytes, the pool's memory (`PoolMem`, with two threads) and the
callees' stack below the frame; the frame but `DispW` kept; `IN_TASK` set; the frame's slots
`sl` (the head's `K.hslots`, after the lock all of `K.slots`). -/
structure PubKeep [Kraken.Labels] (K : DispSite) (c : DispCtx) (sl : List (Nat × Nat × DVal))
    (d0 : MachineData) (d : DataMem) : Prop where
  kept : Kept d0.dmem d
  same : SameOutside d0.dmem d (fun q ↦ q = c.X.it ∨ InRange c.base K.fsz q ∨
    (2 ≤ c.X.T ∧ PoolMem c.X.p c.X.wp c.X.T d0.dmem q) ∨ InRange c.lo (c.S - 8) q)
  it : d.get? c.X.it = some 1
  frame : ∀ q, ¬ DispW K c d0 q → InRange c.base K.fsz q → d.get? q = d0.dmem.get? q
  slots : ∀ s ∈ sl, WordAt d (c.base + BitVec.ofNat 64 s.1) s.2.1 (s.2.2.eval c d0).toNat

/-- **At `drain`'s entry**, from the head's `d0`, `n` tasks, `Sd` bytes of stack for the claims:
the return address `K.back`; `DrainPre` of the job from the counter `0`; the `Pool` as `JoinAt`
states it at `drain`'s return, its bytes but at the publication's offsets (`PubOff`) the head's;
`PubKeep`; `K.callRegs`. -/
structure AtDrain (K : DispSite) (k : Nat) (c : DispCtx) (n Sd : Nat)
    (d0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! drainLabel
  rsp : rspOf st.data = c.base + 8#64
  ret : WordAt st.data.dmem (c.base + 8#64) 8 (Host.addrOf (k + K.back)).toBitVec.toNat
  retA : retOf st.data = Host.addrOf (k + K.back)
  T2 : 2 ≤ c.X.T
  pre : DrainPre Sd c.X.T (K.job c n) c.X.cell 0 c.X.w0 st.data
  rdi : reg st.data .rdi = c.X.p
  join : JoinAt c.X.p st.data.dmem
  pool : ∀ i < poolBytes, ¬ ProverX64V3Clmul.Runtime.PubOff i →
    st.data.dmem.get? (c.X.p + BitVec.ofNat 64 i) = d0.dmem.get? (c.X.p + BitVec.ofNat 64 i)
  arr : ∀ q, InRange c.X.wp (workerBytes * c.X.T) q → st.data.dmem.get? q = d0.dmem.get? q
  keep : PubKeep K c K.slots d0 st.data.dmem
  regs : ∀ r ∈ K.callRegs, reg st.data r.1 = r.2.eval c d0

/-- **At the trampoline's entry** on `[0, n)`, `0 < n`, as worker `w0`: the return address
`K.tback`; `e`, `0`, `n` in RDI, RSI, RDX; RSP `8` modulo `16`; `PubKeep` with the pool's memory
the head's; `K.callRegs`. -/
structure AtTramp (K : DispSite) (k : Nat) (c : DispCtx) (n : Nat)
    (d0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! K.tramp
  rsp : rspOf st.data = c.base + 8#64
  ret : WordAt st.data.dmem (c.base + 8#64) 8 (Host.addrOf (k + K.tback)).toBitVec.toNat
  retA : retOf st.data = Host.addrOf (k + K.tback)
  rdi : reg st.data .rdi = K.e c
  rsi : reg st.data .rsi = 0#64
  rdx : reg st.data .rdx = BitVec.ofNat 64 n
  pos : 0 < n
  df : st.data.df = false
  keep : PubKeep K c K.hslots d0 st.data.dmem
  pool : ∀ q, 2 ≤ c.X.T → PoolMem c.X.p c.X.wp c.X.T d0.dmem q →
    st.data.dmem.get? q = d0.dmem.get? q
  regs : ∀ r ∈ K.callRegs, reg st.data r.1 = r.2.eval c d0

/-- **At the inline path's head** (`K.inl`, fewer than two tasks or threads): RSP region `0`'s
`16`, the direction flag clear, `PubKeep` with the pool's memory the head's, the registers `rs` the
head's symbolic values. A site whose inline path is not a trampoline's call goes on from here
itself. -/
structure AtInl (K : DispSite) (k : Nat) (c : DispCtx) (rs : List (Reg64 × Sym))
    (d0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + K.inl)
  rsp : rspOf st.data = c.base + 16#64
  df : st.data.df = false
  keep : PubKeep K c K.hslots d0 st.data.dmem
  pool : ∀ q, 2 ≤ c.X.T → PoolMem c.X.p c.X.wp c.X.T d0.dmem q →
    st.data.dmem.get? q = d0.dmem.get? q
  regs : ∀ r ∈ rs, reg st.data r.1 = r.2.eval (K.headEnv c d0)

end

/-! ## The head: `IN_TASK`, `TOPOLOGY`, the tasks and the threads -/

/-- `IN_TASK` not clear (region `1` the byte). -/
def cIT : SBool := (SBool.cmp .eq .W8 (.load 1 0 1) (.lit 0)).not

/-- `TOPOLOGY` not initialized (region `2`, its `Once` word at `16`). -/
def cTopo : SBool := (SBool.cmp .eq .W32 (.bin .and .W32 (.load 2 16 4) (.load 2 16 4)) (.lit 0)).not

namespace DVal

/-- The value as the head's symbolic state names it (`lock`: none, the lock is not taken yet). -/
def headSym (K : DispSite) : DVal → Option Sym
  | .it => some K.itS
  | .lock => none
  | .zero => some (.lit 0)
  | .kept r => some (.reg r)
  | .word o => some (.load 0 o 8)
  | .lea o => some (.ptr 0 o)
  | .addW _ _ => none
  | .sym _ => none
  | .lit v => some (.lit v)

end DVal

/-- **The job's environment register** (`DispSite.dataR`) at the head's leaf `S` to `POOL`'s test:
the address `.ptr 0 data`, or a register the head's cut states holds it (`headRegs` with
`.lea data`, so `AtHeadK.regs`). -/
def dataROk (K : DispSite) (S : SState) : Bool :=
  match K.dataR with
  | none => true
  | some r => decide (S.reg r = some (.ptr 0 K.data)) ||
      K.headRegs.any fun q ↦ decide (q.2 = .lea K.data) && decide (S.reg r = some (.reg q.1))

/-- **A head leaf's checks**: RSP region `0`'s `16`; writes in the frame and `IN_TASK` only;
`IN_TASK` set; the frame's bytes but the low `16` and the slots unwritten; the head's slots
written with their values (a whole word, or `0`); the registers `rs`. -/
def leafOk (K : DispSite) (rs : List (Reg64 × Sym)) (S : SState) : Bool :=
  decide (S.reg .rsp = some (.ptr 0 16)) && ProverX64V3Clmul.Trace.writesIn [0, 1] S &&
    ProverX64V3Clmul.Runtime.wroteAt 1 0 1 (.lit 1) S.mem &&
    ProverX64V3Clmul.Runtime.keepsOff 0 K.fsz ((0, 16) :: K.slots.map fun s ↦ (s.1, s.1 + s.2.1))
      S.mem &&
    K.hslots.all (fun s ↦ decide (s.1 + s.2.1 ≤ K.fsz) && decide (s.2.1 = 8 ∨ s.2.2 = .zero) &&
      match s.2.2.headSym K with
      | some v => ProverX64V3Clmul.Runtime.wroteAt 0 s.1 s.2.1 v S.mem
      | none => false) &&
    rs.all fun r ↦ decide (S.reg r.1 = some r.2)

section
variable [Kraken.Labels]

/-- **A site's head walk**, from `K.head` (`headS`): `IN_TASK` set or `TOPOLOGY` not initialized to
their slow paths (`sIT`, `sTopo`), fewer than two tasks (`cN`) or threads (`cT`) to the inline path,
else to `POOL`'s test (`pool`). The site proves `cN` and `cT` are the tests. -/
structure HeadCode (code : List Directive) (K : DispSite) (rs : List (Reg64 × Sym)) where
  jt : List (Nat × Nat)
  cuts : List Nat
  sIT : Nat
  sTopo : Nat
  pool : Nat
  cN : SBool
  cT : SBool
  s0 : SState
  s1 : SState
  s2 : SState
  s3 : SState
  s4 : SState
  wH : run code jt cuts K.head K.headS = some
    [⟨[(cIT, true)], s0, .at sIT⟩, ⟨[(cTopo, true), (cIT, false)], s1, .at sTopo⟩,
     ⟨[(cN, true), (cTopo, false), (cIT, false)], s2, .at K.inl⟩,
     ⟨[(cT, true), (cN, false), (cTopo, false), (cIT, false)], s3, .at K.inl⟩,
     ⟨[(cT, false), (cN, false), (cTopo, false), (cIT, false)], s4, .at pool⟩]
  /-- With no site test (`DispSite.nt`), `cN` is the count's: true exactly with fewer than two
  tasks. -/
  cN_eval : K.nt = none → ∀ (env : Env) (n : Nat), n < 2 ^ 64 → K.nS.eval env = BitVec.ofNat 64 n →
    cN.eval env = decide (n < 2)
  cT_eval : ∀ (env : Env) (perf eff : Nat), env.load 2 0 8 = BitVec.ofNat 64 perf →
    env.load 2 8 8 = BitVec.ofNat 64 eff → cT.eval env = decide ((eff + perf) % 2 ^ 64 < 2)
  ok : leafOk K rs s2 = true ∧ leafOk K rs s3 = true ∧ leafOk K rs s4 = true
  /-- The job's environment register at `POOL`'s test (`DispSite.dataR`). -/
  okD : dataROk K s4 = true := by decide
  /-- With a site test (`DispSite.nt`), the head's walk branches on it. -/
  okNt : ∀ b, K.nt = some b → cN = b := by intro _ h; cases h

end

section
variable [Host]

/-- **At `POOL`'s test** (`H.pool`), two tasks and two threads at least: as `AtInl`, and the job's
environment in `DispSite.dataR`. -/
structure AtPool {code : List Directive} {K : DispSite} {rs : List (Reg64 × Sym)}
    (H : HeadCode code K rs) (k : Nat) (c : DispCtx) (n : Nat) (d0 : MachineData)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + H.pool)
  n2 : 2 ≤ n
  T2 : 2 ≤ c.X.T
  rsp : rspOf st.data = c.base + 16#64
  df : st.data.df = false
  keep : PubKeep K c K.hslots d0 st.data.dmem
  pool : ∀ q, 2 ≤ c.X.T → PoolMem c.X.p c.X.wp c.X.T d0.dmem q →
    st.data.dmem.get? q = d0.dmem.get? q
  regs : ∀ r ∈ rs, reg st.data r.1 = r.2.eval (K.headEnv c d0)
  /-- The job's environment in `DispSite.dataR`. -/
  dat : ∀ r, K.dataR = some r → reg st.data r = K.e c

end

end

/-! ## The frame's numbers -/

public section

variable {K : DispSite} {c : DispCtx}

namespace FrameOk

variable (hf : FrameOk K c)
include hf

/-- A byte at the frame's offset `o < fsz`. -/
theorem base_add {o : Nat} (ho : o < K.fsz) :
    (c.base + BitVec.ofNat 64 o).toNat = c.base.toNat + o :=
  toNat_add_ofNat _ _ (by have := hf.top; omega)

/-- A byte of the call's stack, by its address. -/
theorem stk_iff {q : BitVec 64} : K.Stk c q ↔
    c.lo.toNat ≤ q.toNat ∧ q.toNat < c.base.toNat + K.fsz := by
  have := hf.lo; have := hf.top; have := hf.S8
  unfold DispSite.Stk
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]
  omega

/-- **A frame byte** is the call's stack. -/
theorem frame_stk {q : BitVec 64} (h : InRange c.base K.fsz q) : K.Stk c q := by
  have := hf.lo; have := hf.top
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at h
  rw [hf.stk_iff]; omega

/-- A byte at the frame's offset `o < fsz` is the call's stack. -/
theorem frame_stack {o : Nat} (ho : o < K.fsz) : K.Stk c (c.base + BitVec.ofNat 64 o) := by
  rw [hf.stk_iff, hf.base_add ho]
  have := hf.lo
  omega

/-- **A byte of the callees' stack** below the frame is the call's stack, below the frame's base. -/
theorem out_stack {q : BitVec 64} (h : InRange c.lo (c.S - 8) q) :
    K.Stk c q ∧ q.toNat < c.base.toNat := by
  have := hf.lo; have := hf.top
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at h
  rw [hf.stk_iff]; omega

/-- The frame does not wrap around. -/
theorem frame_nw : NoWrap c.base K.fsz := by
  have := hf.top
  unfold NoWrap; omega

end FrameOk


theorem not_isNone_of_isSome {o : Option UInt8} (h : o.isSome = true) : ¬ o.isNone = true := by
  cases o <;> simp_all

theorem isNone_of_kept {d d' : DataMem} (hk : Kept d d') {p : BitVec 64}
    (h : (d'.get? p).isNone = true) : (d.get? p).isNone = true := by
  cases hd : d.get? p with
  | none => rfl
  | some _ => exact absurd h (not_isNone_of_isSome (hk p (by rw [hd]; rfl)))

theorem eq_add_of_inRange {a p : BitVec 64} {n : Nat} (h : InRange a n p) :
    ∃ j < n, p = a + BitVec.ofNat 64 j :=
  ⟨(p - a).toNat, h, by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

theorem add_add_ofNat (a : BitVec 64) (o i : Nat) :
    a + BitVec.ofNat 64 o + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (o + i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

theorem inRange_self (x : BitVec 64) : InRange x 1 x := by
  unfold InRange
  simp

/-- `b + j` is one of the `n` bytes from `b` for `j < n`. -/
theorem inRange_of_lt (b : BitVec 64) {j n : Nat} (h : j < n) :
    InRange b n (b + BitVec.ofNat 64 j) := by
  show (b + BitVec.ofNat 64 j - b).toNat < n
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

/-! ## Values and leaves -/

section
variable [Kraken.Labels] {c : DispCtx} {K : DispSite} {d : MachineData}

theorem DVal.headSym_eval (hit : K.itS.eval (K.headEnv c d) = c.X.it) {v : DVal} {s : Sym}
    (h : v.headSym K = some s) : s.eval (K.headEnv c d) = v.eval c d := by
  cases v <;> simp only [DVal.headSym, Option.some.injEq, reduceCtorEq] at h <;> subst h
  · exact hit
  · rfl
  · rfl
  · show (K.headEnv c d).load 0 _ 8 = _
    rw [ProverX64V3Clmul.Trace.load_eq_wordOf']; rfl
  · show c.base + BitVec.ofInt 64 _ = c.base + BitVec.ofNat 64 _
    rw [BitVec.ofInt_natCast]
  · rfl

mutual

/-- **A value over frame words** (`frameSym ok`) is the same in two environments whose frame
words at the offsets `ok` accepts agree. -/
theorem frameSym_eval {ok : Nat → Bool} {e1 e2 : Env}
    (h : ∀ o, ok o = true → e1.load 0 o 8 = e2.load 0 o 8) :
    ∀ s : Sym, frameSym ok s = true → s.eval e1 = s.eval e2
  | .lit _, _ => rfl
  | .reg _, hs => by simp [frameSym] at hs
  | .var _, hs => by simp [frameSym] at hs
  | .ptr _ _, hs => by simp [frameSym] at hs
  | .label _, hs => by simp [frameSym] at hs
  | .load r o n, hs => by
    simp only [frameSym, Bool.and_eq_true, decide_eq_true_eq] at hs
    obtain ⟨⟨rfl, rfl⟩, ho⟩ := hs
    exact h o ho
  | .loadx _ _ _ _, hs => by simp [frameSym] at hs
  | .retAddr, hs => by simp [frameSym] at hs
  | .vreg _ _, hs => by simp [frameSym] at hs
  | .bin op w a b, hs => by
    simp only [frameSym, Bool.and_eq_true] at hs
    show op.apply w (a.eval e1) (b.eval e1) = op.apply w (a.eval e2) (b.eval e2)
    rw [frameSym_eval h a hs.1, frameSym_eval h b hs.2]
  | .un op w a, hs => by
    simp only [frameSym] at hs
    show op.apply w (a.eval e1) = op.apply w (a.eval e2)
    rw [frameSym_eval h a hs]
  | .tern op w a b x, hs => by
    simp only [frameSym, Bool.and_eq_true] at hs
    show op.apply w (a.eval e1) (b.eval e1) (x.eval e1) = op.apply w (a.eval e2) (b.eval e2) (x.eval e2)
    rw [frameSym_eval h a hs.1.1, frameSym_eval h b hs.1.2, frameSym_eval h x hs.2]
  | .ite x a b, hs => by
    simp only [frameSym, Bool.and_eq_true] at hs
    show (if x.eval e1 then a.eval e1 else b.eval e1) = (if x.eval e2 then a.eval e2 else b.eval e2)
    rw [frameBool_eval h x hs.1.1, frameSym_eval h a hs.1.2, frameSym_eval h b hs.2]

/-- `frameSym_eval` for booleans. -/
theorem frameBool_eval {ok : Nat → Bool} {e1 e2 : Env}
    (h : ∀ o, ok o = true → e1.load 0 o 8 = e2.load 0 o 8) :
    ∀ b : SBool, frameBool ok b = true → b.eval e1 = b.eval e2
  | .lit _, _ => rfl
  | .not b, hs => by
    simp only [frameBool] at hs
    show (!b.eval e1) = !b.eval e2
    rw [frameBool_eval h b hs]
  | .and b x, hs => by
    simp only [frameBool, Bool.and_eq_true] at hs
    show (b.eval e1 && x.eval e1) = (b.eval e2 && x.eval e2)
    rw [frameBool_eval h b hs.1, frameBool_eval h x hs.2]
  | .or b x, hs => by
    simp only [frameBool, Bool.and_eq_true] at hs
    show (b.eval e1 || x.eval e1) = (b.eval e2 || x.eval e2)
    rw [frameBool_eval h b hs.1, frameBool_eval h x hs.2]
  | .beq b x, hs => by
    simp only [frameBool, Bool.and_eq_true] at hs
    show (b.eval e1 == x.eval e1) = (b.eval e2 == x.eval e2)
    rw [frameBool_eval h b hs.1, frameBool_eval h x hs.2]
  | .ite x a b, hs => by
    simp only [frameBool, Bool.and_eq_true] at hs
    show (if x.eval e1 then a.eval e1 else b.eval e1) = (if x.eval e2 then a.eval e2 else b.eval e2)
    rw [frameBool_eval h x hs.1.1, frameBool_eval h a hs.1.2, frameBool_eval h b hs.2]
  | .cmp op w a b, hs => by
    simp only [frameBool, Bool.and_eq_true] at hs
    show op.apply w (a.eval e1) (b.eval e1) = op.apply w (a.eval e2) (b.eval e2)
    rw [frameSym_eval h a hs.1, frameSym_eval h b hs.2]
  | .msb w a, hs => by
    simp only [frameBool] at hs
    show (low w (a.eval e1)).msb = (low w (a.eval e2)).msb
    rw [frameSym_eval h a hs]
  | .flagCF, hs => by simp [frameBool] at hs
  | .flagZF, hs => by simp [frameBool] at hs
  | .flagSF, hs => by simp [frameBool] at hs
  | .flagOF, hs => by simp [frameBool] at hs

end

/-- The head's frame word at `o` in `DVal.env`. -/
theorem DVal.env_load (o : Nat) :
    (DVal.env c d).load 0 o 8 = BitVec.ofNat 64 (wordOf d.dmem (c.base + BitVec.ofNat 64 o) 8) := by
  rw [ProverX64V3Clmul.Trace.load_eq_wordOf']; rfl

/-- **A `DVal.sym` over the head's frame words** is the value the head's state names. -/
theorem DVal.sym_headEnv {s : Sym} (hs : frameSym (fun _ ↦ true) s = true) :
    s.eval (K.headEnv c d) = (DVal.sym s).eval c d :=
  frameSym_eval (fun o _ ↦ by
    rw [ProverX64V3Clmul.Trace.load_eq_wordOf', DVal.env_load]; rfl) s hs

omit [Kraken.Labels] in
/-- `n` bytes of a value below `256 ^ n` a write leaves. -/
theorem wordAt_of_bytesAt' {dm : DataMem} {a x : BitVec 64} {n : Nat}
    (h : BytesAt dm a ((List.range n).map (Sym.byteOf x))) (hx : x.toNat < 256 ^ n) :
    WordAt dm a n x.toNat := by
  refine wordAt_of_digits hx fun i hi ↦ ?_
  have := h i (by simp; exact hi)
  rw [this, List.getElem_map, List.getElem_range, Sym.byteOf, Nat.pow_mul]

omit [Kraken.Labels] in
/-- `a + j` lies in the `n` bytes at `a + o` when `o ≤ j < o + n`. -/
theorem inRange_of_off {a : BitVec 64} {o n j : Nat} (h1 : o ≤ j) (h2 : j < o + n)
    (hj : j < 2 ^ 64) : InRange (a + BitVec.ofNat 64 o) n (a + BitVec.ofNat 64 j) := by
  have e : a + BitVec.ofNat 64 j = a + BitVec.ofNat 64 o + BitVec.ofNat 64 (j - o) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' h1]
  unfold InRange
  rw [e, BitVec.add_comm (a + BitVec.ofNat 64 o), BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  omega

end

section
open ProverX64V3Clmul.Runtime (keepsOff keepsOff_none wroteAt wroteAt_get)
open ProverX64V3Clmul.Trace (eval_load add_ofNat_zero add_ofInt_zero apart_of_not_inRange apart_symm
  get?_of_unwritten)

variable [Host] {code : List Directive} {K : DispSite} {rs : List (Reg64 × Sym)}
  {k : Nat} {c : DispCtx} {lines : Nat → BitVec 64 × Nat} {σc : RtState} {n : Nat}

/-- **The head's leaves**: from the head's data `d` (`HeadInv` there), a state that a leaf passing
`leafOk` describes has RSP region `0`'s `16`, `PubKeep`, the pool's memory kept and the registers
`rs`. -/
theorem leaf_post {d : MachineData} (hI : HeadInv K c σc lines d) (hdf : d.df = false)
    (hit : K.itS.eval (K.headEnv c d) = c.X.it) (hwf : (K.headEnv c d).WFRo)
    {S : SState} (hok : leafOk K rs S = true) {d' : MachineData}
    (hm : Match (K.headEnv c d) S d') :
    rspOf d' = c.base + 16#64 ∧ d'.df = false ∧ PubKeep K c K.hslots d d'.dmem ∧
      (∀ q, 2 ≤ c.X.T → PoolMem c.X.p c.X.wp c.X.T d.dmem q → d'.dmem.get? q = d.dmem.get? q) ∧
      ∀ r ∈ rs, reg d' r.1 = r.2.eval (K.headEnv c d) := by
  simp only [leafOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨hrsp, hwi⟩, hwit⟩, hfw⟩, hsl⟩, hrs⟩ := hok
  set env := K.headEnv c d with henv
  have hb0 : env.regions[0]? = some (c.base, K.fsz) := rfl
  have hb1 : env.regions[1]? = some (c.X.it, 1) := rfl
  have hf := hI.fr
  have hS0 : ∀ q, InRange c.base K.fsz q → ¬ c.X.Shared lines d.dmem q := fun q hq ↦
    hI.stackX q (hf.frame_stk hq)
  -- Off the frame and `IN_TASK`, memory is the head's.
  have hout : ∀ q, ¬ InRange c.base K.fsz q → q ≠ c.X.it → d'.dmem.get? q = d.dmem.get? q :=
    fun q h0 h1 ↦ get?_of_unwritten hm hwf hwi fun r hr b sz hb hin ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [hb0] at hb; cases hb; exact h0 hin
      · rw [hb1] at hb; cases hb; exact h1 (ProverX64V3Clmul.Runtime.eq_of_inRange_one hin)
  have htop := hf.top
  refine ⟨(hm.regs .rsp _ hrsp).trans (by
      show c.base + BitVec.ofInt 64 16 = c.base + 16#64
      rfl), hm.df.trans hdf, ⟨hm.kept_ro hwf, fun q hq ↦ ?_, ?_, fun q hq hin ↦ ?_, fun s hs ↦ ?_⟩,
    fun q hT hq ↦ ?_, fun r hr ↦ hm.regs r.1 r.2 (hrs r hr)⟩
  · exact hout q (fun h0 ↦ hq (.inr (.inl h0))) fun h1 ↦ hq (.inl h1)
  · have := hm.bytesAt_write hb1 (o := 0) (n := 1) (by decide) (wroteAt_get hwit) 0 (by simp)
    simp only [BitVec.add_zero] at this
    rw [this, List.getElem_map, List.getElem_range]
    show some (Sym.byteOf (BitVec.ofNat 64 1) 0) = some 1
    decide
  · obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hin
    have := hm.mem 0 c.base K.fsz hb0 j hj
    unfold memByte at this
    rw [keepsOff_none hfw hj ?_] at this
    · exact this
    · intro ab hab hj'
      simp only [List.mem_cons, List.mem_map] at hab
      rcases hab with rfl | ⟨s, hs, rfl⟩
      · exact hq (.inr (.inl (by
          unfold InRange; rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega)))
      · exact hq (.inr (.inr (.inl ⟨s, hs, inRange_of_off hj'.1 hj'.2 (by omega)⟩)))
  · obtain ⟨⟨hle, hw8⟩, hwr⟩ := hsl s hs
    cases hv : s.2.2.headSym K with
    | none => rw [hv] at hwr; cases hwr
    | some v =>
      rw [hv] at hwr
      have hb := hm.bytesAt_write hb0 hle (wroteAt_get hwr)
      have := wordAt_of_bytesAt' hb (by
        rcases hw8 with h8 | hz
        · rw [h8]; exact (v.eval env).isLt
        · rw [hz] at hv; simp only [DVal.headSym, Option.some.injEq] at hv; subst hv
          show (BitVec.ofNat 64 0).toNat < _
          simp)
      rwa [DVal.headSym_eval hit hv] at this
  · refine hout q (fun h0 ↦ hS0 q h0 (.inl (.inl ⟨hT, hq⟩))) fun h1 ↦ ?_
    subst h1
    exact (hI.pool hT).itApart hq

/-- **The job's environment register** at a head leaf passing `dataROk`. -/
theorem dat_of_dataROk {st : MachineState} (h : AtHeadK K k c σc lines n st) {S : SState}
    (hok : dataROk K S = true) {d' : MachineData} (hm : Match (K.headEnv c st.data) S d') :
    ∀ r, K.dataR = some r → reg d' r = K.e c := by
  intro r hr
  unfold dataROk at hok
  rw [hr] at hok
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true] at hok
  rcases hok with hp | ⟨q, hq, hq2, hqr⟩
  · refine (hm.regs r _ hp).trans ?_
    show c.base + BitVec.ofInt 64 (K.data : Int) = c.base + BitVec.ofNat 64 K.data
    rw [BitVec.ofInt_natCast]
  · refine (hm.regs r _ hqr).trans ?_
    show reg st.data q.1 = _
    rw [h.regs q hq, hq2]
    rfl

/-- **The head's ends**: from `AtHeadK`, `IN_TASK` clear and `TOPOLOGY` initialized, to the inline path only with
fewer than two tasks or threads (the code adds `TOPOLOGY`'s counts modulo `2^64`), else to `POOL`'s test. -/
theorem head_ends (H : HeadCode code K rs) (hp : Placed code k) {st : MachineState}
    (h : AtHeadK K k c σc lines n st) :
    Eventually (step1 Host.exe) (fun st' ↦ (AtInl K k c rs st.data st' ∧ (n < 2 ∨ c.X.T % 2 ^ 64 < 2)) ∨
      AtPool H k c n st.data st') st := by
  have hI := h.inv
  have hf := hI.fr
  have hpub := hI.pub
  obtain ⟨perf, eff, hperf, heff, hTT, hT1⟩ := ProverX64V3Clmul.Runtime.TopologyAt.counts hpub.topo
  set env := K.headEnv c st.data with henv
  have hS0 : ∀ q, InRange c.base K.fsz q → ¬ c.X.Shared lines st.data.dmem q := fun q hq ↦
    hI.stackX q (hf.frame_stk hq)
  have hitS : c.X.Shared lines st.data.dmem c.X.it :=
    .inr (.inr (.inl (inRange_self _)))
  have hstS : ∀ i < topoBytes,
      c.X.Shared lines st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inl (.inl (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)))
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env)
      ⟨⟨fun i hi' ↦ hI.stkMapped _ (hf.frame_stack hi'), hf.frame_nw⟩,
        ⟨hpub.inTask.1, c.X.it.isLt⟩,
        ⟨ProverX64V3Clmul.Runtime.TopologyAt.mapped hpub.topo, hpub.topoNw⟩, trivial⟩ ?_
    have h01 : Apart c.base K.fsz c.X.it 1 := apart_of_not_inRange (by have := hf.f16; omega)
      (by decide) fun i hi hin ↦ by
        obtain rfl : i = 0 := by omega
        rw [add_ofNat_zero] at hin
        exact hS0 _ hin hitS
    have h02 : Apart c.base K.fsz (addrOf topologyLabel) topoBytes :=
      apart_of_not_inRange (by have := hf.f16; omega) (by decide) fun i hi hin ↦ hS0 _ hin (hstS i hi)
    have h12 : Apart c.X.it 1 (addrOf topologyLabel) topoBytes :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ by
        have e := ProverX64V3Clmul.Runtime.eq_of_inRange_one hin
        exact hpub.itStatics (e ▸ .inl (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi))
    intro r r' b b' m m' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr01 : r = 0 ∨ r = 1 := by
      simp only [env, DispSite.headEnv, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases hr01 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact h01
      · exact h02
    · rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact apart_symm h01
      · exact h12
  have hm0 : Match env K.headS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial
      ⟨?_, trivial⟩
    · show rspOf st.data = c.base + BitVec.ofInt 64 16
      exact h.rsp
    · show K.itS.eval env = c.X.it + BitVec.ofInt 64 0
      rw [add_ofInt_zero]
      exact h.it
  have hL1 : env.load 1 0 1 = BitVec.ofNat 64 0 := eval_load (by
    show WordAt st.data.dmem (c.X.it + BitVec.ofNat 64 0) 1 0
    rw [add_ofNat_zero]; exact hpub.inTask)
  have hL2 : env.load 2 16 4 = BitVec.ofNat 64 0 := eval_load (by
    show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 16) 4 0
    exact ProverX64V3Clmul.Runtime.TopologyAt.once hpub.topo)
  have hLp : env.load 2 0 8 = BitVec.ofNat 64 perf := eval_load (by
    show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 0) 8 perf
    rw [add_ofNat_zero]; exact hperf)
  have hLe : env.load 2 8 8 = BitVec.ofNat 64 eff := eval_load (by
    show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 8) 8 eff
    exact heff)
  have c_it : cIT.eval env = false := by
    show (!CmpOp.apply .eq .W8 (env.load 1 0 1) (BitVec.ofNat 64 0)) = false
    rw [hL1]; decide
  have c_topo : cTopo.eval env = false := by
    show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 2 16 4) (env.load 2 16 4))
      (BitVec.ofNat 64 0)) = false
    rw [hL2]; decide
  have c_n : H.cN.eval env = decide (n < 2) := by
    cases hK : K.nt with
    | none => exact H.cN_eval hK env n h.nLt h.cnt
    | some b => rw [H.okNt b hK]; exact h.nt b hK
  have c_T := H.cT_eval env perf eff hLp hLe
  obtain ⟨ok2, ok3, ok4⟩ := H.ok
  have hit := h.it
  have hdf := h.df
  have inl : ∀ {S : SState} {st' : MachineState}, leafOk K rs S = true → Match env S st'.data →
      st'.pc = Host.addrOf (k + K.inl) → AtInl K k c rs st.data st' := fun hok hm hpc ↦ by
    obtain ⟨g1, g2, g3, g4, g5⟩ := leaf_post hI hdf hit hwf hok hm
    exact ⟨hpc, g1, g2, g3, g4, g5⟩
  refine walk_then hp H.wH hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ h.pc hm0
    ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_it] at hc1; cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_topo] at hc1; cases hc1
  · rintro st' ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_n] at hc1
    exact .done _ (.inl ⟨inl ok2 hm' hpc', .inl (of_decide_eq_true hc1)⟩)
  · rintro st' ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_T] at hc1
    refine .done _ (.inl ⟨inl ok3 hm' hpc', .inr ?_⟩)
    rw [hTT, Nat.add_comm perf eff]
    exact of_decide_eq_true hc1
  · rintro st' ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    rw [c_T] at hc1
    rw [c_n] at hc2
    have h1 := of_decide_eq_false hc1
    have h2 := of_decide_eq_false hc2
    obtain ⟨g1, g2, g3, g4, g5⟩ := leaf_post hI hdf hit hwf ok4 hm'
    have hle : (eff + perf) % 2 ^ 64 ≤ eff + perf := Nat.mod_le _ _
    exact .done _ (.inr ⟨hpc', by omega, by omega, g1, g2, g3, g4, g5, dat_of_dataROk h H.okD hm'⟩)

/-- **The head**: `head_ends` without the inline path's reason. -/
theorem head_step (H : HeadCode code K rs) (hp : Placed code k) {st : MachineState}
    (h : AtHeadK K k c σc lines n st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtInl K k c rs st.data st' ∨
      AtPool H k c n st.data st') st :=
  (head_ends H hp h).mono fun _ h' ↦ h'.imp_left And.left

/-- **Two tasks and two threads take the pool's path**: the head ends at `POOL`'s test. -/
theorem head_pool (H : HeadCode code K rs) (hp : Placed code k) {st : MachineState}
    (h : AtHeadK K k c σc lines n st) (hn : 2 ≤ n) (hT : 2 ≤ c.X.T) (hTlt : c.X.T < 2 ^ 64) :
    Eventually (step1 Host.exe) (AtPool H k c n st.data) st :=
  (head_ends H hp h).mono fun _ h' ↦ h'.elim (fun ⟨_, hx⟩ ↦ by
    rw [Nat.mod_eq_of_lt hTlt] at hx
    omega) id


end

end

end ProverX64V3Clmul.DispKit
