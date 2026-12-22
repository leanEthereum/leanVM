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
  /-- The slots among `slots` the head writes before the inline path and the pool part. -/
  hslots : List (Nat × Nat × DVal)
  /-- The registers at `drain`'s and the trampoline's entries the site needs after the call
  (callee-saved). -/
  callRegs : List (Reg64 × DVal)
  /-- The registers at the dispatch's end. -/
  outRegs : List (Reg64 × DVal)
  /-- The registers the site's head cut states, in terms of the head's data (`AtHead.regs`), so
  that `outRegs` may name a value both paths leave (a frame word one path reloads). -/
  headRegs : List (Reg64 × DVal)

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
`IN_TASK` byte, `TOPOLOGY`'s `20` bytes (read-only). -/
def headRegions (c : Call) : List (BitVec 64 × Nat) :=
  [(c.base, 2016), (c.X.it, 1), (addrOf topologyLabel, topoBytes)]

/-- The head's symbolic state: `headRegions`, RSP region `0`'s `16`, `itS` region `1`. -/
def headS (K : DispSite) : SState :=
  initRo [2] [2016, 1, topoBytes] [(.rsp, .ptr 0 16)] [(topologyLabel, 2)] [] [(K.itS, 1, 0)]

/-- The head's environment over a machine's data. -/
def headEnv (c : Call) (d : MachineData) : Env :=
  { Env.ofMachine d (headRegions c) with roRegions := [2] }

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
  regs : ∀ r ∈ K.headRegs, reg st.data r.1 = r.2.eval c st.data

/-- **The bytes a dispatch itself writes** from the head's `d0`: `IN_TASK`, the frame's lowest
`16` bytes (the calls' return slot), the site's slots, the pool's memory (with two threads) and the
callees' stack below the frame. -/
def DispW [Kraken.Labels] (K : DispSite) (c : Call) (d0 : MachineData) (q : BitVec 64) : Prop :=
  q = c.X.it ∨ InRange c.base 16 q ∨ (∃ s ∈ K.slots, InRange (c.base + BitVec.ofNat 64 s.1) s.2.1 q) ∨
    (2 ≤ c.X.T ∧ PoolMem c.X.p c.X.wp c.X.T d0.dmem q) ∨ InRange c.lo (c.S - 8) q

/-- **What the publication did to memory** from the head's `d0` to `d`: data memory kept; changed
only at `IN_TASK`, the frame's bytes, the pool's memory (`PoolMem`, with two threads) and the
callees' stack below the frame; the frame but `DispW` kept; `IN_TASK` set; the frame's slots
`sl` (the head's `K.hslots`, after the lock all of `K.slots`). -/
structure PubKeep (K : DispSite) (c : Call) (sl : List (Nat × Nat × DVal)) (d0 : MachineData)
    (d : DataMem) : Prop where
  kept : Kept d0.dmem d
  same : SameOutside d0.dmem d (fun q ↦ q = c.X.it ∨ InRange c.base 2016 q ∨
    (2 ≤ c.X.T ∧ PoolMem c.X.p c.X.wp c.X.T d0.dmem q) ∨ InRange c.lo (c.S - 8) q)
  it : d.get? c.X.it = some 1
  frame : ∀ q, ¬ DispW K c d0 q → InRange c.base 2016 q → d.get? q = d0.dmem.get? q
  slots : ∀ s ∈ sl, WordAt d (c.base + BitVec.ofNat 64 s.1) s.2.1 (s.2.2.eval c d0).toNat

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
  keep : PubKeep K c K.slots d0 st.data.dmem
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
  keep : PubKeep K c K.hslots d0 st.data.dmem
  pool : ∀ q, 2 ≤ c.X.T → PoolMem c.X.p c.X.wp c.X.T d0.dmem q →
    st.data.dmem.get? q = d0.dmem.get? q
  regs : ∀ r ∈ K.callRegs, reg st.data r.1 = r.2.eval c d0

/-- **At the inline path's head** (`K.inl`, fewer than two tasks or threads): RSP region `0`'s
`16`, the direction flag clear, `PubKeep` with the pool's memory the head's, the registers `rs` the
head's symbolic values. A site whose inline path is not a trampoline's call (`fold_reduce`'s) goes on from
here itself. -/
structure AtInl (K : DispSite) (k : Nat) (c : Call) (rs : List (Reg64 × Sym)) (d0 : MachineData)
    (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + K.inl)
  rsp : rspOf st.data = c.base + 16#64
  df : st.data.df = false
  keep : PubKeep K c K.hslots d0 st.data.dmem
  pool : ∀ q, 2 ≤ c.X.T → PoolMem c.X.p c.X.wp c.X.T d0.dmem q →
    st.data.dmem.get? q = d0.dmem.get? q
  regs : ∀ r ∈ rs, reg st.data r.1 = r.2.eval (DispSite.headEnv c d0)

/-- **No task**: at `K.clear`, RSP region `0`'s `16`, the direction flag clear, `PubKeep` with the
pool's memory the head's, `K.outRegs`. -/
structure AtEmpty (K : DispSite) (k : Nat) (c : Call) (d0 : MachineData) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + K.clear)
  rsp : rspOf st.data = c.base + 16#64
  df : st.data.df = false
  keep : PubKeep K c K.hslots d0 st.data.dmem
  pool : ∀ q, 2 ≤ c.X.T → PoolMem c.X.p c.X.wp c.X.T d0.dmem q →
    st.data.dmem.get? q = d0.dmem.get? q
  regs : ∀ r ∈ K.outRegs, reg st.data r.1 = r.2.eval c d0

/-- **The publication** (the kit's theorem `pub_spec` proves it): from the head, the machine reaches `drain`'s entry (two threads, two
tasks) or the inline path's head (fewer). `Sd`: the claims'
stack below `drain`'s frame, within the call's. -/
def PubSpec {code : List Directive} {K : DispSite} (_D : DispCode code K) (k : Nat) (c : Call)
    (rs : List (Reg64 × Sym)) (n Sd Sw : Nat) : Prop :=
  Placed code k → Entry c → Sd + drainFrame + 8 ≤ c.S → Sw + 8 ≤ c.S → FutexWakeSpec Sw →
  ∀ (A : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (g : Nat → BitVec 64)
    (st0 : MachineState) (W : BitVec 64 → Prop) (lines : Nat → BitVec 64 × Nat) (bl : List Region)
    (σc : RtState) (st : MachineState), AtHead K k c A P g st0 W lines bl σc n st →
    Eventually (step1 Host.exe) (fun st' ↦ AtDrain K k c n Sd st.data st' ∨
      AtInl K k c rs st.data st') st

end

/-! ## The head: `IN_TASK`, `TOPOLOGY`, the tasks and the threads -/

/-- `IN_TASK` not clear (region `1` the byte). -/
def cIT : SBool := (SBool.cmp .eq .W8 (.load 1 0 1) (.lit 0)).not

/-- `TOPOLOGY` not initialized (region `2`, its `Once` word at `16`). -/
def cTopo : SBool := (SBool.cmp .eq .W32 (.bin .and .W32 (.load 2 16 4) (.load 2 16 4)) (.lit 0)).not

namespace DVal

/-- The value as the head's symbolic state names it (`lock`: none, the lock is not taken yet). -/
def sym (K : DispSite) : DVal → Option Sym
  | .it => some K.itS
  | .lock => none
  | .zero => some (.lit 0)
  | .kept r => some (.reg r)
  | .word o => some (.load 0 o 8)
  | .lea o => some (.ptr 0 o)

end DVal

/-- **A head leaf's checks**: RSP region `0`'s `16`; writes in the frame and `IN_TASK` only;
`IN_TASK` set; the frame's bytes but the low `16` and the slots unwritten; the head's slots
written with their values (a whole word, or `0`); the registers `rs`. -/
def leafOk (K : DispSite) (rs : List (Reg64 × Sym)) (S : SState) : Bool :=
  decide (S.reg .rsp = some (.ptr 0 16)) && ProverX64V3Clmul.Trace.writesIn [0, 1] S &&
    ProverX64V3Clmul.Runtime.wroteAt 1 0 1 (.lit 1) S.mem &&
    ProverX64V3Clmul.Runtime.keepsOff 0 2016 ((0, 16) :: K.slots.map fun s ↦ (s.1, s.1 + s.2.1))
      S.mem &&
    K.hslots.all (fun s ↦ decide (s.1 + s.2.1 ≤ 2016) && decide (s.2.1 = 8 ∨ s.2.2 = .zero) &&
      match s.2.2.sym K with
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
  cN_eval : ∀ (env : Env) (n : Nat), n < 2 ^ 64 → K.nS.eval env = BitVec.ofNat 64 n →
    cN.eval env = decide (n < 2)
  cT_eval : ∀ (env : Env) (perf eff : Nat), env.load 2 0 8 = BitVec.ofNat 64 perf →
    env.load 2 8 8 = BitVec.ofNat 64 eff → cT.eval env = decide ((eff + perf) % 2 ^ 64 < 2)
  ok : leafOk K rs s2 = true ∧ leafOk K rs s3 = true ∧ leafOk K rs s4 = true

end

section
variable [Host]

/-- **At `POOL`'s test** (`H.pool`), two tasks and two threads at least: as `AtInl`. -/
structure AtPool {code : List Directive} {K : DispSite} {rs : List (Reg64 × Sym)}
    (H : HeadCode code K rs) (k : Nat) (c : Call) (n : Nat) (d0 : MachineData) (st : MachineState) :
    Prop where
  pc : st.pc = Host.addrOf (k + H.pool)
  n2 : 2 ≤ n
  T2 : 2 ≤ c.X.T
  rsp : rspOf st.data = c.base + 16#64
  df : st.data.df = false
  keep : PubKeep K c K.hslots d0 st.data.dmem
  pool : ∀ q, 2 ≤ c.X.T → PoolMem c.X.p c.X.wp c.X.T d0.dmem q →
    st.data.dmem.get? q = d0.dmem.get? q
  regs : ∀ r ∈ rs, reg st.data r.1 = r.2.eval (DispSite.headEnv c d0)

end

section
variable [Kraken.Labels] {c : Call} {K : DispSite} {d : MachineData}

theorem DVal.sym_eval (hit : K.itS.eval (DispSite.headEnv c d) = c.X.it) {v : DVal} {s : Sym}
    (h : v.sym K = some s) : s.eval (DispSite.headEnv c d) = v.eval c d := by
  cases v <;> simp only [DVal.sym, Option.some.injEq, reduceCtorEq] at h <;> subst h
  · exact hit
  · rfl
  · rfl
  · show (DispSite.headEnv c d).load 0 _ 8 = _
    rw [ProverX64V3Clmul.Trace.load_eq_wordOf']; rfl
  · show c.base + BitVec.ofInt 64 _ = c.base + BitVec.ofNat 64 _
    rw [BitVec.ofInt_natCast]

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

variable [Host] {code : List Directive} {K : DispSite} {rs : List (Reg64 × Sym)} {k : Nat}
  {c : Call} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
  {st0 : MachineState} {W : BitVec 64 → Prop} {lines : Nat → BitVec 64 × Nat} {bl : List Region}
  {σc : RtState} {n : Nat}

/-- A frame byte is the call's stack. -/
theorem frame_scratch (he : Entry c) {q : BitVec 64} (hq : InRange c.base 2016 q) :
    scratchRet c.m0 c.n q := by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
  exact he.frame_stack hj

/-- **The head's leaves**: from the head's data `d` (the run there), a state that a leaf passing
`leafOk` describes has RSP region `0`'s `16`, `PubKeep`, the pool's memory kept and the registers
`rs`. -/
theorem leaf_post (he : Entry c) {d : MachineData}
    (hrun : RunAt c lines bl (sp1 c) σc d) (hdf : d.df = false)
    (hit : K.itS.eval (DispSite.headEnv c d) = c.X.it) (hwf : (DispSite.headEnv c d).WFRo)
    {S : SState} (hok : leafOk K rs S = true) {d' : MachineData}
    (hm : Match (DispSite.headEnv c d) S d') :
    rspOf d' = c.base + 16#64 ∧ d'.df = false ∧ PubKeep K c K.hslots d d'.dmem ∧
      (∀ q, 2 ≤ c.X.T → PoolMem c.X.p c.X.wp c.X.T d.dmem q → d'.dmem.get? q = d.dmem.get? q) ∧
      ∀ r ∈ rs, reg d' r.1 = r.2.eval (DispSite.headEnv c d) := by
  simp only [leafOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
  obtain ⟨⟨⟨⟨⟨hrsp, hwi⟩, hwit⟩, hfw⟩, hsl⟩, hrs⟩ := hok
  set env := DispSite.headEnv c d with henv
  have hb0 : env.regions[0]? = some (c.base, 2016) := rfl
  have hb1 : env.regions[1]? = some (c.X.it, 1) := rfl
  have hdisp := hrun.disp
  have hS0 : ∀ q, InRange c.base 2016 q → ¬ c.X.Shared lines d.dmem q := fun q hq ↦
    hrun.stackX q (.inl (frame_scratch he hq))
  -- Off the frame and `IN_TASK`, memory is the head's.
  have hout : ∀ q, ¬ InRange c.base 2016 q → q ≠ c.X.it → d'.dmem.get? q = d.dmem.get? q :=
    fun q h0 h1 ↦ get?_of_unwritten hm hwf hwi fun r hr b sz hb hin ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [hb0] at hb; cases hb; exact h0 hin
      · rw [hb1] at hb; cases hb; exact h1 (ProverX64V3Clmul.Runtime.eq_of_inRange_one hin)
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
    have := hm.mem 0 c.base 2016 hb0 j hj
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
    cases hv : s.2.2.sym K with
    | none => rw [hv] at hwr; cases hwr
    | some v =>
      rw [hv] at hwr
      have hb := hm.bytesAt_write hb0 hle (wroteAt_get hwr)
      have := wordAt_of_bytesAt' hb (by
        rcases hw8 with h8 | hz
        · rw [h8]; exact (v.eval env).isLt
        · rw [hz] at hv; simp only [DVal.sym, Option.some.injEq] at hv; subst hv
          show (BitVec.ofNat 64 0).toNat < _
          simp)
      rwa [DVal.sym_eval hit hv] at this
  · refine hout q (fun h0 ↦ hS0 q h0 (.inl (.inl ⟨hT, hq⟩))) fun h1 ↦ ?_
    subst h1
    exact (hdisp.pool hT).itApart hq

/-- **The head**: from `AtHead`, `IN_TASK` clear and `TOPOLOGY` initialized, to the inline path
(fewer than two tasks or threads) or `POOL`'s test. -/
theorem head_step (H : HeadCode code K rs) (hp : Placed code k) (he : Entry c) {st : MachineState}
    (h : AtHead K k c A P g st0 W lines bl σc n st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtInl K k c rs st.data st' ∨
      AtPool H k c n st.data st') st := by
  have hrun := h.away.run
  have hdisp := hrun.disp
  have hpub := hdisp.pub
  obtain ⟨perf, eff, hperf, heff, hTT, hT1⟩ := ProverX64V3Clmul.Runtime.TopologyAt.counts hpub.topo
  set env := DispSite.headEnv c st.data with henv
  have hS0 : ∀ q, InRange c.base 2016 q → ¬ c.X.Shared lines st.data.dmem q := fun q hq ↦
    hrun.stackX q (.inl (frame_scratch he hq))
  have hitS : c.X.Shared lines st.data.dmem c.X.it :=
    .inr (.inl (.inr (.inl (ProverX64V3Clmul.Mle.FillTab.inRange_self _))))
  have hstS : ∀ i < topoBytes,
      c.X.Shared lines st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 i) := fun i hi ↦
    .inr (.inl (.inl (.inl (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi))))
  have hfc := he.frame_clean
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env)
      ⟨⟨fun i hi ↦ h.away.kept _ (h.away.at0.kept _ (hfc.2.1 i hi)), hfc.1⟩,
        ⟨hpub.inTask.1, c.X.it.isLt⟩,
        ⟨ProverX64V3Clmul.Runtime.TopologyAt.mapped hpub.topo, hpub.topoNw⟩, trivial⟩ ?_
    have h01 : Apart c.base 2016 c.X.it 1 := apart_of_not_inRange (by decide) (by decide)
      fun i hi hin ↦ by
        obtain rfl : i = 0 := by omega
        rw [add_ofNat_zero] at hin
        exact hS0 _ hin hitS
    have h02 : Apart c.base 2016 (addrOf topologyLabel) topoBytes :=
      apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ hS0 _ hin (hstS i hi)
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
  have c_n := H.cN_eval env n h.nLt h.cnt
  have c_T := H.cT_eval env perf eff hLp hLe
  obtain ⟨ok2, ok3, ok4⟩ := H.ok
  have hit := h.it
  have hdf := h.away.df
  have inl : ∀ {S : SState} {st' : MachineState}, leafOk K rs S = true → Match env S st'.data →
      st'.pc = Host.addrOf (k + K.inl) → AtInl K k c rs st.data st' := fun hok hm hpc ↦ by
    obtain ⟨g1, g2, g3, g4, g5⟩ := leaf_post he hrun hdf hit hwf hok hm
    exact ⟨hpc, g1, g2, g3, g4, g5⟩
  refine walk_then hp H.wH hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ h.pc hm0
    ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_it] at hc1; cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_topo] at hc1; cases hc1
  · rintro st' ⟨hm', -, hpc'⟩
    exact .done _ (.inl (inl ok2 hm' hpc'))
  · rintro st' ⟨hm', -, hpc'⟩
    exact .done _ (.inl (inl ok3 hm' hpc'))
  · rintro st' ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    rw [c_T] at hc1
    rw [c_n] at hc2
    have h1 := of_decide_eq_false hc1
    have h2 := of_decide_eq_false hc2
    obtain ⟨g1, g2, g3, g4, g5⟩ := leaf_post he hrun hdf hit hwf ok4 hm'
    have hle : (eff + perf) % 2 ^ 64 ≤ eff + perf := Nat.mod_le _ _
    exact .done _ (.inr ⟨hpc', by omega, by omega, g1, g2, g3, g4, g5⟩)

end

end

end ProverX64V3Clmul.KeccakGkr.Prove
