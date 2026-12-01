module

public import X86.Cfg.PoolRelDefs
public import X86.Cfg.PoolCompose

/-!
# The pool's refinement relation

`RelP c x ps a f`: the two-phase machine's state `x` (machine, ghost, busy flags) runs the pool's protocol state `ps`
(`PoolProto.PS`) for the dispatch `c`, with the dispatch's extra state `a` (`Aux`: the workers, `published`'s value,
each thread's position, the ranges each thread holds, the run of each range done) and the pending local runs `f`
(by thread).

* **Words** (`Words`): the pool's words are the protocol's (`counter`, the lock, `sleeping`, `running`, `started`,
  `published`, the job when current), except inside `publish`, where the dispatcher's position says which of its
  stores (the job, `counter = 0`, `running = T - 1`) are done; the panic slot null; `NUM_THREADS` is `T`.
* **Ghost** (`GhostOk`): the pool's bytes `shared`, `NUM_THREADS` `ro`, the inputs (`movIn`) `ro` while the
  dispatcher holds the lock and else its own, the outputs the dispatcher's outside `publish`..`release` and else
  `shared` or held by the thread that claimed their range (`hold`); each worker's stack and TLS its own, the
  dispatcher's window, `IN_TASK` and `errno` its own; unmapped bytes `free`, no byte of data memory `free`, and outside
  the lock every other one the dispatcher's (`cls`); only the dispatcher dirty, inside `publish` past the load of
  `started`.
* **Threads**: the dispatcher and the workers in spawn order, no other; each running, or blocked in the futex wait
  its control point is; the budget the sum of their spurious wake-ups; per thread a pending run (`RunOk`: its local
  state, the site of its control point and position, a derivation reaching it) unless it is inside a task (busy).
* **The join** (`JoinOk`): each range done has a run, its outputs and new blocks in memory, its new bytes fresh at the
  dispatch entry and apart from other ranges'; the inputs and the registry as at the entry.
* **Local writes**: the bytes the threads' local steps write (`dW`, `wW`) are no input, output nor any range's new byte;
  the outputs of the ranges not done are as at the entry; each worker's stack is aligned and does not wrap.
* **Workers' bytes**: a worker outside its drain owns only its stack and TLS (`wOwn`); only the dispatcher and the
  workers own bytes (`ownT`).
* **Counts**: a claimed batch is at most 4096, and `counter` plus 4096 per pending claim stays within `n + 4096 T`.

`IdleOwn`: the idle pool with the owners between dispatches (`EntryOwn`), the ghost a dispatch starts from and returns
with. `PoolModel` (`poolM`): the idle pool (`IdleP`, ghost-free: each worker current, idle, at a site or on a run
over its own bytes), its bytes (`usesOf`). The entry ghost (`entryG`). The measure (`stut`, `ltM`) and the invariant
`eventually_runs` takes (`I`).
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW

@[expose] public section

/-- **A dispatch's extra state**: the workers in spawn order, `published`'s value, the dispatcher's position and each
worker's (by index), the ranges each thread holds (by thread), each range's run. -/
structure Aux where
  ws : List WkD
  pub : Nat
  qd : Nat
  qw : Nat → Nat
  hold : Nat → List (Nat × Nat)
  runs : Nat × Nat → MachineData × MachineData

/-- A worker's control point is `claim`. -/
def wClaim : WPh → Bool
  | .claim _ => true
  | _ => false

/-- The dispatcher's control point is `claim`. -/
def dClaim : DPh → Bool
  | .claim _ => true
  | _ => false

/-- Threads whose next action is a claim. -/
def claimers (ps : PS) : Nat := (if dClaim ps.d then 1 else 0) + ps.ws.countP fun w ↦ wClaim w.ph

/-- The spurious wake-ups the threads `l` have left. -/
def spurSum (σ : CState) (l : List Nat) : Nat := (l.map fun j ↦ ((σ.threads j).map Thread.spur).getD 0).sum

section

variable [Host]

/-- The dispatcher's bytes: its stack window, its `IN_TASK` byte and `errno`. -/
def dRegion (c : Ctx) (p : BitVec 64) : Prop :=
  InRange (stackWin c.D c.m0) (c.D + 8) p ∨ p = inTaskOf c.m0.regs.fsBase.toBitVec ∨
    c.errno c.m0.regs.fsBase.toBitVec p

/-- What the dispatcher's local steps and calls write: its window below the return address, its `IN_TASK` byte and
`errno`. -/
def dW (c : Ctx) (p : BitVec 64) : Prop :=
  InRange (stackWin c.D c.m0) c.D p ∨ p = inTaskOf c.m0.regs.fsBase.toBitVec ∨
    c.errno c.m0.regs.fsBase.toBitVec p

/-- The dispatcher's run state: blocked in the wait on `running` at `blockedR`. -/
def dStatus (d : DPh) : Status := if d = .blockedR then .futexWait (poolA 60) else .run

/-- A worker's run state: blocked in the wait on `published` at `blocked`. -/
def wStatus (ph : WPh) : Status := if ph = .blocked then .futexWait (poolA 52) else .run

/-- The pool's bytes for the main thread's `%fs` base `fs0` and the workers `ws`: the pool's words, the main thread's
`IN_TASK` and `errno`, each worker's stack and TLS. -/
def usesOf (e : Env) (fs0 : BitVec 64) (ws : List WkD) (p : BitVec 64) : Prop :=
  poolB p ∨ p = inTaskOf fs0 ∨ e.errno fs0 p ∨ ∃ d ∈ ws, wRegion e d p

/-- **The pool's words.** -/
structure Words (c : Ctx) (ps : PS) (a : Aux) (m : DataMem) : Prop where
  lock : wordIs m 48 4 ps.lock
  pub : wordIs m 52 4 (a.pub % 2 ^ 32)
  sleeping : wordIs m 56 4 ps.sleeping
  started : wordIs m 64 1 (if ps.started then 1 else 0)
  panic : wordIs m 40 8 0
  counter : wordIs m 32 8 (if ps.d = .publish ∧ 94 < a.qd then 0 else ps.counter)
  running : wordIs m 60 4 (if ps.d = .publish ∧ 96 < a.qd then c.T - 1 else ps.running)
  fn : ps.jobCur = true ∨ (ps.d = .publish ∧ 90 < a.qd) → wordIs m 0 8 c.F.fn.toBitVec.toNat
  data : ps.jobCur = true ∨ (ps.d = .publish ∧ 91 < a.qd) → wordIs m 8 8 c.F.data.toNat
  n : ps.jobCur = true ∨ (ps.d = .publish ∧ 92 < a.qd) → wordIs m 16 8 c.F.n
  thr : ps.jobCur = true ∨ (ps.d = .publish ∧ 93 < a.qd) → wordIs m 24 8 c.T
  num : Mem.loadInt m numThreadsAddr 8 = some (c.T : Int)
  unpub : ps.started = false → a.pub % 2 ^ 32 = 0

/-- **The inputs that change owner**: inputs that were data memory at the entry, outside `NUM_THREADS`. -/
def movIn (c : Ctx) (p : BitVec 64) : Prop :=
  c.F.ro c.m0 p ∧ (c.m0.dmem.get? p).isSome ∧ ¬ InRange numThreadsAddr 8 p

/-- **The ownership ghost.** -/
structure GhostOk (c : Ctx) (ps : PS) (a : Aux) (σ : CState) (g : Ghost) : Prop where
  pool : ∀ p, poolB p → g.own p = .shared
  num : ∀ p, InRange numThreadsAddr 8 p → g.own p = .ro
  /-- The inputs `ro` while the dispatcher holds the lock, else its own. -/
  ro : ∀ p, movIn c p → g.own p = if ps.d.locked then .ro else .thread c.i0
  out : ∀ p, c.F.out 0 c.F.n c.m0 p → (σ.mem.get? p).isSome →
    (ps.d.post = true → g.own p = .shared ∨ ∃ j r, r ∈ a.hold j ∧ c.F.out r.1 r.2 c.m0 p ∧ g.own p = .thread j) ∧
    (ps.d.post = false → g.own p = .thread c.i0)
  held : ∀ j r p, r ∈ a.hold j → c.F.out r.1 r.2 c.m0 p → (σ.mem.get? p).isSome → g.own p = .thread j
  wk : ∀ d ∈ a.ws, ∀ p, wRegion c.toEnv d p → g.own p = .thread d.tid
  disp : ∀ p, dRegion c p → g.own p = .thread c.i0
  free : ∀ p, σ.mem.get? p = none → g.own p = .free
  dirty : ∀ j, g.dirty j = true → j = c.i0 ∧ ps.d = .publish ∧ a.qd ≠ 34
  /-- No byte of data memory `free`; outside the lock, every one off the pool's words, `NUM_THREADS` and the workers'
  bytes the dispatcher's. -/
  cls : ∀ p, (σ.mem.get? p).isSome → g.own p ≠ .free ∧ (¬ poolB p → ¬ InRange numThreadsAddr 8 p →
    (∀ d ∈ a.ws, ¬ wRegion c.toEnv d p) → ps.d.locked = false → g.own p = .thread c.i0)

/-- **The ranges the threads hold**: claimed and not yet given back; a pending task's among its thread's. -/
structure HoldOk (c : Ctx) (ps : PS) (a : Aux) : Prop where
  sub : ∀ j r, r ∈ a.hold j → r ∈ ps.done ++ Pool.pend ps
  pre : ps.d.post = false → ∀ j, a.hold j = []
  wk : ∀ (k : Nat) (d : WkD) (w : Wk), a.ws[k]? = some d → ps.ws[k]? = some w → a.hold d.tid ≠ [] → w.ph.work = true
  task : ∀ (k : Nat) (d : WkD) (w : Wk) s e, a.ws[k]? = some d → ps.ws[k]? = some w → w.ph = .task s e →
    (s, e) ∈ a.hold d.tid
  dtask : ∀ s e, ps.d = .task s e → (s, e) ∈ a.hold c.i0
  other : ∀ j, j ≠ c.i0 → (∀ d ∈ a.ws, d.tid ≠ j) → a.hold j = []

/-- **The join so far**: each range done has a run in memory, its new bytes fresh and apart from other ranges'; the
inputs and the registry as at the entry. -/
structure JoinOk (c : Ctx) (ps : PS) (a : Aux) (σ : CState) : Prop where
  run : ∀ r ∈ ps.done, TaskView c.F r.1 r.2 c.m0 (a.runs r).1 ∧ c.F.post r.1 r.2 (a.runs r).1 (a.runs r).2 ∧
    ∀ p, c.F.out r.1 r.2 c.m0 p ∨ ((a.runs r).1.dmem.get? p = none ∧ ((a.runs r).2.dmem.get? p).isSome) →
      σ.mem.get? p = (a.runs r).2.dmem.get? p
  fresh : ∀ r ∈ ps.done, ∀ p, (a.runs r).1.dmem.get? p = none → ((a.runs r).2.dmem.get? p).isSome →
    c.m0.dmem.get? p = none
  apart : ∀ r ∈ ps.done, ∀ r' ∈ ps.done, r ≠ r' → ∀ p, (a.runs r).1.dmem.get? p = none →
    ((a.runs r).2.dmem.get? p).isSome → ¬ ((a.runs r').1.dmem.get? p = none ∧ ((a.runs r').2.dmem.get? p).isSome)
  ro : ∀ p, c.F.ro c.m0 p → σ.mem.get? p = c.m0.dmem.get? p
  live : ∀ q, σ.live q ≠ c.L0 q → c.m0.dmem.get? q = none

/-- **A thread's pending run**, `goal` the site of its control point and position: not busy, a run from its local
state reaching the site; busy (inside a task), no run, at the site (the task's entry). -/
def RunOk (e : Env) (σ : CState) (g : Ghost) (busy : Nat → Bool) (f : Nat → Option Run) (j : Nat) (t : Thread)
    (goal : MachineState → Prop) (W : BitVec 64 → Prop) (fr : MachineState → Prop) : Prop :=
  (busy j = false → ∃ r, f j = some r ∧ r.s = locOf σ g j t ∧ r.goal = goal ∧ r.W = W ∧ r.fr = fr ∧ fr r.s ∧
    Eventually (lstep e) Run.at r) ∧
  (busy j = true → f j = none ∧ goal (locOf σ g j t))

/-- **The refinement relation.** -/
structure RelP (c : Ctx) (x : DState) (ps : PS) (a : Aux) (f : Nat → Option Run) : Prop where
  words : Words c ps a x.1.1.mem
  len : a.ws.length = ps.ws.length
  nodup : (c.i0 :: a.ws.map WkD.tid).Nodup
  disp : ∃ t, x.1.1.threads c.i0 = some t ∧ t.status = dStatus ps.d ∧
    RunOk c.toEnv x.1.1 x.1.2 x.2 f c.i0 t (dGoal c ps.d a.qd) (dW c) fun _ ↦ True
  wk : ∀ (k : Nat) (d : WkD) (w : Wk), a.ws[k]? = some d → ps.ws[k]? = some w → ∃ t, x.1.1.threads d.tid = some t ∧
    t.status = wStatus w.ph ∧ RunOk c.toEnv x.1.1 x.1.2 x.2 f d.tid t (wGoal c d (seenOf a.pub w) w.ph (a.qw k))
      (wW c.toEnv d) (wFr c.toEnv d)
  none : ∀ j, j ≠ c.i0 → (∀ d ∈ a.ws, d.tid ≠ j) → x.1.1.threads j = none ∧ f j = none ∧ x.2 j = false
  budget : ps.budget = spurSum x.1.1 (c.i0 :: a.ws.map WkD.tid)
  busyD : x.2 c.i0 = true → (∃ s e, ps.d = .task s e) ∨ (ps.d = .inlineTask ∧ 0 < c.F.n)
  busyW : ∀ (k : Nat) (d : WkD) (w : Wk), a.ws[k]? = some d → ps.ws[k]? = some w → x.2 d.tid = true →
    ∃ s e, w.ph = .task s e
  ghost : GhostOk c ps a x.1.1 x.1.2
  hold : HoldOk c ps a
  join : JoinOk c ps a x.1.1
  claimB : ∀ b, (ps.d = .claim b ∨ ∃ w ∈ ps.ws, w.ph = .claim b) → b ≤ 4096
  ctrLt : ps.counter < 2 ^ 64
  ctr : ps.d.post = true → ps.counter + 4096 * claimers ps ≤ c.F.n + 4096 * c.T
  mapped : ∀ p, (c.m0.dmem.get? p).isSome → (x.1.1.mem.get? p).isSome
  frame : ∀ p, (c.m0.dmem.get? p).isSome → ¬ c.F.out 0 c.F.n c.m0 p → ¬ InRange (stackWin c.D c.m0) c.D p →
    ¬ usesOf c.toEnv c.m0.regs.fsBase.toBitVec a.ws p → x.1.1.mem.get? p = c.m0.dmem.get? p
  apartW : ∀ p, (dW c p ∨ ∃ d ∈ a.ws, wW c.toEnv d p) → ∀ r ∈ ps.done, ¬ (c.F.out r.1 r.2 c.m0 p ∨
    ((a.runs r).1.dmem.get? p = Option.none ∧ ((a.runs r).2.dmem.get? p).isSome))
  newW : ∀ d ∈ a.ws, d ∈ c.ws0 ∨ ∀ p, wRegion c.toEnv d p → c.m0.dmem.get? p = Option.none
  wOut : ∀ p, (dW c p ∨ ∃ d ∈ a.ws, wW c.toEnv d p) → ¬ c.F.ro c.m0 p ∧ ¬ c.F.out 0 c.F.n c.m0 p
  outKeep : ∀ p, c.F.out 0 c.F.n c.m0 p → (∀ r ∈ ps.done, ¬ c.F.out r.1 r.2 c.m0 p) →
    x.1.1.mem.get? p = c.m0.dmem.get? p
  wStk : ∀ d ∈ a.ws, d.sp.toNat % 16 = 8 ∧ c.stk ≤ d.sp.toNat ∧ d.sp.toNat + 8 ≤ 2 ^ 64 ∧
    ∀ p, InRange (d.sp - BitVec.ofNat 64 c.stk) (c.stk + 8) p →
      ¬ InRange (d.fs - BitVec.ofNat 64 c.img.length) c.img.length p
  /-- A worker outside its drain owns only its bytes (a task's new bytes go back to `shared` at `fin`). -/
  wOwn : ∀ (k : Nat) (d : WkD) (w : Wk), a.ws[k]? = some d → ps.ws[k]? = some w → w.ph.work = false →
    ∀ p, x.1.2.own p = .thread d.tid → wRegion c.toEnv d p
  /-- Only the dispatcher and the workers own bytes. -/
  ownT : ∀ p j, x.1.2.own p = .thread j → j = c.i0 ∨ ∃ d ∈ a.ws, d.tid = j

/-! ## The measure -/

/-- **Stuttering sites left**, over the dispatcher and the workers; a busy thread's task entry is done. -/
def stut (c : Ctx) (ps : PS) (a : Aux) (busy : Nat → Bool) : Nat :=
  (if busy c.i0 then 0 else stutD ps.d a.qd) +
    ((List.range ps.ws.length).map fun k ↦ match a.ws[k]?, ps.ws[k]? with
      | some d, some w => if busy d.tid then 0 else stutW w.ph (a.qw k)
      | _, _ => 0).sum

/-- The measure's order: the protocol's (`Lt3`), then the stuttering sites left. -/
def ltM (p q : (Nat × Nat × Nat) × Nat) : Prop := Lt3 p.1 q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2)

omit [Host] in
theorem ltM_wf : WellFounded ltM :=
  Subrelation.wf (fun h ↦ Prod.lex_def.2 h) (Prod.lex ⟨Lt3, lt3_wf⟩ Nat.lt_wfRel).wf

/-- **The invariant `eventually_runs` takes**: a protocol state with the pool's invariant, related, measured. -/
def I (c : Ctx) (x : DState) (m : (Nat × Nat × Nat) × Nat) (f : Nat → Option Run) : Prop :=
  ∃ ps a, Inv c.F.n c.T ps ∧ RelP c x ps a f ∧ m = (μ c.F.n c.T ps, stut c ps a x.2)

/-! ## The idle pool -/

/-- **The idle pool**, ghost-free: the words (unlocked, `published` `pub`, `sleeping` the sleepers, `running` 0, the
panic slot null), `NUM_THREADS` some count of at most `2^32`, `started` a flag (once set, the workers number
`NUM_THREADS - 1`; before, none and `published` 0), the main thread running with `IN_TASK` clear, its `IN_TASK` and
`errno` in no worker's bytes, each worker current and idle on a run over its bytes (`wRegion`) to its site (a context
`c` with this environment: idle sites read none of the job), no other thread; each worker's initial RSP aligned, its
stack not wrapping, its bytes data memory and apart from `POOL`,
`NUM_THREADS` and the other workers'. -/
structure IdleP (e : Env) (σ : CState) (ws : List WkD) (wk : List Wk) (pub : Nat) (qw : Nat → Nat) : Prop where
  len : ws.length = wk.length
  nodup : (e.i0 :: ws.map WkD.tid).Nodup
  lock : wordIs σ.mem 48 4 0
  pubW : wordIs σ.mem 52 4 (pub % 2 ^ 32)
  sleeping : wordIs σ.mem 56 4 (wk.countP fun w ↦ w.ph.sleep)
  running : wordIs σ.mem 60 4 0
  panic : wordIs σ.mem 40 8 0
  counter : ∃ v, v < 2 ^ 64 ∧ wordIs σ.mem 32 8 v
  /-- `NUM_THREADS` `T`, `started` `st`: once started, `T - 1` workers; before, none and `published` 0. -/
  num : ∃ (T : Nat) (st : Bool), T ≤ 2 ^ 32 ∧ Mem.loadInt σ.mem numThreadsAddr 8 = some (T : Int) ∧
    wordIs σ.mem 64 1 (if st then 1 else 0) ∧ (st = true → ws.length + 1 = T) ∧
    (st = false → ws = [] ∧ pub % 2 ^ 32 = 0)
  main : ∃ t, σ.threads e.i0 = some t ∧ t.status = .run ∧ σ.mem.get? (inTaskOf t.fs) = some 0 ∧
    ∀ d ∈ ws, ¬ wRegion e d (inTaskOf t.fs) ∧ ∀ p, e.errno t.fs p → ¬ wRegion e d p
  wks : ∀ (k : Nat) (d : WkD) (w : Wk), ws[k]? = some d → wk[k]? = some w → w.cur = true ∧ w.ph.idle = true ∧
    (∀ b, w.ph = .spin b → 1 ≤ b) ∧ ∃ t, σ.threads d.tid = some t ∧ t.status = wStatus w.ph ∧
      ∃ c : Ctx, c.toEnv = e ∧ ∃ r, r.s = t.view (restrictTo σ.mem (wRegion e d)) ∧
        r.goal = wGoal c d (seenOf pub w) w.ph (qw k) ∧ r.W = wW e d ∧ r.fr = wFr e d ∧ wFr e d r.s ∧
        Eventually (lstep e) Run.at r
  none : ∀ j, j ≠ e.i0 → (∀ d ∈ ws, d.tid ≠ j) → σ.threads j = none
  wstk : ∀ d ∈ ws, d.sp.toNat % 16 = 8 ∧ e.stk ≤ d.sp.toNat ∧ d.sp.toNat + 8 ≤ 2 ^ 64 ∧
    ∀ p, InRange (d.sp - BitVec.ofNat 64 e.stk) (e.stk + 8) p →
      ¬ InRange (d.fs - BitVec.ofNat 64 e.img.length) e.img.length p
  wmap : ∀ d ∈ ws, ∀ p, wRegion e d p → (σ.mem.get? p).isSome
  /-- A worker's bytes miss `POOL`, `NUM_THREADS` and every other worker's. -/
  wapart : ∀ d ∈ ws, ∀ p, wRegion e d p → ¬ poolB p ∧ ¬ InRange numThreadsAddr 8 p ∧
    ∀ d' ∈ ws, wRegion e d' p → d'.tid = d.tid

/-- **The pool's bytes, read from the machine**: the pool's words, the main thread's `IN_TASK` and `errno`, and each
other thread's stack and TLS, its initial RSP its RSP plus the depth at its pc (`wFr`). -/
def usesFn (e : Env) (σ : CState) (p : BitVec 64) : Prop :=
  poolB p ∨ (∃ t, σ.threads e.i0 = some t ∧ (p = inTaskOf t.fs ∨ e.errno t.fs p)) ∨
    ∃ j t o, j ≠ e.i0 ∧ σ.threads j = some t ∧ wDepth e t.pc o ∧
      wRegion e ⟨j, rspOf t.cpu + BitVec.ofNat 64 o, t.fs⟩ p

/-- **The pool's model**: idle, and its bytes (`usesFn`). -/
def poolM (e : Env) : PoolModel where
  Inv σ := ∃ ws wk pub qw, IdleP e σ ws wk pub qw
  uses := usesFn e

/-- **The owners between dispatches** for the workers `ws`: the pool's bytes `shared`, `NUM_THREADS` `ro`, each
worker's bytes its own, every other mapped byte the main thread's, unmapped bytes `free`, no thread dirty. -/
def EntryOwn (e : Env) (σ : CState) (g : Ghost) (ws : List WkD) : Prop :=
  (∀ p, (σ.mem.get? p).isSome → (poolB p → g.own p = .shared) ∧ (InRange numThreadsAddr 8 p → g.own p = .ro) ∧
    (∀ d ∈ ws, wRegion e d p → g.own p = .thread d.tid) ∧
    (¬ poolB p → ¬ InRange numThreadsAddr 8 p → (∀ d ∈ ws, ¬ wRegion e d p) → g.own p = .thread e.i0)) ∧
  (∀ p, σ.mem.get? p = none → g.own p = .free) ∧ ∀ j, g.dirty j = false

/-- **The pool between dispatches with its owners**: idle, and the owners between dispatches. -/
def IdleOwn (e : Env) (σ : CState) (g : Ghost) : Prop :=
  ∃ ws wk pub qw, IdleP e σ ws wk pub qw ∧ EntryOwn e σ g ws

/-- **The entry ghost** for the family `F` and the entry registry `R0`: an idle shape whose workers own exactly their
mapped bytes (`EntryOwn`); no zero-sized block, the registry `R0` at the footprint. -/
def entryG (e : Env) (F : TaskFamily) (R0 : MachineData → BitVec 64 → Option Nat) (σ : CState) (t : Thread)
    (g : Ghost) : Prop :=
  ∃ ws wk pub qw, IdleP e σ ws wk pub qw ∧ EntryOwn e σ g ws ∧ (∀ q, σ.live q ≠ some 0) ∧
    ∀ q, (F.ro (dstate σ t) q ∨ F.out 0 F.n (dstate σ t) q) → (σ.mem.get? q).isSome → σ.live q = R0 (dstate σ t) q

end

end

end X86.Conc.Rel
