module

public import X86.Cfg.ConcPool

/-!
# The pool's protocol: its shared words and each thread's control point

`stable_parallel`'s pool (commit 3d9e9a750d: `dispatch`, `worker_main`) as a transition system, one action per access
of the binary to a shared word (`pool-proof-plan.md`, section 2), for one dispatch of `n` tasks with `T` threads
(`NUM_THREADS`, read-only). The binary's instruction-level proof refines it; this model carries the invariant
(`PoolInv`) and the termination argument (`PoolLive`).

**Shared state** (`PS`): `counter`, the dispatchers' `lock`, `started`, whether the job words hold this dispatch's
job (`jobCur`), the dispatcher's control point, the workers in spawn order, and the ghost list of ranges whose task
ran (`done`). `published`'s value enters only through each worker's `cur` (its `seen` is `published`; otherwise it is
one behind), `sleeping` and `running` only as counts of workers (`PS.sleeping`, `PS.running`): the words equal them.

**Merged accesses** (the refinement stutters over them): the job's words, `counter = 0` and `running = T - 1` into
`publish` (no thread reads them in between); the five loads of `pickup` (stable until the worker's `fin`); the attr
calls around `pthread_create` into `spawn` (they touch only the dispatcher's stack); a claim's batch arithmetic (any
batch `b >= 1`; the tiling does not depend on it); `release`'s `xchg` of the panic slot (always null: panics abort).

**The machine** (`pstep`), as `ConcState.cstep`: the scheduler is adversarial; some thread must be enabled, and every
action of every enabled thread must lead to the goal. A blocked thread (`blocked`, `blockedR`) runs again only when
woken. A futex wait (`wait`, `waitR`) may instead return at once, spending one unit of the threads' common
spurious-wake-up budget (`budget`, the sum of the threads' `Thread.spur`); a new worker brings any budget.
-/

namespace X86.Conc.Pool

@[expose] public section

/-- `SPIN_LIMIT`. -/
def spinLimit : Nat := 4096

/-- A worker's control point. -/
inductive WPh where
  /-- Between `pthread_create` and the loop: `start`, the prologue, `IN_TASK = 1`, `seen = 0`. -/
  | boot
  /-- `spin_while` with `b` loads of `published` left. -/
  | spin (b : Nat)
  /-- The sleep loop's load of `published`. -/
  | check
  /-- `lock incl sleeping`. -/
  | inc
  /-- The futex wait on `published`. -/
  | wait
  /-- Blocked in it. -/
  | blocked
  /-- `lock decl sleeping`. -/
  | dec
  /-- `seen = published` and the job's four words. -/
  | pickup
  /-- The drain's load of `counter`. -/
  | observe
  /-- `lock xadd` of the batch `b` on `counter`. -/
  | claim (b : Nat)
  /-- The task over `s..e`, one atomic step (`ConcPool.TileEvent`). -/
  | task (s e : Nat)
  /-- `lock decl running`. -/
  | fin
  /-- The futex wake on `running`. -/
  | wakeR
  deriving DecidableEq

/-- A worker: its control point, and whether its `seen` is `published` (`cur`) or one behind. -/
structure Wk where
  ph : WPh
  cur : Bool
  deriving DecidableEq

/-- The dispatcher's control point. -/
inductive DPh where
  /-- The load of `NUM_THREADS`: inline when `T <= 1 || n <= 1`. -/
  | entry
  /-- The task over `0..n` on the dispatcher, if `n > 0`. -/
  | inlineTask
  /-- `lock cmpxchg` of the lock from 0 to 1, then the load of `started`. -/
  | lockAcq
  /-- `k` workers left to spawn. -/
  | spawn (k : Nat)
  /-- `started = true`. -/
  | setStarted
  /-- The job, `counter = 0`, `running = T - 1`, then `lock incl published`. -/
  | publish
  /-- The load of `sleeping`. -/
  | wakeCheck
  /-- The futex wake on `published`. -/
  | wakeP
  | observe
  | claim (b : Nat)
  | task (s e : Nat)
  /-- The spin on `running`, `b` loads left. -/
  | spinR (b : Nat)
  /-- The wait loop's load of `running`. -/
  | checkR
  /-- The futex wait on `running`, expecting `r`. -/
  | waitR (r : Nat)
  /-- Blocked in it. -/
  | blockedR
  /-- `xchg` of the panic slot and of the lock. -/
  | release
  /-- Returned. -/
  | done
  deriving DecidableEq

/-- The pool's shared state. -/
structure PS where
  counter : Nat
  lock : Nat
  started : Bool
  jobCur : Bool
  d : DPh
  ws : List Wk
  done : List (Nat × Nat)
  /-- The spurious wake-ups the threads have left. -/
  budget : Nat

/-- Idle control points: between jobs. -/
def WPh.idle : WPh → Bool
  | .boot | .spin _ | .check | .inc | .wait | .blocked | .dec | .wakeR => true
  | _ => false

/-- The drain and `fin`: running a job. -/
def WPh.work : WPh → Bool
  | .observe | .claim _ | .task _ _ | .fin => true
  | _ => false

/-- Counted in `sleeping`. -/
def WPh.sleep : WPh → Bool
  | .wait | .blocked | .dec => true
  | _ => false

/-- The range of a pending task. -/
def WPh.task? : WPh → Option (Nat × Nat)
  | .task a e => some (a, e)
  | _ => none

/-- From `publish` to `release`. -/
def DPh.post : DPh → Bool
  | .wakeCheck | .wakeP | .observe | .claim _ | .task _ _ | .spinR _ | .checkR | .waitR _ | .blockedR | .release =>
    true
  | _ => false

/-- Holding the lock. -/
def DPh.locked : DPh → Bool
  | .spawn _ | .setStarted | .publish => true
  | d => d.post

/-- Past its drain. -/
def DPh.drained : DPh → Bool
  | .spinR _ | .checkR | .waitR _ | .blockedR | .release => true
  | _ => false

/-- The range of a pending task. -/
def DPh.task? : DPh → Option (Nat × Nat)
  | .task a e => some (a, e)
  | _ => none

/-- A worker that has not yet run `fin` for the current job: one behind, or in its drain. -/
def Wk.owes (w : Wk) : Bool := !w.cur || w.ph.work

/-- `sleeping`: workers between `lock incl sleeping` and `lock decl sleeping`. -/
def PS.sleeping (s : PS) : Nat := s.ws.countP fun w ↦ w.ph.sleep

/-- `running`: workers that have not run `fin` for the current job. -/
def PS.running (s : PS) : Nat := s.ws.countP Wk.owes

/-- A wake on `published`: a blocked worker returns from its wait. -/
def wakeW (w : Wk) : Wk := if w.ph = .blocked then { w with ph := .dec } else w

/-- `published` moved: the worker is one behind. -/
def staleW (w : Wk) : Wk := { w with cur := false }

/-- The ranges whose task is pending. -/
def pend (s : PS) : List (Nat × Nat) := s.d.task?.toList ++ s.ws.filterMap fun w ↦ w.ph.task?

/-! ## Actions -/

/-- **A worker's action**: `w` becomes `w'`, the rest of the machine `s'` (its worker list ignored). -/
def wNext (n : Nat) (s : PS) (w w' : Wk) (s' : PS) : Prop :=
  match w.ph with
  | .boot => w' = ⟨.spin spinLimit, w.cur⟩ ∧ s' = s
  | .spin b => w' = ⟨if w.cur = false ∨ b ≤ 1 then .check else .spin (b - 1), w.cur⟩ ∧ s' = s
  | .check => w' = ⟨if w.cur then .inc else .pickup, w.cur⟩ ∧ s' = s
  | .inc => w' = ⟨.wait, w.cur⟩ ∧ s' = s
  | .wait =>
    w' = ⟨if w.cur then .blocked else .dec, w.cur⟩ ∧ s' = s ∨
      0 < s.budget ∧ w' = ⟨.dec, w.cur⟩ ∧ s' = { s with budget := s.budget - 1 }
  | .blocked => False
  | .dec => w' = ⟨.check, w.cur⟩ ∧ s' = s
  | .pickup => w' = ⟨.observe, true⟩ ∧ s' = s
  | .observe =>
    (n ≤ s.counter ∧ w' = ⟨.fin, w.cur⟩ ∨ s.counter < n ∧ ∃ b, 1 ≤ b ∧ w' = ⟨.claim b, w.cur⟩) ∧ s' = s
  | .claim b =>
    w' = ⟨if n ≤ s.counter then .fin else .task s.counter (min (s.counter + b) n), w.cur⟩ ∧
      s' = { s with counter := s.counter + b }
  | .task a e => w' = ⟨.observe, w.cur⟩ ∧ s' = { s with done := s.done ++ [(a, e)] }
  | .fin => w' = ⟨if s.running ≤ 1 then .wakeR else .spin spinLimit, w.cur⟩ ∧ s' = s
  | .wakeR => w' = ⟨.spin spinLimit, w.cur⟩ ∧ s' = { s with d := if s.d = .blockedR then .checkR else s.d }

/-- **The dispatcher's action.** -/
def dNext (n T : Nat) (s s' : PS) : Prop :=
  match s.d with
  | .entry => s' = { s with d := if T ≤ 1 ∨ n ≤ 1 then .inlineTask else .lockAcq }
  | .inlineTask => s' = { s with d := .done, done := if n = 0 then s.done else s.done ++ [(0, n)] }
  | .lockAcq => s.lock = 0 ∧ s' = { s with lock := 1, d := if s.started then .publish else .spawn (T - 1) }
  | .spawn k => ∃ b, s' = if k = 0 then { s with d := .setStarted }
      else { s with ws := s.ws ++ [⟨.boot, true⟩], d := .spawn (k - 1), budget := s.budget + b }
  | .setStarted => s' = { s with started := true, d := .publish }
  | .publish => s' = { s with jobCur := true, counter := 0, ws := s.ws.map staleW, d := .wakeCheck }
  | .wakeCheck => s' = { s with d := if s.sleeping = 0 then .observe else .wakeP }
  | .wakeP => s' = { s with ws := s.ws.map wakeW, d := .observe }
  | .observe =>
    n ≤ s.counter ∧ s' = { s with d := .spinR spinLimit } ∨ s.counter < n ∧ ∃ b, 1 ≤ b ∧ s' = { s with d := .claim b }
  | .claim b =>
    s' = { s with
      counter := s.counter + b
      d := if n ≤ s.counter then .spinR spinLimit else .task s.counter (min (s.counter + b) n) }
  | .task a e => s' = { s with done := s.done ++ [(a, e)], d := .observe }
  | .spinR b => s' = { s with d := if s.running = 0 ∨ b ≤ 1 then .checkR else .spinR (b - 1) }
  | .checkR => s' = { s with d := if s.running = 0 then .release else .waitR s.running }
  | .waitR r =>
    s' = { s with d := if s.running = r then .blockedR else .checkR } ∨
      0 < s.budget ∧ s' = { s with d := .checkR, budget := s.budget - 1 }
  | .blockedR => False
  | .release => s' = { s with lock := 0, d := .done }
  | .done => False

/-- A thread: the dispatcher, or the worker at a position of the spawn order. -/
inductive Tid where
  | disp
  | wk (k : Nat)

/-- Thread `i` can run. -/
def Enabled (s : PS) : Tid → Prop
  | .disp => s.d ≠ .blockedR ∧ s.d ≠ .done
  | .wk k => ∃ w, s.ws[k]? = some w ∧ w.ph ≠ .blocked

/-- Thread `i`'s actions. -/
def Act (n T : Nat) (s : PS) : Tid → PS → Prop
  | .disp, s' => dNext n T s s'
  | .wk k, s'' => ∃ l₁ w l₂ w' s', s.ws = l₁ ++ w :: l₂ ∧ l₁.length = k ∧ wNext n s w w' s' ∧
      s'' = { s' with ws := l₁ ++ w' :: l₂ }

/-- **One step of the protocol**, the scheduler adversarial. -/
def pstep (n T : Nat) (s : PS) (P : PS → Prop) : Prop :=
  (∃ i, Enabled s i) ∧ ∀ i, Enabled s i → ∀ s', Act n T s i s' → P s'

end

end X86.Conc.Pool
