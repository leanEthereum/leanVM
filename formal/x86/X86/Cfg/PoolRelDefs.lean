module

public import X86.Cfg.ConcLiftR
public import X86.Cfg.PoolLive
public import X86.Cfg.PoolLocal
public import X86.Cfg.PoolSitesW

/-!
# The pool's refinement: local runs, the static context, each thread's sites

Vocabulary of `PoolRel`'s relation between the two-phase machine running the ingested pool code (`dispatch`,
`worker_main`, `os::spawn::start`) and the protocol of `PoolProto`.

* **Runs** (`Run`, `lstep`): between two of its sites a pool thread runs instructions over its own bytes only. A
  pending run is its local state (`locOf`) with the site predicate it runs to (`goal`); `lstep` is Kraken's step at
  a pool-code instruction that is not locked, the predicate carried. `PoolCompose.eventually_runs` consumes the runs'
  derivations.
* **The static environment** (`Env`: the main thread, the oracle's new-thread stack and TLS image, `errno`'s bytes,
  the code's placements) and **a dispatch's context** (`Ctx`: the family, the entry state, `NUM_THREADS`, the stack
  bound, the entry registry).
* **A worker** (`WkD`): its thread, its initial RSP and `%fs` base, its bytes (`wRegion`: the stack block and the TLS
  block `pthread_create` made).
* **Sites** (`wGoal`, `dGoal`): per protocol control point and position (the directive index of the site the thread
  runs to; for an external call, the index of its `callq`), the thread's registers and own bytes there (a booting
  worker's `seen` is 0: `worker_main` clears it). `stutW`, `stutD`: the stuttering sites left before the control
  point's action (job loads, the attr calls, `publish`'s plain stores, `release`'s `xchg` of the panic slot, a task's
  entry).
-/

namespace X86.Conc.Rel

open Std X86.End X86.Conc.Pool X86.Conc.SitesW

@[expose] public section

/-- **A pending local run**: a thread's local state, the predicate of the site it runs to, the bytes it may write,
the frame every state of the run keeps (`fr`: a worker's RSP and `%fs` against its stack and TLS, `wFr`). -/
structure Run where
  s : MachineState
  goal : MachineState → Prop
  W : BitVec 64 → Prop
  fr : MachineState → Prop

/-- The run is at its site. -/
def Run.at (a : Run) : Prop := a.goal a.s

/-- **The static environment**: the main thread (the dispatcher), the oracle's new-thread stack bytes and TLS image,
`errno`'s bytes for a `%fs` base, and where `dispatch`, `worker_main` and `os::spawn::start` are placed. -/
structure Env where
  i0 : Nat
  stk : Nat
  img : List UInt8
  errno : BitVec 64 → BitVec 64 → Prop
  /-- The stack bytes an external call may use below the caller's RSP (the oracle's `stack`). -/
  ostack : Nat
  kd : Nat
  kw : Nat
  ks : Nat

/-- **A worker**: its thread, its RSP at `start` and its `%fs` base. -/
structure WkD where
  tid : Nat
  sp : BitVec 64
  fs : BitVec 64

/-- **A dispatch's context**: the family, the dispatcher's entry state `m0` and registry `L0`, `NUM_THREADS`, the stack
bound of `DispatchPre`, the workers at the entry (`ws0`). -/
structure Ctx extends Env where
  F : TaskFamily
  m0 : MachineData
  L0 : BitVec 64 → Option Nat
  T : Nat
  D : Nat
  ws0 : List WkD

/-- A worker's bytes: the stack block and the TLS block `pthread_create` made. -/
def wRegion (e : Env) (d : WkD) (p : BitVec 64) : Prop :=
  InRange (d.sp - BitVec.ofNat 64 e.stk) (e.stk + 8) p ∨
    InRange (d.fs - BitVec.ofNat 64 e.img.length) e.img.length p

/-- What a worker's local steps write: its stack block and TLS block. -/
def wW (e : Env) (d : WkD) : BitVec 64 → Prop := wRegion e d

/-- `seen` of a worker one behind `published` (`pub`), modulo `2^32`. -/
def behind (pub : Nat) : Nat := (pub + 2 ^ 32 - 1) % 2 ^ 32

/-- A worker's `seen`: `published`, or one behind. -/
def seenOf (pub : Nat) (w : Wk) : Nat := if w.cur then pub % 2 ^ 32 else behind pub

variable [Host]

/-- The pool's code: `dispatch`'s, `worker_main`'s and `start`'s directives. -/
def poolPc (e : Env) (pc : Int64) : Prop :=
  (∃ q, q < 211 ∧ pc = Host.addrOf (e.kd + q)) ∨ (∃ q, q < 105 ∧ pc = Host.addrOf (e.kw + q)) ∨
    ∃ q, q < 4 ∧ pc = Host.addrOf (e.ks + q)

/-- **A local step of a run**: at the pool's code, not locked; Kraken's step writing only the run's bytes `W`, its
outcome in the run's frame `fr`, the site carried. An external entry is a trap (`ExtTraps`), so a step that has an
outcome is no call of the oracle. -/
def lstep (e : Env) (a : Run) (M : Run → Prop) : Prop :=
  poolPc e a.s.pc ∧ lockedAt a.s.pc = false ∧
    step1 Host.exe a.s fun s' ↦ SameOutside a.s.data.dmem s'.data.dmem a.W ∧ a.fr s' ∧ M ⟨s', a.goal, a.W, a.fr⟩

/-! ## Addresses and words -/

/-- `worker_main`'s entry. -/
def wmL : Label := "_RNvCs6Asrera4wPK_15stable_parallel11worker_main"

/-- `worker_main`'s directive `q`. -/
def wA (e : Env) (q : Nat) : Int64 := Host.addrOf (e.kw + q)

/-- `dispatch`'s directive `q`. -/
def dA (e : Env) (q : Nat) : Int64 := Host.addrOf (e.kd + q)

/-- `start`'s entry. -/
def startL : Label := "_RNvNvNtCs6Asrera4wPK_15stable_parallel2os5spawn5start"

/-- A pool word at `off`, `n` bytes, holds `v`. -/
def wordIs (m : DataMem) (off : Int64) (n v : Nat) : Prop := Mem.loadInt m (poolA off) n = some (v : Int)

/-- The pool's bytes: the job (0..32), `counter` (32), the panic slot (40), the lock (48), `published` (52),
`sleeping` (56), `running` (60), `started` (64). -/
def poolB (p : BitVec 64) : Prop := InRange (Labels.label poolL).toBitVec 65 p

/-- The register `r` of a state. -/
def rq (s : MachineState) (r : Reg64) : BitVec 64 := s.data.regs.get64 r

/-- The 8-byte word at `a` of a state's memory. -/
def mq (s : MachineState) (a : BitVec 64) : Option Int := Mem.loadInt s.data.dmem a 8

/-- The `IN_TASK` byte of a thread with `%fs` base `fs`. -/
def inTaskOf (fs : BitVec 64) : BitVec 64 := fs + (Labels.tpoff inTaskLabel).toBitVec

/-- `IN_TASK` holds `v` in the state. -/
def inTaskIs (s : MachineState) (v : UInt8) : Prop :=
  s.data.dmem.get? (inTaskOf s.data.regs.fsBase.toBitVec) = some v

/-- A trap's address by label. -/
def lab (l : Label) : Int64 := Labels.label l

/-! ## A worker's frame -/

/-- How far RSP is below the worker's initial RSP at `worker_main`'s directive `q`: 16 at the entry (`start`'s push
and call), 8 more per push of the prologue, then 72. -/
def wDepthQ (q : Nat) : Nat := if q = 0 then 16 else if q ≤ 8 then 8 + 8 * q else 72

/-- **RSP's depth `o` below a worker's initial RSP at `pc`**: `start` (0, 8 after its push), `worker_main` (`wDepthQ`),
an external entry or a task's entry, called from the loop (80). A static function of the pc for the binary's
placement, where the cases' addresses are distinct. -/
def wDepth (e : Env) (pc : Int64) (o : Nat) : Prop :=
  (pc = lab startL ∧ o = 0) ∨ (∃ q, q ≤ 1 ∧ pc = Host.addrOf (e.ks + q) ∧ o = 0) ∨
    (pc = Host.addrOf (e.ks + 2) ∧ o = 8) ∨ (pc = lab wmL ∧ o = 16) ∨
    (∃ q, q < 105 ∧ pc = Host.addrOf (e.kw + q) ∧ o = wDepthQ q) ∨ (pc = lab "syscall" ∧ o = 80) ∨
    (¬ poolPc e pc ∧ o = 80)

/-- **A worker's frame**: `%fs` its own, RSP its initial RSP less the depth at the pc. Every state of a worker's run
keeps it, so the worker's stack is a function of its registers (`PoolRelCtx.usesFn`). -/
def wFr (e : Env) (d : WkD) (s : MachineState) : Prop :=
  s.data.regs.fsBase.toBitVec = d.fs ∧ ∃ o, wDepth e s.pc o ∧ rq s .rsp = d.sp - BitVec.ofNat 64 o

/-! ## A worker's sites -/

/-- **What a worker keeps at every site**: RSP its frame's, `%fs` its own, DF clear, `IN_TASK` set, `r15 = 1`, `rbx`
its `seen`. `o` is RSP's offset below the frame (8 inside a call). -/
structure WBase (d : WkD) (seen : Nat) (o : Nat) (s : MachineState) : Prop where
  rsp : rq s .rsp = d.sp - BitVec.ofNat 64 (72 + o)
  fs : s.data.regs.fsBase.toBitVec = d.fs
  df : s.data.df = false
  inTask : inTaskIs s 1
  r15 : rq s .r15 = 1#64
  rbx : rq s .rbx = BitVec.ofNat 64 seen

/-- **A worker's frame is in its local memory**: the 80 bytes below its initial RSP (its pushes and a call's return
slot) and its `IN_TASK` byte. -/
def wMap (d : WkD) (s : MachineState) : Prop :=
  Mapped s.data.dmem (d.sp - 80#64) 80 ∧ (s.data.dmem.get? (inTaskOf d.fs)).isSome

/-- The drain's registers: the job's function, data and `n`, and `4T` (`T` at directive 43, before the shift). -/
def wDrain (c : Ctx) (four : Bool) (s : MachineState) : Prop :=
  rq s .r12 = c.F.fn.toBitVec ∧ rq s .r14 = c.F.data ∧ rq s .r13 = BitVec.ofNat 64 c.F.n ∧
    rq s .rbp = BitVec.ofNat 64 (if four then 4 * c.T else c.T)

/-- The futex call's registers: `SYS_futex`, the word, the op, ECX, R8 clear for a wait. -/
def futexRegs (s : MachineState) (a op v : BitVec 64) (wait : Bool) : Prop :=
  rq s .rdi = sysFutex ∧ rq s .rsi = a ∧ rq s .rdx = op ∧ rq s .rcx = v ∧ (wait → rq s .r8 = 0#64)

/-- At an external entry `l`, called from directive `q`'s `callq`: the return address the next directive's. -/
def callAt (l : Label) (ret : Int64) (s : MachineState) : Prop :=
  s.pc = lab l ∧ retOf s.data = ret

/-- **A worker's site** for its control point `ph` and position `q` (`observe`: 39..43 the pickup's job loads and
the first load of `counter`, 55 the drain's), `seen` its `seen`. -/
def wGoal (c : Ctx) (d : WkD) (seen : Nat) (ph : WPh) (q : Nat) (s : MachineState) : Prop :=
  match ph with
  | .boot => s.pc = lab startL ∧ rq s .rsp = d.sp ∧ s.data.regs.fsBase.toBitVec = d.fs ∧ s.data.df = false ∧
      seen = 0
  | .spin b => s.pc = wA c.toEnv 16 ∧ WBase d seen 0 s ∧ rq s .rax = BitVec.ofNat 64 b ∧ b ≤ spinLimit
  | .check => s.pc = wA c.toEnv 35 ∧ WBase d seen 0 s
  | .inc => s.pc = wA c.toEnv 25 ∧ WBase d seen 0 s
  | .wait => callAt "syscall" (wA c.toEnv 33) s ∧ WBase d seen 8 s ∧
      futexRegs s (poolA 52) futexWaitOp (BitVec.ofNat 64 seen) true
  | .blocked | .dec => s.pc = wA c.toEnv 33 ∧ WBase d seen 0 s
  | .pickup => s.pc = wA c.toEnv 38 ∧ WBase d seen 0 s
  | .observe => WBase d seen 0 s ∧
      ((q = 55 ∧ s.pc = wA c.toEnv 55 ∧ wDrain c true s) ∨
        (q = 43 ∧ s.pc = wA c.toEnv 43 ∧ wDrain c false s) ∨
        (q = 42 ∧ s.pc = wA c.toEnv 42 ∧ rq s .r12 = c.F.fn.toBitVec ∧ rq s .r14 = c.F.data ∧
          rq s .r13 = BitVec.ofNat 64 c.F.n) ∨
        (q = 41 ∧ s.pc = wA c.toEnv 41 ∧ rq s .r12 = c.F.fn.toBitVec ∧ rq s .r14 = c.F.data) ∨
        (q = 40 ∧ s.pc = wA c.toEnv 40 ∧ rq s .r12 = c.F.fn.toBitVec) ∨
        (q = 39 ∧ s.pc = wA c.toEnv 39))
  | .claim b => s.pc = wA c.toEnv 76 ∧ WBase d seen 0 s ∧ wDrain c true s ∧
      rq s .rsi = BitVec.ofNat 64 b ∧ rq s .rax = BitVec.ofNat 64 b
  | .task a e => s.pc = c.F.fn ∧ retOf s.data = wA c.toEnv 55 ∧ WBase d seen 8 s ∧ wDrain c true s ∧
      rq s .rdi = c.F.data ∧ rq s .rsi = BitVec.ofNat 64 a ∧ rq s .rdx = BitVec.ofNat 64 e
  | .fin => s.pc = wA c.toEnv 94 ∧ WBase d seen 0 s
  | .wakeR => callAt "syscall" (wA c.toEnv 102) s ∧ WBase d seen 8 s ∧
      futexRegs s (poolA 60) futexWakeOp wakeAll false

/-- A worker's stuttering sites left before its control point's action: the pickup's job loads, a task's entry. -/
def stutW (ph : WPh) (q : Nat) : Nat :=
  match ph with
  | .observe => if q = 39 then 4 else if q = 40 then 3 else if q = 41 then 2 else if q = 42 then 1 else 0
  | .task _ _ => 1
  | _ => 0

/-! ## The dispatcher's sites -/

/-- The dispatcher's frame: RSP 136 below the entry's (six pushes and 88 bytes). -/
def dFrame (c : Ctx) : BitVec 64 := rspOf c.m0 - 136#64

/-- **The dispatcher's frame is in its local memory**: the 152 bytes from its call slot (8 below its frame) to its
return address. A segment's walk stores and calls there. -/
def dMap (c : Ctx) (s : MachineState) : Prop := Mapped s.data.dmem (dFrame c - 8#64) 152

/-- The callee-saved registers `dispatch` pushed, in push order. -/
def pushed : List Reg64 := [.rbp, .r15, .r14, .r13, .r12, .rbx]

/-- **What the dispatcher keeps at every site**: RSP its frame's (`o` below inside a call), the pushed registers and
the return address in place, `%fs` and DF the entry's, `IN_TASK` `v`. -/
structure DBase (c : Ctx) (o : Nat) (v : UInt8) (s : MachineState) : Prop where
  rsp : rq s .rsp = dFrame c - BitVec.ofNat 64 o
  saved : ∀ k (h : k < 6), mq s (rspOf c.m0 - BitVec.ofNat 64 (8 * (k + 1))) =
    some ((c.m0.regs.get64 (pushed[k]'(by simp [pushed]; omega))).toNat : Int)
  ret : mq s (rspOf c.m0) = Mem.loadInt c.m0.dmem (rspOf c.m0) 8
  fs : s.data.regs.fsBase = c.m0.regs.fsBase
  df : s.data.df = false
  inTask : inTaskIs s v

/-- The job's registers in `dispatch`: function, data, `n`, and `T` (`4T` past directive 111). -/
def dJob (c : Ctx) (four : Bool) (s : MachineState) : Prop :=
  rq s .rbx = c.F.fn.toBitVec ∧ rq s .r13 = c.F.data ∧ rq s .r14 = BitVec.ofNat 64 c.F.n ∧
    rq s .r15 = BitVec.ofNat 64 (if four then 4 * c.T else c.T)

/-- The spawn loop's registers: `rbx` the count, the attr at `rsp + 32`, the id slot at `rsp + 24`, the job's data and
function saved at `rsp + 8` and `rsp + 16`, `n` and `T`. -/
def dSpawn (c : Ctx) (k : Nat) (s : MachineState) : Prop :=
  rq s .rbx = BitVec.ofNat 64 k ∧ rq s .r12 = dFrame c + 32#64 ∧ rq s .r13 = dFrame c + 24#64 ∧
    mq s (dFrame c + 8#64) = some (c.F.data.toNat : Int) ∧
    mq s (dFrame c + 16#64) = some (c.F.fn.toBitVec.toNat : Int) ∧
    rq s .r14 = BitVec.ofNat 64 c.F.n ∧ rq s .r15 = BitVec.ofNat 64 c.T

/-- **The dispatcher's site** for its control point `d` and position `q`. -/
def dGoal (c : Ctx) (d : DPh) (q : Nat) (s : MachineState) : Prop :=
  match d with
  | .entry => s.pc = dA c.toEnv 14 ∧ DBase c 0 1 s ∧ rq s .rbx = c.F.fn.toBitVec ∧ rq s .r13 = c.F.data ∧
      rq s .r14 = BitVec.ofNat 64 c.F.n ∧ rq s .rdi = BitVec.ofNat 64 c.F.n
  | .inlineTask => DBase c (if c.F.n = 0 then 0 else 8) 1 s ∧
      ((c.F.n = 0 ∧ s.pc = dA c.toEnv 197) ∨
        (0 < c.F.n ∧ s.pc = c.F.fn ∧ retOf s.data = dA c.toEnv 27 ∧ rq s .rdi = c.F.data ∧ rq s .rsi = 0#64 ∧
          rq s .rdx = BitVec.ofNat 64 c.F.n))
  | .lockAcq => s.pc = dA c.toEnv 31 ∧ DBase c 0 1 s ∧ dJob c false s ∧ rq s .rcx = 1#64 ∧ rq s .rax = 0#64
  | .spawn k => (q = 34 ∧ k + 1 = c.T ∧ s.pc = dA c.toEnv 34 ∧ DBase c 0 1 s ∧ dJob c false s) ∨
      (q = 67 ∧ callAt "pthread_attr_destroy" (dA c.toEnv 68) s ∧ DBase c 8 1 s ∧ dSpawn c (k + 1) s ∧
        rq s .rdi = dFrame c + 32#64 ∧ rq s .rbp = 0#64) ∨
      (k = 0 ∧ q = 44 ∧ s.pc = dA c.toEnv 44 ∧ DBase c 0 1 s ∧ dSpawn c 1 s) ∨
      (0 < k ∧ q = 52 ∧ callAt "pthread_attr_init" (dA c.toEnv 53) s ∧ DBase c 8 1 s ∧ dSpawn c k s ∧
        rq s .rdi = dFrame c + 32#64) ∨
      (0 < k ∧ q = 57 ∧ callAt "pthread_attr_setstacksize" (dA c.toEnv 58) s ∧ DBase c 8 1 s ∧ dSpawn c k s ∧
        rq s .rdi = dFrame c + 32#64 ∧ rq s .rsi = 2097152#64) ∨
      (0 < k ∧ q = 64 ∧ callAt "pthread_create" (dA c.toEnv 65) s ∧ DBase c 8 1 s ∧ dSpawn c k s ∧
        rq s .rdi = dFrame c + 24#64 ∧ rq s .rsi = dFrame c + 32#64 ∧ rq s .rdx = (lab startL).toBitVec ∧
        rq s .rcx = 0#64)
  | .setStarted => s.pc = dA c.toEnv 86 ∧ DBase c 0 1 s ∧ dSpawn c 0 s
  | .publish => DBase c 0 1 s ∧ dJob c false s ∧
      ((q = 34 ∧ s.pc = dA c.toEnv 34) ∨ (q ∈ [90, 91, 92, 93, 94, 97] ∧ s.pc = dA c.toEnv q) ∨
        (q = 96 ∧ s.pc = dA c.toEnv 96 ∧ rq s .rax = BitVec.ofNat 64 (c.T - 1)))
  | .wakeCheck => s.pc = dA c.toEnv 98 ∧ DBase c 0 1 s ∧ dJob c false s
  | .wakeP => callAt "syscall" (dA c.toEnv 107) s ∧ DBase c 8 1 s ∧ dJob c false s ∧
      futexRegs s (poolA 52) futexWakeOp wakeAll false
  | .observe => DBase c 0 1 s ∧ ((q = 108 ∧ s.pc = dA c.toEnv 108 ∧ dJob c false s) ∨
      (q = 121 ∧ s.pc = dA c.toEnv 121 ∧ dJob c true s ∧ rq s .r12 = 1#64))
  | .claim b => s.pc = dA c.toEnv 142 ∧ DBase c 0 1 s ∧ dJob c true s ∧ rq s .r12 = 1#64 ∧
      rq s .rsi = BitVec.ofNat 64 b ∧ rq s .rax = BitVec.ofNat 64 b
  | .task a e => s.pc = c.F.fn ∧ retOf s.data = dA c.toEnv 121 ∧ DBase c 8 1 s ∧ dJob c true s ∧
      rq s .r12 = 1#64 ∧ rq s .rdi = c.F.data ∧ rq s .rsi = BitVec.ofNat 64 a ∧ rq s .rdx = BitVec.ofNat 64 e
  | .spinR b => s.pc = dA c.toEnv 162 ∧ DBase c 0 1 s ∧ rq s .rax = BitVec.ofNat 64 b ∧ b ≤ spinLimit
  | .checkR => s.pc = dA c.toEnv 178 ∧ DBase c 0 1 s
  | .waitR r => callAt "syscall" (dA c.toEnv 177) s ∧ DBase c 8 1 s ∧
      futexRegs s (poolA 60) futexWaitOp (BitVec.ofNat 64 r) true
  | .blockedR => s.pc = dA c.toEnv 177 ∧ DBase c 0 1 s
  | .release => DBase c 0 1 s ∧ ((q = 182 ∧ s.pc = dA c.toEnv 182 ∧ rq s .rbx = 0#64) ∨
      (q = 184 ∧ s.pc = dA c.toEnv 184 ∧ rq s .rax = 0#64 ∧ rq s .rbx = 0#64))
  | .done => s.pc = retOf c.m0 ∧ rq s .rsp = rspOf c.m0 + 8#64 ∧
      (∀ r, calleeSaved r = true → s.data.regs.get64 r = c.m0.regs.get64 r) ∧
      s.data.regs.fsBase = c.m0.regs.fsBase ∧ s.data.df = false ∧ inTaskIs s 0

/-- The dispatcher's stuttering sites left before its control point's action: `started`'s load, the attr calls,
`publish`'s stores, the panic slot's `xchg`, a task's entry. -/
def stutD (d : DPh) (q : Nat) : Nat :=
  match d with
  | .inlineTask => 1
  | .spawn k => if q = 34 ∨ q = 67 then (if k = 0 then 1 else 3) else if q = 52 then 2 else if q = 57 then 1 else 0
  | .publish => if q = 34 then 7 else if q = 90 then 6 else if q = 91 then 5 else if q = 92 then 4 else
      if q = 93 then 3 else if q = 94 then 2 else if q = 96 then 1 else 0
  | .task _ _ => 1
  | .release => if q = 182 then 1 else 0
  | _ => 0

end

end X86.Conc.Rel
