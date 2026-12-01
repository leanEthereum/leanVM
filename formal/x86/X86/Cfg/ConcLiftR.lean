module

public import X86.Cfg.ConcLiftDA
public import X86.Cfg.EndConc

/-!
# The lifting theorem for allocating families, the registry carried: the definitions

`ConcLiftDA.DispatchLiftDA` is not provable as stated. Its task obligation runs a task's allocator calls on
`allocView`, whose registry is existential: a view's `free(p)` has an outcome for every `p` (the registry may hold
`p ↦ 0`), so a task meeting `TaskSpecsSA` may free a pointer the machine's registry does not hold, and the machine's
call then has no outcome, which the disciplined machine (`dexec`) does not allow. Tracking the task's blocks on the
lift's side cannot help: nothing in the obligation says the task frees only them. So the task's run carries its
registry (`RState`), and its allocator calls are `allocOracleD`'s successful ones on a one-thread machine with that
registry (`callR`), under requirements (`ReqR`) that make the machine's call total and local: the call's stack window
(and `posix_memalign`'s word) in the task's write set and data memory, a freed or moved block one the run's registry
holds, of nonzero size, made by the task (bytes not data memory at its entry), and nonzero sizes. The run starts with
the dispatch entry's registry `R0 m0` at the inputs and outputs it holds (`regIn`), as the single-thread contracts
(`DispatchAlloc.TaskInA.reg`) assume.

The machine's allocator is `endOracle`'s (`AllocInA`): `allocOracleA` (`allocOracleD`, `allocOracle` whose calls unmap
only the block they free or move and keep the caller's `%fs`: glibc's calls keep the caller's stack and every other
block, so a task's private bytes stay data memory to its end; an allocation returning only on success or ending the
process in Abort), its outcomes those `AllocGuard` allows, then the caller's `errno` bytes written (`Oracle.errnoW`). An
outcome, its `errno` writes included, is `Alloc.Libc`'s on a view without the caller's `errno`
(`EndOracleFacts.allocOracle_libc_end`). The lift's goal accepts Abort (`ConcDispatchR`). A task's run does not see its
thread's `errno`: the bytes lie outside its view (`ErrnoStart`, which the pool proves at a task's start), the real
machine's may differ from the two-phase machine's while the task runs, and the two-phase machine takes them at the
task's end (`TileEndR`, whose result may hold any values there).

On the pool's side (`PoolCode2R`, the ghost at the return in `Q`, which the real ghost inherits under `QNorm`): a pool
step (`PoolStepA`) writes neither inputs nor outputs, keeps every thread inside a task able to read the inputs
(`RoOwnB`: `ro` or its own, so the dispatcher may own them while no other thread is inside a task; a task starts only
with `RoAcc`), keeps the registry and gives a thread no byte that is not data memory after it; a pool call is local
on every state a task's allocations leave unseen (`LocalCallR`: other threads' bytes and bytes that are not data
memory may differ, registry included, and the outcomes correspond both ways), or, with no task in progress (the real
state is then the two-phase one), local at every state the caller does not see (`Unseen3`; `pthread_create`, whose
fresh bytes must be fresh on both sides); a task's end (`TileEndR`) takes the task's fresh bytes into memory and the
ghost, each the task's thread's.
The two-phase machine's ghost does not follow a task's allocations while it runs (the real one does): they are bytes
the two-phase machine does not have. The entry ghost owns no unmapped byte by a thread, the registry has no
zero-sized block and holds `R0` at the inputs and outputs (`EntryR`).

The pool's obligation for the ingested pool code (`dispatch`, its drain, the worker loop) is proved for the binary at
`endOracle`, for families that do not allocate (`PoolEnd.dispatchSpecMT_end`).
-/

namespace X86.Conc

open Std X86.End

@[expose] public section

/-- A registry: the live blocks and their sizes. -/
abbrev Reg := BitVec 64 → Option Nat

/-- **The machine's allocator is `endOracle`'s**: at the allocator's entries, `allocOracleA`'s outcomes that
`AllocGuard` allows, then the caller's `errno` bytes written. -/
def AllocInA (O : Oracle) (stack : Nat) (ext : Int64 → Option AllocFn) (errno : BitVec 64 → BitVec 64 → Prop) :
    Prop :=
  ∀ a, (ext a).isSome → O.isExt a ∧
    ∀ i σ σ', O.call a i σ σ' ↔ (((allocOracleA stack ext).guard AllocGuard).errnoW errno).call a i σ σ'

/-- A task's run: its state on its view and its registry. -/
abbrev RState := MachineState × Reg

/-- One thread, numbered 0. -/
def single (t : Thread) : Nat → Option Thread := fun j ↦ if j = 0 then some t else none

/-- **The allocator on a task's view, its registry carried**: `allocOracleD`'s successful call (`AllocOk`; a failed
one is Abort) by a machine of one thread on the view's memory with the run's registry. -/
def callR (stack : Nat) (ext : Int64 → Option AllocFn) (x y : RState) : Prop :=
  ∃ t t' : Thread, t.cpu = x.1.data ∧ t'.cpu = y.1.data ∧ t'.pc = y.1.pc ∧
    (allocOracleD stack ext).call x.1.pc 0 ⟨x.1.data.dmem, single t, x.2⟩ ⟨y.1.data.dmem, single t', y.2⟩ ∧
    ∀ f, ext x.1.pc = some f → AllocOk f y.1.data

/-- An allocator call of a task's run keeps its FS base. -/
theorem callR_fs {stack : Nat} {ext : Int64 → Option AllocFn} {x y : RState} (h : callR stack ext x y) :
    y.1.data.regs.fsBase = x.1.data.regs.fsBase := by
  obtain ⟨t, t', ht, ht', -, hc, -⟩ := h
  have := (hc.2.2 t t' rfl rfl).1
  unfold Thread.fs at this
  rw [ht, ht'] at this
  exact UInt64.toBitVec_inj.mp this

/-- **What a task's allocator call needs**, `W` the task's write set, `Fr` the bytes not data memory at its entry:
its stack window and return address written by it and data memory; nonzero sizes; `posix_memalign`'s word written by
it and data memory; a block freed or moved one the registry holds, nonzero, made by the task and data memory. -/
def ReqR (stack : Nat) (L : Reg) (f : AllocFn) (m : MachineData) (W Fr : BitVec 64 → Prop) : Prop :=
  (∀ p, InRange (rspOf m - BitVec.ofNat 64 stack) (stack + 8) p → W p ∧ (m.dmem.get? p).isSome) ∧
  match f with
  | .malloc => 0 < (reg m .rdi).toNat
  | .calloc => 0 < (reg m .rdi).toNat * (reg m .rsi).toNat
  | .posixMemalign => 0 < (reg m .rdx).toNat ∧ ∀ p, InRange (reg m .rdi) 8 p → W p ∧ (m.dmem.get? p).isSome
  | .realloc => 0 < (reg m .rsi).toNat ∧ ∃ n, L (reg m .rdi) = some n ∧ 0 < n ∧
      ∀ p, InRange (reg m .rdi) n p → Fr p ∧ (m.dmem.get? p).isSome
  | .free => ∃ n, L (reg m .rdi) = some n ∧ 0 < n ∧ ∀ p, InRange (reg m .rdi) n p → Fr p ∧ (m.dmem.get? p).isSome

variable [Host]

/-- **A task's step, its registry carried**: at an allocator entry the requirements and every view outcome writing
only `W`; elsewhere Kraken's step naming stores in `W` and writing only `W`. -/
def stepRA (stack : Nat) (ext : Int64 → Option AllocFn) (W Fr : BitVec 64 → Prop) (x : RState)
    (P : RState → Prop) : Prop :=
  match ext x.1.pc with
  | some f => ReqR stack x.2 f x.1.data W Fr ∧
      ∀ y, callR stack ext x y → SameOutside x.1.data.dmem y.1.data.dmem W ∧ P y
  | none => (∀ p, storesOf x.1 p → W p) ∧ stepW Oracle1.none W x.1 fun s' ↦ P (s', x.2)

open Classical in
/-- The registry a range's run starts with: `L` at the inputs and outputs that are data memory in its view. -/
noncomputable def regIn (F : TaskFamily) (m0 : MachineData) (s e : Nat) (m : MachineData) (L : Reg) : Reg :=
  fun q ↦ if (F.ro m0 q ∨ F.out s e m0 q) ∧ (m.dmem.get? q).isSome then L q else none

/-- **Each range's task, its allocations on its view with its registry**, `R0 m0` the registry the dispatch entry
`m0` has at the inputs and outputs. -/
def TaskSpecsSR (stack : Nat) (ext : Int64 → Option AllocFn) (R0 : MachineData → Reg) (F : TaskFamily) : Prop :=
  ∀ m0, F.dpre m0 → ∀ s e, s < e → e ≤ F.n → ∀ m, TaskView F s e m0 m →
    Eventually (stepRA stack ext (fun p ↦ (F.out s e m0 p ∨ InRange (stackWin F.stack m) F.stack p) ∨
        m.dmem.get? p = none) (fun p ↦ m.dmem.get? p = none))
      (fun y ↦ y.1.pc = retOf m ∧ rspOf y.1.data = rspOf m + 8#64 ∧ F.post s e m y.1.data)
      (⟨m, F.fn⟩, regIn F m0 s e m (R0 m0))

omit [Host] in
/-- `SameMove3` with the registry allowed to differ: entries where the states agree move alike, the others stay. -/
def SameMoveA (σ σ' σ2 σ2' : CState) : Prop :=
  (∀ q, (σ2.live q = σ.live q → σ2'.live q = σ'.live q) ∧
    (σ2.live q ≠ σ.live q → σ2'.live q = σ2.live q ∧ σ'.live q = σ.live q)) ∧
  (∀ j, (normThreads σ2.threads j = normThreads σ.threads j →
      normThreads σ2'.threads j = normThreads σ'.threads j) ∧
    (normThreads σ2.threads j ≠ normThreads σ.threads j →
      σ2'.threads j = σ2.threads j ∧ σ'.threads j = σ.threads j)) ∧
  ∀ p : BitVec 64, (σ2.mem[p]? = σ.mem[p]? → σ2'.mem[p]? = σ'.mem[p]?) ∧
    (σ2.mem[p]? ≠ σ.mem[p]? → σ2'.mem[p]? = σ2.mem[p]? ∧ σ'.mem[p]? = σ.mem[p]?)

omit [Host] in
/-- **`σ2` differs from `σ` only where thread `i` does not look while tasks allocate**: bytes and registry entries
other threads own, or that are not data memory of `σ` and not `i`'s; other running threads. -/
def UnseenR (g : Ghost) (i : Nat) (σ σ2 : CState) : Prop :=
  (∀ q, σ2.live q = σ.live q ∨ (∃ j, j ≠ i ∧ g.own q = .thread j) ∨
    (σ.mem.get? q = none ∧ g.own q ≠ .thread i)) ∧
  normThreads σ2.threads i = normThreads σ.threads i ∧
  (∀ j, j ≠ i → normThreads σ2.threads j = normThreads σ.threads j ∨
    ((∃ t, σ.threads j = some t ∧ t.status = .run) ∧ ∃ t, σ2.threads j = some t ∧ t.status = .run)) ∧
  ∀ p : BitVec 64, σ2.mem.get? p = σ.mem.get? p ∨ (∃ j, j ≠ i ∧ g.own p = .thread j) ∨
    (σ.mem.get? p = none ∧ g.own p ≠ .thread i)

omit [Host] in
/-- **A pool call local over tasks' allocations**: on every `UnseenR` state outcomes exist, and the outcomes of the
two states correspond, moved alike (`SameMoveA`). -/
def LocalCallR (O : Oracle) (a : Int64) (σ : CState) (g : Ghost) (i : Nat) : Prop :=
  ∀ σ2, UnseenR g i σ σ2 → (∃ σ2', O.call a i σ2 σ2') ∧
    (∀ σ2', O.call a i σ2 σ2' → ∃ σ', O.call a i σ σ' ∧ SameMoveA σ σ' σ2 σ2') ∧
    ∀ σ', O.call a i σ σ' → ∃ σ2', O.call a i σ2 σ2' ∧ SameMoveA σ σ' σ2 σ2'

omit [Host] in
/-- **Thread `i` may read the inputs**: each input that was data memory at the dispatch entry `m0` is `ro` or `i`'s. -/
def RoAcc (F : TaskFamily) (m0 : MachineData) (g : Ghost) (i : Nat) : Prop :=
  ∀ p, F.ro m0 p → (m0.dmem.get? p).isSome → g.own p = .ro ∨ g.own p = .thread i

omit [Host] in
/-- **Every thread inside a task may read the inputs** (`b` the threads inside a task). -/
def RoOwnB (F : TaskFamily) (m0 : MachineData) (b : Nat → Bool) (g : Ghost) : Prop :=
  ∀ j, b j = true → RoAcc F m0 g j

/-- **A pool step's frame**, `b` the threads inside a task: writes in `U` and no output, every thread inside a task
may read the inputs, the registry kept, no thread given a byte that is not data memory after the step. -/
def PoolStepA (F : TaskFamily) (m0 : MachineData) (U : BitVec 64 → Prop) (b : Nat → Bool) (x y : CState × Ghost) :
    Prop :=
  SameOutside x.1.mem y.1.mem (fun p ↦ U p ∧ ¬ F.out 0 F.n m0 p) ∧ RoOwnB F m0 b y.2 ∧ y.1.live = x.1.live ∧
    ∀ p k, y.1.mem.get? p = none → y.2.own p = .thread k → x.1.mem.get? p = none ∧ x.2.own p = .thread k

/-- **A task's end by the busy thread `i` at `t`, its allocations taken in**: as `TileEnd` (the entry `m1` the
two-phase memory on its private bytes of data memory, the result's FS base the entry's), but the result may hold
bytes that were not data memory at the task's entry, which are not data memory of the machine; they become data
memory with the result's values, and the ghost gives them to the thread. The registry changes only at addresses that
are not data memory, the ghost only at the result's new bytes, each the thread's. -/
def TileEndR (errno : BitVec 64 → BitVec 64 → Prop) (F : TaskFamily) (m0 : MachineData) (x : DState) (i : Nat)
    (t : Thread) (P : DState → Prop) : Prop :=
  ∀ m1 m1' c', { t.cpu with dmem := m1.dmem } = m1 → TaskView F (sOf t.cpu) (eOf t.cpu) m0 m1 →
    (∀ p, privOf F m0 t.cpu p → (m1.dmem.get? p).isSome → m1.dmem.get? p = x.1.1.mem.get? p) →
    F.post (sOf t.cpu) (eOf t.cpu) m1 m1' → rspOf m1' = rspOf m1 + 8#64 →
    (∀ p, (m1.dmem.get? p).isSome → (m1'.dmem.get? p).isSome) →
    (∀ p, (m1'.dmem.get? p).isSome → (m1.dmem.get? p).isSome ∨ x.1.1.mem.get? p = none) →
    (∀ p, ¬ privOf F m0 t.cpu p → (m1.dmem.get? p).isSome → m1'.dmem.get? p = m1.dmem.get? p) →
    { c' with dmem := m1'.dmem } = m1' → c'.regs.fsBase = t.cpu.regs.fsBase →
    ∀ (σ' : CState) (g' : Ghost), σ'.threads = setThread x.1.1.threads i { t with cpu := c', pc := retOf m1 } →
      (∀ q, σ'.live q ≠ x.1.1.live q → x.1.1.mem.get? q = none) →
      (∀ p, (privOf F m0 t.cpu p ∧ (m1.dmem.get? p).isSome) ∨ (m1.dmem.get? p = none ∧ (m1'.dmem.get? p).isSome) →
        σ'.mem.get? p = m1'.dmem.get? p) →
      (∀ p, ¬ ((privOf F m0 t.cpu p ∧ (m1.dmem.get? p).isSome) ∨
        (m1.dmem.get? p = none ∧ (m1'.dmem.get? p).isSome)) → ¬ errno t.fs p → σ'.mem.get? p = x.1.1.mem.get? p) →
      (∀ p, errno t.fs p → ((σ'.mem.get? p).isSome ↔ (x.1.1.mem.get? p).isSome)) →
      g'.dirty = x.1.2.dirty → (∀ p, g'.own p ≠ x.1.2.own p → m1.dmem.get? p = none ∧ (m1'.dmem.get? p).isSome ∧
        x.1.1.mem.get? p = none ∧ g'.own p = .thread i) →
      (∀ p, m1.dmem.get? p = none → (m1'.dmem.get? p).isSome → g'.own p = .thread i) →
      P ((σ', g'), setB x.2 i false)

/-- **A task's start and `errno`**: the starting thread's `errno` bytes its own, data memory, outside its view. -/
def ErrnoStart (errno : BitVec 64 → BitVec 64 → Prop) (F : TaskFamily) (m0 : MachineData) (x : DState) (i : Nat)
    (t : Thread) : Prop :=
  ∀ p, errno t.fs p → x.1.2.own p = .thread i ∧ (x.1.1.mem.get? p).isSome ∧ ¬ viewOf F m0 t.cpu p

/-- **A step of thread `i` on the two-phase machine, tasks allocating with their registry**, `errno` the bytes an
allocator call writes besides its effect. -/
def athreadStepR (O : Oracle) (errno : BitVec 64 → BitVec 64 → Prop) (F : TaskFamily) (m0 : MachineData)
    (U : BitVec 64 → Prop) (x : DState) (i : Nat) (P : DState → Prop) : Prop :=
  ∀ t, x.1.1.threads i = some t → t.status = .run →
    (x.2 i = true → TileEndR errno F m0 x i t P) ∧
    (x.2 i = false → t.pc = F.fn → ErrnoStart errno F m0 x i t ∧ RoAcc F m0 x.1.2 i ∧ TileStartD F m0 x i t P) ∧
    (x.2 i = false → t.pc ≠ F.fn →
      (O.isExt t.pc → LocalCallR O t.pc x.1.1 x.1.2 i ∨
        ((∀ j, x.2 j = false) ∧ ∀ σ2, Unseen3 x.1.2 i x.1.1 σ2 → LocalCall3 O t.pc σ2 x.1.2 i)) ∧
      dexec O x.1.1 x.1.2 i fun y ↦ PoolStepA F m0 U x.2 x.1 y ∧ P (y, x.2))

/-- The two-phase machine's step, tasks allocating with their registry. -/
def astepR (O : Oracle) (errno : BitVec 64 → BitVec 64 → Prop) (F : TaskFamily) (m0 : MachineData)
    (U : BitVec 64 → Prop) (x : DState) (P : DState → Prop) : Prop :=
  (∃ i, Enabled x.1.1 i) ∧ ∀ i, Enabled x.1.1 i → athreadStepR O errno F m0 U x i P

/-- **The pool's code, tasks allocating with their registry**: `dispatch`'s return with the ghost in `Q` and no task in
progress, or Abort (a failed `pthread_create`). -/
def PoolCode2R (P : PoolModel) (O : Oracle) (errno : BitVec 64 → BitVec 64 → Prop) (D : Nat) (F : TaskFamily)
    (G : CState → Thread → Ghost → Prop) (Q : CState → Ghost → Prop) : Prop :=
  ∀ σ i t g, DispatchPre P F D σ i t → G σ t g →
    Eventually (astepR O errno F (dstate σ t) (poolU P F D σ t))
      (fun x ↦ (DispatchPostA P F D σ i t x.1.1 ∧ Q x.1.1 x.1.2 ∧ ∀ j, x.2 j = false) ∨ Aborted x.1.1)
      ((σ, g), fun _ ↦ false)

omit [Host] in
/-- **An end-ghost predicate the real machine inherits**: it holds of a state with the same memory and registry, the
same threads up to their memory field, the same dirty flags, and the same owners except bytes that are not data memory
and become `free`. -/
def QNorm (Q : CState → Ghost → Prop) : Prop :=
  ∀ σ σ' g g', σ'.mem = σ.mem → σ'.live = σ.live → (∀ j, normT (σ'.threads j) = normT (σ.threads j)) →
    g'.dirty = g.dirty → (∀ p, g'.own p = g.own p ∨ (σ.mem.get? p = none ∧ g'.own p = .free)) → Q σ g → Q σ' g'

omit [Host] in
/-- **At the dispatch entry**: no byte that is not data memory owned by a thread, no zero-sized block, the registry
`R0` at the inputs and outputs that are data memory. -/
def EntryR (F : TaskFamily) (R0 : MachineData → Reg) (G : CState → Thread → Ghost → Prop) : Prop :=
  ∀ σ t g, G σ t g → (∀ p k, σ.mem.get? p = none → g.own p ≠ .thread k) ∧ (∀ q, σ.live q ≠ some 0) ∧
    ∀ q, (F.ro (dstate σ t) q ∨ F.out 0 F.n (dstate σ t) q) → (σ.mem.get? q).isSome → σ.live q = R0 (dstate σ t) q

omit [Host] in
/-- The allocator has an entry: tasks may call it. -/
def HasAlloc (ext : Int64 → Option AllocFn) : Prop := ∃ a, (ext a).isSome

omit [Host] in
/-- **`EntryR` for the allocator `ext`**: no zero-sized block asked only when tasks may allocate (`HasAlloc ext`). -/
def EntryRX (ext : Int64 → Option AllocFn) (F : TaskFamily) (R0 : MachineData → Reg)
    (G : CState → Thread → Ghost → Prop) : Prop :=
  ∀ σ t g, G σ t g → (∀ p k, σ.mem.get? p = none → g.own p ≠ .thread k) ∧ (HasAlloc ext → ∀ q, σ.live q ≠ some 0) ∧
    ∀ q, (F.ro (dstate σ t) q ∨ F.out 0 F.n (dstate σ t) q) → (σ.mem.get? q).isSome → σ.live q = R0 (dstate σ t) q

omit [Host] in
theorem EntryR.x {F : TaskFamily} {R0 : MachineData → Reg} {G : CState → Thread → Ghost → Prop} (h : EntryR F R0 G)
    (ext : Int64 → Option AllocFn) : EntryRX ext F R0 G := fun σ t g hg ↦
  ⟨(h σ t g hg).1, fun _ ↦ (h σ t g hg).2.1, (h σ t g hg).2.2⟩

/-- `dispatch`'s contract on the disciplined SC machine, tasks allocating: `ConcDispatchDA`, the goal reached or Abort
(an allocation request failed). -/
def ConcDispatchR (P : PoolModel) (O : Oracle) (D : Nat) (F : TaskFamily) (G : CState → Thread → Ghost → Prop) :
    Prop :=
  ∀ σ i t g, DispatchPre P F D σ i t → G σ t g →
    DEventually3 O (fun x ↦ DispatchPostA P F D σ i t x.1 ∨ Aborted x.1) (σ, g)

/-- **The lifting theorem for allocating families, the registry carried** (proved: `ConcLiftRMain.dispatchLiftR`). -/
def DispatchLiftR (P : PoolModel) (O : Oracle) (errno : BitVec 64 → BitVec 64 → Prop) (D stack : Nat)
    (ext : Int64 → Option AllocFn) : Prop :=
  ∀ (F : TaskFamily) (G : CState → Thread → Ghost → Prop) (R0 : MachineData → Reg), ProgStoresOk → ExtTraps O →
    KeepsRunning O → InvNorm P → AllocInA O stack ext errno → TaskSpecsSR stack ext R0 F → TileDisjoint F →
    EntryR F R0 G → ∀ Q, PoolCode2R P O errno D F G Q → ConcDispatchR P O D F G

end

end X86.Conc
