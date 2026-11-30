module

public import X86.Cfg.EndStatement
public import X86.Cfg.SpecWX
public import X86.Pilot.DispatchAlloc

/-!
# The end statement over the multithreaded binary (proposal)

`X86.End.EndStatement` with its pool assumption replaced: `PoolContractMT` states `stable_parallel::dispatch` on any
number of threads, where `PoolContractK` states only its single-thread path. Nothing else changes: the target, the
arguments, the precondition, the postcondition and the other assumptions are `EndStatement`'s.

**What `dispatch(n_tasks, call, data)` does on `threads` threads.** With `threads <= 1` or `n_tasks <= 1` it runs
`call(data, 0, n_tasks)` inline (none with no task). Otherwise the dispatcher publishes the job to the pool's workers
(spawned on the first such dispatch, each on a 2 MiB stack) and all of them, the dispatcher as worker 0, claim ranges
`start..min(start + batch, n_tasks)` from one counter by `fetch_add` and run `call(data, start, end)` on each; the
claims tile `0..n_tasks`, each range run once. The dispatcher returns when every worker is done (the `running`
counter's Acquire load makes their stores visible). Between dispatches the workers wait on a futex word and touch only
the pool's bytes (`POOL`, their stacks and thread-local storage), none of them data memory of the model.

**The contract** (`PoolContractMT D`), for every task family a caller describes at `dispatch`'s entry
(`DispatchKit.Family`: each task's stack, the inputs, range `s..e`'s outputs, its result): if `DispatchKit.Pre` holds
(the `D + S` bytes of stack, the outputs within the whole range's, apart from the inputs and pairwise), a task's stack
fits a worker beside the pool's frames (`F.S ≤ D`), and each range's task meets its contract **with every step's
writes confined** to its outputs and its stack (`TasksW`, by `SpecW`) from every entry where only the footprint's bytes
are fixed (`TaskIn`), then `dispatch` returns with `DispatchKit.Post`: the join over some tiling of one run per range,
nothing else written outside the outputs and its window, `Saved`. For a family whose tasks allocate the same holds
with `DispatchAlloc`'s `APre`, `TasksWA` (`SpecWX` over the registry, writes confined to `TaskWA`) and `APost` (the
join with each range's fresh blocks, pairwise apart, and the registry's entries).

**Why the contract should be the binary's** (argued, not proved). The hypotheses are what the reduction of the
multithreaded run to one atomic step per range needs: from the entry where nothing but the footprint and the stack is
data memory, a task that returns reads nothing else (a read outside traps), so its run commutes with the other ranges';
its writes, confined at every step, are invisible to them (a temporary write to an input another range reads at the same
time would be observable, which `Spec` alone does not exclude); disjoint outputs make the order of the ranges' effects
irrelevant. `X86.Pilot.MTBridge.taskSpecs_of_tasksW` and `X86.Pilot.MTLiftS.taskSpecsS_of_tasksWS` derive the
concurrency layer's task obligations from these hypotheses. The proved lifts (`X86.Conc.dispatchLift2`, `dispatchLiftD`,
`dispatchLiftR`) are conditional on a pool obligation (`PoolCode2*`) that the current ingested program cannot meet:
`stable_parallel::dispatch` is a `ud2` trap there and `binOracle` does not implement it (`X86.Conc.poolCode2_dead`,
`X86.Pilot.MTPoolTrap`). No theorem derives `PoolContractMT` from them. They become meaningful once the pool's code
(`dispatch`, its drain, the worker loop) is ingested, which needs Kraken's `lock xadd`, `lock inc` and `lock dec` (a
decision not made). Allocation is one atomic step of glibc's thread-safe allocator, its blocks fresh across threads
(`DispatchAllocConc`). A failed spawn or a nested dispatch panics, which the binary turns into Abort.

**Satisfiable**: `X86.Pilot.MTGate.assumptionsMT_hold` shows `AssumptionsMT` in the gate's host, with the arguments
(`assumptionsMT_pre`).
-/

namespace X86.EndMT

open X86 X86.Pilot.DispatchKit X86.Pilot.DispatchAlloc
open X86.End (dispatchLabel)

@[expose] public section

section

variable [XHost]

/-- **Each range's task, every step's writes confined** (a family that does not allocate): from every range's entry,
the task's return over the range, each step writing only the range's outputs and the task's stack below its return
address. -/
def TasksW (F : Family) (m : MachineData) : Prop :=
  ∀ s e, s < e → e ≤ nOf m → SpecW (callOf m) (TaskIn F m s e) (TaskW F m s e) (TaskOut F m s e)

variable [AllocModel]

/-- **Each range's task, every step's writes confined** (a family that allocates): as `TasksW` over the machine's step
with the allocator, each step writing only `TaskWA` (the outputs, the stack with the return address, the registry,
bytes that were not data memory at the task's entry), the registry, and bytes that were not data memory before it. -/
def TasksWA (F : Family) (m : MachineData) : Prop :=
  ∀ s e, s < e → e ≤ nOf m →
    SpecWX Alloc.Reg (callOf m) (TaskInA F m s e) (TaskWA F m s e) (TaskOutA F m s e)

/-- **The pool's contract on any number of threads** (`stable_parallel::dispatch` with `D` bytes of stack for its own
frames): for every family whose tasks confine their writes at every step and fit a worker's stack, `dispatch` returns
with the join over some tiling of `0..n_tasks`. -/
def PoolContractMT (D : Nat) : Prop :=
  (∀ F : Family, Spec (Labels.label dispatchLabel)
    (fun m ↦ Pilot.DispatchKit.Pre D F m ∧ F.S ≤ D ∧ TasksW F m) (Pilot.DispatchKit.Post D F)) ∧
    ∀ F : Family, Spec (Labels.label dispatchLabel) (fun m ↦ APre D F m ∧ F.S ≤ D ∧ TasksWA F m) (APost D F)

/-- **Everything the end statement assumes**, the pool on any number of threads: `X86.End.Assumptions` with
`PoolContractMT` in place of `PoolContractK`. -/
structure AssumptionsMT : Prop where
  libc : Alloc.Libc
  allocStack : AllocModel.stack ≤ X86.End.allocStackBytes
  liveLow : ∀ d p n, AllocModel.live d p = some n → p.toNat + n < 2 ^ 47
  liveHi : ∀ d p n, AllocModel.live d p = some n → 4096 ≤ p.toNat
  regSize : 0 < AllocModel.size
  baseLo : 4096 ≤ AllocModel.base.toNat
  pool : PoolContractMT X86.End.poolStackBytes

/-- **The end statement over the multithreaded binary**: `X86.End.EndStatement` under `AssumptionsMT`. -/
def EndStatementMT (T : X86.End.Target) (entry : Int64) : Prop :=
  AssumptionsMT → Spec entry (X86.End.Pre T X86.End.stackBytes) (X86.End.Post T X86.End.stackBytes)

end

end

end X86.EndMT
