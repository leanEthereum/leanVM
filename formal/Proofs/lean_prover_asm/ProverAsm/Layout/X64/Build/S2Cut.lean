module

public import ProverAsm.Layout.X64.Build.Cuts

/-!
# `split_stack` (S2): its start cut

`c339` (`.LBB325_51`) is where `g_powers`' dispatch (D1) joins, both its paths: `IN_TASK` still set (its address
at `128(%rsp)`), `g_powers`' buffer in R13 and R15, the execution in R14. It keeps D1's dispatch regions (`rsD`):
the statics and the `Pool` between two dispatches (`PoolAt`'s words), which the pad tail's dispatch (D2) reads,
and the constant `.LCPI325_0` (region 13).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime (topologyLabel poolLabel globalPanicCountLabel)

@[expose] public section

/-! ## The dispatch's regions, from D1 on -/

/-- The regions of D1's dispatch and after: S1's, `TOPOLOGY` (9, ghost 80), `POOL` (10, ghost 81),
`GLOBAL_PANIC_COUNT` (11, ghost 82), the `Pool` (12, ghost 83, the word at `POOL`), `.LCPI325_0` (13, ghost 87). -/
def rsD : List (Nat × Nat) := rs1 ++ [(80, 20), (81, 12), (82, 8), (83, 640), (87, 16)]

/-- `IN_TASK`'s address: the thread's block of thread-local storage (ghost 23) plus its `@DTPOFF`. -/
def inTaskS : Sym := .bin .add .W64 (.var 23) (.label inTaskDtpoff)

/-- The read-only regions: S1's, the statics, the constant. -/
def roD : List Nat := [1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 13]

/-- The statics and the constant at their labels, the `Pool` at `POOL`'s word, `IN_TASK` (`inTaskS`). -/
def aliasD : List (Sym × Nat × Int) :=
  [(.label topologyLabel, 9, 0), (.label poolLabel, 10, 0), (.label globalPanicCountLabel, 11, 0),
    (.var 83, 12, 0), (.label ".LCPI325_0", 13, 0), (inTaskS, 4, 0)]

/-- The frame's aligned slots and the constant's alignment (`vmovdqa`). -/
def boundsD : List (Sym × Nat) := frameAligned ++ [alignFactAt 13 0 16]

/-- `num_threads()`: `TOPOLOGY`'s two counts (ghosts 84, 85). -/
def nThreads : Sym := .bin .add .W64 (.var 84) (.var 85)

/-- The statics' words: `TOPOLOGY`'s counts and its `Once` word `0`; `POOL`'s pool and its `Once` word `0`; no
panic; `.LCPI325_0`'s bytes (`nibbleReduceBytes`), little-endian. -/
def wStatics : List Write :=
  [⟨9, 0, 8, .var 84⟩, ⟨9, 8, 8, .var 85⟩, ⟨9, 16, 4, .lit 0⟩, ⟨10, 0, 8, .var 83⟩, ⟨10, 8, 4, .lit 0⟩,
    ⟨11, 0, 8, .lit 0⟩, ⟨13, 0, 8, .lit 0x415a776c2d361b00⟩, ⟨13, 8, 8, .lit 0x9982afb4f5eec3d8⟩]

/-- The `Pool` between two dispatches (`PoolAt`): both locks free and not poisoned, no payload, the workers'
array (ghost 86) and its length `num_threads()`. -/
def wPool : List Write :=
  [⟨12, 536, 4, .lit 0⟩, ⟨12, 540, 1, .lit 0⟩, ⟨12, 544, 4, .lit 0⟩, ⟨12, 548, 1, .lit 0⟩, ⟨12, 552, 8, .lit 0⟩,
    ⟨12, 576, 8, .var 86⟩, ⟨12, 584, 8, nThreads⟩]

/-- `IN_TASK` set, its address at `128(%rsp)` (`+ 8`). -/
def wTask : List Write := [⟨0, 136, 8, inTaskS⟩, ⟨4, 0, 1, .lit 1⟩]

/-- The frame's words from D1 on: S1's, the job's, `IN_TASK`'s, the result (R14) at `1816(%rsp)` and `cycles`
(ghost 25) at `2152(%rsp)` (each `+ 8`). -/
def wFr : List Write :=
  inW ++ w1 ++ wJ ++ wTask ++ [⟨0, 1824, 8, .var Reg64.r14.idx⟩, ⟨0, 2160, 8, .var 25⟩]

/-- D1's and S2's dirty ranges: S1's, `IN_TASK`, the `Pool`. -/
def dirtyD : List (Nat × Nat × Nat) := dirtyB ++ [(4, 0, 1), (12, 0, 640)]

/-- **`split_stack`'s start** (`.LBB325_51`, 339): RBP `2^61 - 1`, R13 and R15 `g_powers`' buffer, R14 the
execution; `q`'s `malloc` returns to 534. -/
def c339 : Cut2 where
  i := 339
  rs := rsD
  regs := [(.rsp, .ptr 0 8), (.rbp, .lit 2305843009213693951), (.r13, .var 22), (.r14, .ptr 1 0), (.r15, .var 22)]
  words := wFr ++ wStatics ++ wPool
  bounds := boundsD
  aliases := aliasD
  dirty := dirtyD
  born := [12]
  labels := labs1
  ro := roD
  ret := 534

end

end ProverAsm.Layout.X64.Build
