module

public import ProverAsm.Layout.X64.Build.S2Cut

/-!
# `g_powers`' dispatch (D1): its cuts

D1 runs from `cT` (209, after `__tls_get_addr`) to `c339` (`.LBB325_51`, `split_stack`'s start, `Build.S2Cut`).
It checks `IN_TASK` clear (else `panic_fmt`, 1296) and sets it, then reads `TOPOLOGY`: with fewer than `4097`
words or fewer than two threads it fills the buffer inline (363 to 525); else it publishes the job in the pool,
wakes the workers (540 to 570), calls `drain` (271) and joins (272 to 338).

Its cuts have the dispatch's regions (`rsD`, 0 to `rD - 1`), from `cD` on. The wake loop's add worker `t + 1` (region
14, ghost 88, `wp + 24 t + 24`, the counter RBP `24 t` ghost 89, the limit RBX `24 (T - 1)` ghost 90) and, for a
parked started worker, its thread's parker word (region `rD + 1`, ghost 91, the handle ghost 92 plus `40`). The workers'
array, the parker words and the `Pool` are the pool's memory, outer memory: those regions are born.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- R13 and R15 the buffer, the other callee-saved registers as S1 leaves them. -/
def savedD : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbp, .lit 2305843009213693951), (.r12, .var 25), (.r13, .var 22), (.r14, .var Reg64.r14.idx),
    (.r15, .var 22)]

/-- **`IN_TASK` set** (215): `TOPOLOGY`'s `Once` word next. -/
def cD : Cut2 where
  i := 215
  rs := rsD
  regs := savedD
  words := inW ++ w1 ++ wJ ++ wTask ++ wStatics ++ wPool
  bounds := boundsD
  aliases := aliasD
  dirty := dirtyD
  born := [rPool]
  labels := labs1
  ro := roD

/-- `cD` as the edge from `cT` gives it: S1's words only. The statics' words and those of its new regions (the
`Pool`, the constant) are facts at that edge. -/
def cDb : Cut2 := { cD with words := inW ++ w1 ++ wJ ++ wTask }

/-! ## The publication -/

/-- `g_powers`' job's vtable. -/
def gPowersVt : Label := ".Lanon.b200fe83cd96b2f76967ecd9681daf6d.7"

/-- The task count `⌈n / 4096⌉`, as RBX holds it. -/
def tasksS : Sym := .bin .shr .W64 (.bin .add .W64 (.var 26) (.lit 4095)) (.lit 12)

/-- The published job and the `Pool` at the wake loop and `drain`'s call: the frame's `80(%rsp)` (the dispatch
lock's "was panicking", `0`) and `120(%rsp)` (the lock's address, the `Pool` plus `536`); the job's three words, the
counters zeroed, the dispatch lock taken (`1`) and not poisoned, the panic lock free and not poisoned, no payload,
the workers. -/
def wPub : List Write :=
  [⟨0, 88, 4, .lit 0⟩, ⟨0, 128, 8, .bin .add .W64 (.var 83) (.lit 536)⟩, ⟨rPool, 128, 8, .lit 0⟩,
    ⟨rPool, 256, 8, .lit 0⟩, ⟨rPool, 384, 8, .lit 0⟩, ⟨rPool, 512, 8, .ptr 0 328⟩, ⟨rPool, 520, 8, .label gPowersVt⟩,
    ⟨rPool, 528, 8, tasksS⟩, ⟨rPool, 536, 4, .lit 1⟩, ⟨rPool, 540, 1, .lit 0⟩, ⟨rPool, 544, 4, .lit 0⟩,
    ⟨rPool, 548, 1, .lit 0⟩, ⟨rPool, 552, 8, .lit 0⟩, ⟨rPool, 576, 8, .var 86⟩, ⟨rPool, 584, 8, nThreads⟩]

/-! ## The wake loop -/

/-- The wake loop's registers: RBP the counter, RBX the limit, R12 `syscall`, R13 the `Pool`, R14 the workers. -/
def regsW : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .var 90), (.rbp, .var 89), (.r12, .label "syscall"), (.r13, .var 83), (.r14, .var 86),
    (.r15, .var 22)]

/-- Worker `t + 1` at the counter. -/
def aliasW : List (Sym × Nat × Int) := aliasD ++ [(.bin .add .W64 (.var 86) (.var 89), rD, -24)]

/-- **The wake loop's head** (`.LBB325_81`, 551): worker `t + 1` (region `rD`). -/
def cWH : Cut2 where
  i := 551
  rs := rsD ++ [(88, 24)]
  regs := regsW
  words := wFr ++ wStatics ++ wPub
  bounds := boundsD
  aliases := aliasW
  dirty := dirtyD
  born := [rPool, rD]
  labels := labs1
  ro := roD ++ [rD]

/-- **A parked started worker** (559): RSI its thread's handle (ghost 92), its parker word (region `rD + 1`); the
futex wake returns to 570. -/
def cWP : Cut2 where
  i := 559
  rs := rsD ++ [(88, 24), (91, 4)]
  regs := regsW ++ [(.rsi, .var 92)]
  words := wFr ++ wStatics ++ wPub
  bounds := boundsD
  aliases := aliasW ++ [(.var 92, rD + 1, -40)]
  dirty := dirtyD
  born := [rPool, rD, rD + 1]
  labels := labs1
  ro := roD ++ [rD]
  ret := 570

/-- **After the futex wake** (570). -/
def cWF : Cut2 where
  i := 570
  rs := rsD
  regs := regsW
  words := wFr ++ wStatics ++ wPub
  bounds := boundsD
  aliases := aliasD
  dirty := dirtyD
  born := [rPool]
  labels := labs1
  ro := roD

/-! ## `drain` and the join -/

/-- **`drain`'s call** (`.LBB325_36`, 268): R13 the `Pool`. -/
def cS : Cut2 where
  i := 268
  rs := rsD
  regs := [(.rsp, .ptr 0 8), (.r13, .var 83), (.r15, .var 22)]
  words := wFr ++ wStatics ++ wPub
  bounds := boundsD
  aliases := aliasD
  dirty := dirtyD
  born := [rPool]
  labels := labs1
  ro := roD
  ret := 272

/-- The `Pool` at `drain`'s return (`JoinAt`): `entry` and `exited` `0`, the dispatch lock taken, the panic lock
free, no payload; `drain` writes only below `entry`. -/
def wJoin : List Write :=
  [⟨0, 88, 4, .lit 0⟩, ⟨0, 128, 8, .bin .add .W64 (.var 83) (.lit 536)⟩, ⟨rPool, 256, 8, .lit 0⟩,
    ⟨rPool, 384, 8, .lit 0⟩, ⟨rPool, 536, 4, .lit 1⟩, ⟨rPool, 540, 1, .lit 0⟩, ⟨rPool, 544, 4, .lit 0⟩,
    ⟨rPool, 548, 1, .lit 0⟩, ⟨rPool, 552, 8, .lit 0⟩, ⟨rPool, 576, 8, .var 86⟩, ⟨rPool, 584, 8, nThreads⟩]

/-- **After `drain`** (272): the join. -/
def cJ : Cut2 where
  i := 272
  rs := rsD
  regs := [(.rsp, .ptr 0 8), (.r13, .var 83), (.r15, .var 22)]
  words := wFr ++ wStatics ++ wJoin
  bounds := boundsD
  aliases := aliasD
  dirty := dirtyD
  born := [rPool]
  labels := labs1
  ro := roD

/-- The inline path's chunk loop's head (`.LBB325_57`, 377). -/
def inlineHead : Nat := 377

/-- D1's cuts' directives. -/
def cutsD : List Nat := [215, 268, 272, 339, 377, 551, 559, 570] ++ stopSites

end

end ProverAsm.Layout.X64.Build
