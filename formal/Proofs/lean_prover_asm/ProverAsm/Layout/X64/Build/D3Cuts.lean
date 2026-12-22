module

public import ProverAsm.Layout.X64.Build.S3Cut

/-!
# `write_committed`'s `run` dispatch (D3): its cuts

D3 runs from `cD3` (1856) to `c4` (`.LBB325_326`, 2009, S4's start). It checks `IN_TASK` clear (else `panic_fmt`)
and sets it, then reads `TOPOLOGY`: with fewer than `513` rows or fewer than two threads it calls `for_each` on
`run`'s job serially (2008); else it publishes the job in the pool, wakes the workers (2311 to 2330), calls `drain`
(1933) and joins (1934 to 2002). Both paths meet at `c4`, `IN_TASK` still set.

The job's environment is in the frame (`wJob3`, written at 1858 to 1877): the pair at `928(%rsp)` points at
`1344(%rsp)`, whose words are the blocks' count's address, the `Blocks`' buffer, the rows, the depth's address,
the extent's capacity's (`2192(%rsp)`, `-1`: no extent), `q_keccak`'s window's and the padding's.

The wake loop's add worker `t + 1` (region `rs3.length`, ghost 216, `wp + 24 t + 24`, the counter R12 `24 t`
ghost 217, the limit RBX `24 (T - 1)` ghost 218) and, for a parked started worker, its thread's parker word (the
next region, ghost 220, the handle ghost 219 plus `40`), as D1's.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- `run`'s job's vtable. -/
def runVt : Label := ".Lanon.1c3fde9392cb6b7d548c96c127253740.20"

/-- `parallel::for_each` of `run`'s job, the serial path's call. -/
def forEachRunLabel : Label :=
  "_RNCINvCsbEINLP2WzYj_8parallel8for_eachNCNvNtCsgcXrHLfkoV6_21keccak_gkr_x86v3clmul7witness3runs_0E0BG_"

/-- `parallel::drain`. -/
def drainLabel : Label := "_RNvCsbEINLP2WzYj_8parallel5drain"

/-- `run`'s job's environment (1858 to 1877, each `+ 8`): `q_keccak`'s window (`320(%rsp)`), the rounded rows
(`328`), `50` (`336`), the blocks (`816`), no extent (`2192`, `-1`), the environment's words at `1344` (the blocks'
address, the `Blocks`' buffer, the rows, the depth's address, the extent's, the window's, the padding's) and its
address at `928`. -/
def wJob3 : List Write :=
  [⟨0, 328, 8, .var 204⟩, ⟨0, 336, 8, .var 212⟩, ⟨0, 344, 8, .lit 50⟩, ⟨0, 824, 8, nBlk⟩,
    ⟨0, 2200, 8, .lit 18446744073709551615⟩, ⟨0, 1352, 8, .ptr 0 824⟩, ⟨0, 1360, 8, .var 28⟩,
    ⟨0, 1368, 8, .var 29⟩, ⟨0, 1376, 8, .ptr 0 312⟩, ⟨0, 1384, 8, .ptr 0 2200⟩, ⟨0, 1392, 8, .ptr 0 328⟩,
    ⟨0, 1400, 8, .ptr 0 856⟩, ⟨0, 936, 8, .ptr 0 1352⟩]

/-- D3's words: `cD3`'s but `104(%rsp)` (`taus[KECCAK] & 63`, overwritten at 1912), `IN_TASK` and the `Pool`
(each cut states them); the job's. -/
def wD3 : List Write :=
  (w3L ++ wBL).filter (fun w => !(w.r == 0 && w.off == 112) && w.r != 4 && w.r != rPool) ++
    [⟨0, 168, 8, .var 206⟩, ⟨0, 304, 8, .var 214⟩, ⟨0, 312, 8, .lit 12⟩, ⟨0, 856, 8, .var 207⟩,
      ⟨0, 864, 8, .var 208⟩, ⟨0, 2144, 8, .var 214⟩] ++ wJob3

/-- `IN_TASK` set. -/
def wSet3 : List Write := [⟨4, 0, 1, .lit 1⟩]

/-- The published job and the `Pool` at the wake loop and `drain`'s call: `104(%rsp)` (the dispatch lock's "was
panicking", `0`) and `96(%rsp)` (the lock's address, the `Pool` plus `536`); the counters zeroed, the job's three
words, the dispatch lock taken, the panic lock free, no payload, the workers. -/
def wPub3 : List Write :=
  [⟨0, 112, 4, .lit 0⟩, ⟨0, 104, 8, .bin .add .W64 (.var 83) (.lit 536)⟩, ⟨rPool, 128, 8, .lit 0⟩,
    ⟨rPool, 256, 8, .lit 0⟩, ⟨rPool, 384, 8, .lit 0⟩, ⟨rPool, 512, 8, .ptr 0 936⟩, ⟨rPool, 520, 8, .label runVt⟩,
    ⟨rPool, 528, 8, .var 213⟩, ⟨rPool, 536, 4, .lit 1⟩, ⟨rPool, 540, 1, .lit 0⟩, ⟨rPool, 544, 4, .lit 0⟩,
    ⟨rPool, 548, 1, .lit 0⟩, ⟨rPool, 552, 8, .lit 0⟩, ⟨rPool, 576, 8, .var 86⟩, ⟨rPool, 584, 8, nThreads⟩]

/-- The `Pool` at `drain`'s return (`JoinAt`), as D1's `wJoin`. -/
def wJoin3 : List Write :=
  [⟨0, 112, 4, .lit 0⟩, ⟨0, 104, 8, .bin .add .W64 (.var 83) (.lit 536)⟩, ⟨rPool, 256, 8, .lit 0⟩,
    ⟨rPool, 384, 8, .lit 0⟩, ⟨rPool, 536, 4, .lit 1⟩, ⟨rPool, 540, 1, .lit 0⟩, ⟨rPool, 544, 4, .lit 0⟩,
    ⟨rPool, 548, 1, .lit 0⟩, ⟨rPool, 552, 8, .lit 0⟩, ⟨rPool, 576, 8, .var 86⟩, ⟨rPool, 584, 8, nThreads⟩]

/-- The words D3's cuts and `c4` share: `wD3`, `IN_TASK` set. -/
def wD3s : List Write := wD3 ++ wSet3

/-- A cut of D3 at `i`: S3's regions and facts. -/
def cutD3 (i : Nat) (regs : List (Reg64 × Sym)) (words : List Write) : Cut2 where
  i := i
  rs := rs3
  regs := regs
  words := words
  bounds := boundsD
  aliases := c3.aliases
  dirty := c3.dirty
  born := c3.born
  labels := labs1
  ro := c3.ro

/-! ## The wake loop -/

/-- The wake loop's worker region. -/
abbrev rW : Nat := rs3.length

/-- The wake loop's registers: RBX the limit, RBP the `Pool`, R12 the counter, R13 the padding's buffer, R14 the
workers, R15 `syscall`. -/
def regsW3 : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .var 218), (.rbp, .var 83), (.r12, .var 217), (.r13, .var 211), (.r14, .var 86),
    (.r15, .label "syscall")]

/-- Worker `t + 1` at the counter. -/
def aliasW3 : List (Sym × Nat × Int) := c3.aliases ++ [(.bin .add .W64 (.var 86) (.var 217), rW, -24)]

/-- **The wake loop's head** (`.LBB325_377`, 2311): worker `t + 1`. -/
def cWH3 : Cut2 :=
  { cutD3 2311 regsW3 (wD3s ++ wPub3) with
    rs := rs3 ++ [(216, 24)], aliases := aliasW3, born := c3.born ++ [rW], ro := c3.ro ++ [rW] }

/-- **A parked started worker** (2319): RSI its thread's handle (ghost 219), its parker word. -/
def cWP3 : Cut2 :=
  { cutD3 2319 (regsW3 ++ [(.rsi, .var 219)]) (wD3s ++ wPub3) with
    rs := rs3 ++ [(216, 24), (220, 4)], aliases := aliasW3 ++ [(.var 219, rW + 1, -40)],
    born := c3.born ++ [rW, rW + 1], ro := c3.ro ++ [rW], ret := 2330 }

/-- **After the futex wake** (2330). -/
def cWF3 : Cut2 := cutD3 2330 regsW3 (wD3s ++ wPub3)

/-! ## `drain` and the join -/

/-- **`drain`'s call** (`.LBB325_309`, 1930): RBP the `Pool`, R13 the padding's buffer. -/
def cS3 : Cut2 :=
  { cutD3 1930 [(.rsp, .ptr 0 8), (.rbp, .var 83), (.r13, .var 211)] (wD3s ++ wPub3) with ret := 1934 }

/-- **After `drain`** (1934): the join. -/
def cJ3 : Cut2 := cutD3 1934 [(.rsp, .ptr 0 8), (.rbp, .var 83), (.r13, .var 211)] (wD3s ++ wJoin3)

/-! ## S4's start -/

/-- **S4's start** (`.LBB325_326`, 2009): R13 the padding's buffer, R14 the program, R15 the padding's capacity;
the `Pool` between two dispatches; the padding block's `free` returns to 2022. -/
def c4 : Cut2 :=
  { cutD3 2009 [(.rsp, .ptr 0 8), (.r13, .var 211), (.r14, .var Reg64.r12.idx), (.r15, .var 206)]
      (wD3s ++ wPool) with ret := 2022 }

/-- D3's cuts' directives. -/
def cutsD3 : List Nat := [1930, 1934, 2009, 2311, 2319, 2330] ++ stopSites

end

end ProverAsm.Layout.X64.Build
