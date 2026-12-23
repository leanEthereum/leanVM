module

public import ProverAsm.Layout.X64.Build.D4Cuts

/-!
# The bytecode counters' dispatch (S5 and D5): their cuts

S5 runs from `c6` (2382) to the dispatch's start `cT5` (`.LBB325_399`, 2447): the counters' job's environment in
the frame (`wJob5`: `296(%rsp)` `&1264(%rsp)` and the trace, `2176(%rsp)`, `2184(%rsp)` the chunk width,
`848(%rsp)`, `1704(%rsp)`, `1344(%rsp)` window `4`'s buffer, the width and its length), the width
`max(⌈len / 32 T⌉, 64)` clamped to `[1, len]` by a first `div` (2404 or 2409, to `cW5`, 2431) and the tasks
`⌈len / w⌉` by a second (2439 or 2445). D5 runs from `cT5` to `c7` (`.LBB325_426`, 2581, S6's start): `IN_TASK`
checked clear and set, then with fewer than two tasks or one thread the closure inline (`.LBB325_441`, 2678, a
`div` each task, 2706 or 2715, and a loop over the task's slots), else the job published, the workers woken (the
wake loop's third copy, 2771 to 2789), `drain` (2507) and the join.

Ghosts from 244: window `4`'s buffer 244 and length 245, the width 246, the tasks 247, `len + w - 1` 248, the task
252, the slot's index 255, the trace's `pc` count 256, the task's words' address 257, the slot's byte offset 258 and
its end 259; a `div`'s quotient and remainder 250 and 251 (no cut's). The wake loop's are D3's (216 to 220).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The counters' job's vtable. -/
def ctrVt : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.17"

/-- The frame words S5 overwrites (each `+ 8`). -/
def clobS5 (o : Nat) : Bool :=
  o == 248 || o == 256 || o == 304 || o == 312 || o == 824 || o == 856 || o == 864 || o == 1352 || o == 1360 ||
    o == 1368 || o == 1712 || o == 2184 || o == 2192

/-- S5's words before the job: D4's but those S5 overwrites. -/
def wS5 : List Write := wD4.filter fun w => !(w.r == 0 && clobS5 w.off)

/-- The job's environment once the width is known (2385 to 2430). -/
def wJob5a : List Write :=
  [⟨0, 304, 8, .ptr 0 1272⟩, ⟨0, 312, 8, .ptr 1 56⟩, ⟨0, 2184, 8, .ptr 0 304⟩, ⟨0, 2192, 8, .var 246⟩,
    ⟨0, 856, 8, .ptr 0 2184⟩, ⟨0, 864, 8, .ptr 0 2192⟩, ⟨0, 1712, 8, .ptr 0 856⟩, ⟨0, 1352, 8, .var 244⟩,
    ⟨0, 1360, 8, .var 246⟩, ⟨0, 1368, 8, .var 245⟩]

/-- The job's closure's environment (2449 to 2454): `240(%rsp)`, `816(%rsp)`. -/
def wJob5b : List Write := [⟨0, 248, 8, .ptr 0 1712⟩, ⟨0, 256, 8, .ptr 0 1352⟩, ⟨0, 824, 8, .ptr 0 248⟩]

/-- **After the width** (2431): RBX window `4`'s length, R14 its buffer, R15 the width. -/
def cW5 : Cut2 :=
  cutD3 2431 [(.rsp, .ptr 0 8), (.rbx, .var 245), (.r12, .ptr rOut 0), (.r14, .var 244), (.r15, .var 246)]
    (wS5 ++ wPool ++ wJob5a)

/-- **The dispatch's start** (`.LBB325_399`, 2447): RBX the tasks, RBP `len + w - 1`, R15 the width. -/
def cT5 : Cut2 :=
  cutD3 2447 [(.rsp, .ptr 0 8), (.rbx, .var 247), (.rbp, .var 248), (.r12, .ptr rOut 0), (.r15, .var 246)]
    (wS5 ++ wPool ++ wJob5a)

/-- D5's words: `IN_TASK` set, the job's. -/
def wD5s : List Write := (wS5.filter fun w => w.r != 4) ++ wJob5a ++ wJob5b ++ wSet3

/-- The published job and the `Pool`: `112(%rsp)` "was panicking" `0`; the job `&816(%rsp)`, its vtable, the tasks. -/
def wPub5 : List Write :=
  [⟨0, 120, 4, .lit 0⟩, ⟨rPool, 128, 8, .lit 0⟩, ⟨rPool, 256, 8, .lit 0⟩, ⟨rPool, 384, 8, .lit 0⟩,
    ⟨rPool, 512, 8, .ptr 0 824⟩, ⟨rPool, 520, 8, .label ctrVt⟩, ⟨rPool, 528, 8, .var 247⟩, ⟨rPool, 536, 4, .lit 1⟩,
    ⟨rPool, 540, 1, .lit 0⟩, ⟨rPool, 544, 4, .lit 0⟩, ⟨rPool, 548, 1, .lit 0⟩, ⟨rPool, 552, 8, .lit 0⟩,
    ⟨rPool, 576, 8, .var 86⟩, ⟨rPool, 584, 8, nThreads⟩]

/-- The `Pool` at `drain`'s return. -/
def wJoin5 : List Write :=
  [⟨0, 120, 4, .lit 0⟩, ⟨rPool, 256, 8, .lit 0⟩, ⟨rPool, 384, 8, .lit 0⟩, ⟨rPool, 536, 4, .lit 1⟩,
    ⟨rPool, 540, 1, .lit 0⟩, ⟨rPool, 544, 4, .lit 0⟩, ⟨rPool, 548, 1, .lit 0⟩, ⟨rPool, 552, 8, .lit 0⟩,
    ⟨rPool, 576, 8, .var 86⟩, ⟨rPool, 584, 8, nThreads⟩]

/-- The dispatch lock's address, R13 from 2473. -/
def lock5 : Sym := .bin .add .W64 (.var 83) (.lit 536)

/-- The wake loop's registers: as D3's, R13 the dispatch lock. -/
def regsW5 : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .var 218), (.rbp, .var 83), (.r12, .var 217), (.r13, lock5), (.r14, .var 86),
    (.r15, .label "syscall")]

/-- **The wake loop's head** (`.LBB325_454`, 2771): worker `t + 1`. -/
def cWH5 : Cut2 :=
  { cutD3 2771 regsW5 (wD5s ++ wPub5) with
    rs := rs3 ++ [(216, 24)], aliases := aliasW3, born := c3.born ++ [rW], ro := c3.ro ++ [rW] }

/-- **A parked started worker** (2779): RSI its thread's handle, its parker word. -/
def cWP5 : Cut2 :=
  { cutD3 2779 (regsW5 ++ [(.rsi, .var 219)]) (wD5s ++ wPub5) with
    rs := rs3 ++ [(216, 24), (220, 4)], aliases := aliasW3 ++ [(.var 219, rW + 1, -40)],
    born := c3.born ++ [rW, rW + 1], ro := c3.ro ++ [rW], ret := 2789 }

/-- **After the futex wake** (2789). -/
def cWF5 : Cut2 := cutD3 2789 regsW5 (wD5s ++ wPub5)

/-- **`drain`'s call** (`.LBB325_409`, 2505): RBP the `Pool`, R13 the dispatch lock. -/
def cS5 : Cut2 :=
  { cutD3 2505 [(.rsp, .ptr 0 8), (.rbp, .var 83), (.r13, lock5)] (wD5s ++ wPub5) with ret := 2508 }

/-- **After `drain`** (2508): the join. -/
def cJ5 : Cut2 := cutD3 2508 [(.rsp, .ptr 0 8), (.rbp, .var 83), (.r13, lock5)] (wD5s ++ wJoin5)

/-! ## The inline closure -/

/-- The inline closure's registers at task `c` (ghost 252): RBX the tasks, RCX the panic's label, R9 `&240(%rsp)`,
R11 `-c`, R13 `c`, R15 `8 c`. -/
def regsI5 : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .var 247), (.rcx, .label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.176"),
    (.r9, .ptr 0 248), (.r11, .bin .mul .W64 (.var 252) (.lit 18446744073709551615)), (.r13, .var 252),
    (.r15, .bin .mul .W64 (.var 252) (.lit 8))]

/-- **The inline closure's task loop** (`.LBB325_443`, 2693): task `c`. -/
def cI5 : Cut2 := cutD3 2693 regsI5 (wD5s ++ wPool)

/-- The slot loop's registers: RAX `&1264(%rsp)`, RDX the trace, RDI the slot's index (ghost 255), R8 its end, R10
the trace's `pc` count, R12 the task's words, R14 the byte offset. -/
def regsJ5 : List (Reg64 × Sym) :=
  regsI5 ++ [(.rax, .ptr 0 1272), (.rdx, .ptr 1 56), (.rdi, .var 255), (.r8, .var 259), (.r10, .var 256),
    (.r12, .var 257), (.r14, .var 258)]

/-- Where `(%x,%y,4)` is. -/
def idx4 (x y : Sym) : Sym := mkAdd64 (mkAdd64 x (mkBin .mul .W64 y (.lit 4))) (.lit 0)

/-- **A slot, its index checked** (2748): the slot's `pc` (region `rN`, at the trace's `pc` buffer). -/
def cJ5a : Cut2 :=
  { cutD3 2748 regsJ5 (wD5s ++ wPool) with
    rs := rs3 ++ [(260, 4)], aliases := c3.aliases ++ [(idx4 (.load 1 256 8) (.var 255), rN, 0)],
    born := c3.born ++ [rN], ro := c3.ro ++ [rN] }

/-- Where `x + y` is (`(%x,%y)`). -/
def add2 (x y : Sym) : Sym := mkAdd64 (mkAdd64 x y) (.lit 0)

/-- **A slot, its `pc` checked** (2753): RBP the `pc` (ghost 261); its `g_powers` entry (region `rN`) and the slot's
word (region `rN + 1`). -/
def cJ5b : Cut2 :=
  { cutD3 2753 (regsJ5 ++ [(.rbp, .var 261)]) (wD5s ++ wPool) with
    rs := rs3 ++ [(262, 8), (263, 8)]
    aliases := c3.aliases ++ [(idx8 (.var 22) (.var 261), rN, 0), (add2 (.var 257) (.var 258), rN + 1, 0)]
    born := c3.born ++ [rN, rN + 1], ro := c3.ro ++ [rN] }

/-- **S6's start** (`.LBB325_426`, 2581): RBP the program, R12 the output words' buffer; `IN_TASK` set. -/
def c7 : Cut2 :=
  { cutD3 2581 [(.rsp, .ptr 0 8), (.rbp, .var Reg64.r12.idx), (.r12, .ptr rOut 0)]
      (wS5.filter (fun w => w.r != 4) ++ wSet3 ++ wPool) with ret := 2586 }

/-! ## The panics -/

/-- `recommended_chunk_size`'s divisor `num_threads() * 32` zero (`7827`, `panic_const_div_by_zero`, from `c6`). -/
def pDiv5 : List (SBool × Bool) :=
  [(.cmp .eq .W64 (.bin .shl .W64 (.bin .add .W64 (.var 85) (.var 84)) (.lit 5)) (.lit 0), true)]

/-- No worker with at least two threads (`7161`, from `cT5`). -/
def pThreads5 : List (SBool × Bool) :=
  [(.cmp .eq .W64 (.bin .and .W64 (.bin .add .W64 (.var 84) (.var 85)) (.bin .add .W64 (.var 84) (.var 85)))
      (.lit 0), true),
    (.or (.cmp .ult .W64 (.bin .add .W64 (.var 85) (.var 84)) (.lit 1))
      (.cmp .eq .W64 (.bin .add .W64 (.var 85) (.var 84)) (.lit 1)), false)]

/-- The inline closure's chunk width zero (`7545`, `chunks_mut`'s assertion, from `cI5`). -/
def pW5 : List (SBool × Bool) := [(.cmp .eq .W64 (.bin .and .W64 (.var 246) (.var 246)) (.lit 0), true)]

/-- The tasks `⌈len / w⌉` after the inline closure's `div` (ghosts 250 and 251). -/
def tasksI5 : Sym :=
  .bin .sub .W64 (.bin .sub .W64 (.var 250) (.lit 18446744073709551615))
    (.ite (.cmp .ult .W64 (.var 251) (.lit 1)) (.lit 1) (.lit 0))

/-- Task `c`'s first slot `w c` past `bytecode_count`'s length (`7494`, `slice_index_fail`, after the inline
closure's `div`): `c` below the tasks and `w c` not the length. -/
def pStart5 : List (SBool × Bool) :=
  [(.not (.cmp .ult .W64 (.bin .mul .W64 (.var 246) (.var 252)) (.load 1 264 8)), true),
    (.cmp .eq .W64 (.var 245) (.bin .mul .W64 (.var 246) (.var 252)), false),
    (.not (.cmp .ult .W64 (.var 252) tasksI5), false)]

/-- A slot's counter past `g_powers`' length (ghost 26) (`7494`, from `cJ5a`). -/
def pIdx5 : List (SBool × Bool) :=
  [(.or (.cmp .ult .W64 (.var 26) (.load rN 0 4)) (.cmp .eq .W64 (.var 26) (.load rN 0 4)), true)]

/-- The next slot's index past `bytecode_count`'s length (ghost 256) before the chunk's end (`7494`, from
`cJ5b`). -/
def pSlot5 : List (SBool × Bool) :=
  [(.not (.cmp .ult .W64 (.bin .add .W64 (.var 255) (.lit 1)) (.var 256)), true),
    (.not (.cmp .eq .W64 (.var 259) (.bin .add .W64 (.lit 8) (.var 258))), true)]

/-- **The panics a walk of S5 or D5 from `A` may reach**, each by the conditions its leaf carries, which the proofs
refute (none is a stop of the run). -/
def panicsD5 (A : Cut2) : List (List (SBool × Bool)) :=
  if A.i == 2382 then [pDiv5] else if A.i == 2447 then [pThreads5] else if A.i == 2693 then [pW5, pStart5]
  else if A.i == 2748 then [pIdx5] else if A.i == 2753 then [pSlot5] else []

/-- S5's and D5's cuts' directives. -/
def cutsD5 : List Nat := [2431, 2447, 2505, 2508, 2581, 2693, 2748, 2753, 2771, 2779, 2789] ++ stopSites

/-- S5's and D5's cut at directive `i`. -/
def cutD5 : Nat → Option Cut2
  | 2431 => some cW5 | 2447 => some cT5 | 2505 => some cS5 | 2508 => some cJ5 | 2581 => some c7
  | 2693 => some cI5 | 2748 => some cJ5a | 2753 => some cJ5b | 2771 => some cWH5 | 2779 => some cWP5
  | 2789 => some cWF5 | _ => none

end

end ProverAsm.Layout.X64.Build
