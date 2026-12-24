module

public import ProverAsm.Layout.X64.Build.S4Cuts

/-!
# The memory image's dispatch (D4): its cuts

D4 runs from `c5` (2158) to `c6` (`.LBB325_391`, 2382, S5's start). With a memory of at least `1024` cells it sets
up the memory image's job (`1344(%rsp)`: the execution, `&2168(%rsp)` the page's log-size `16`, `&928(%rsp)`,
`&960(%rsp)` the four windows' buffers), checks `IN_TASK` clear and sets it, and with fewer than `2048` cells or
fewer than two threads calls the job's closure itself (2335, back at `cR4`, 2336); else it publishes the job, wakes
the workers (the wake loop's second copy, 3437 to 3465), calls `drain` (2231) and joins (2232 to 2300). Both clear
`IN_TASK` at 2337 and go to `c6`.

With fewer than `1024` cells it fills the four columns itself (2162 to 2381): from the pages' buffer's first word
(`cP4`, 2165, region `rN`), its first page or none, the loop's head (`.LBB325_386`, `cL4`, 2348) at cell `i`
(ghost 233): the cell (`cC4`, 2362: the page's cell `i`, or `Cell::UNWRITTEN` at `.Lanon…178`, region `rN`, ghost
234), then its `g_powers` entry and the four columns' words `i` (`cG4`, 2370: regions `rN` to `rN + 4`).

Ghosts from 231: the pages' buffer 231, the first page or `0` 232, the cell's index 233, the cell 234, its index
into `g_powers` 235, the entry 236, the cell's words `16`, `0`, `8` 237 to 239, the columns' words 240 to 243.
The wake loop's are D3's (216 to 220).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The first region past S3's. -/
abbrev rN : Nat := rs3.length

/-- The memory image's job's vtable. -/
def memVt : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.35"

/-- The memory image's closure, called directly. -/
def memClosure : Label := "_RNCNCNvNtNtCsfRVUItdVKpH_23lean_vm_core_x86v3clmul3cpu6layout5builds3_0s0_0B9_"

/-- `Cell::UNWRITTEN`. -/
def unwrittenLabel : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.178"

/-- D4's words: `c5`'s but `112(%rsp)` and `160(%rsp)`, which the dispatch overwrites, and the `Pool` (each cut
states it). -/
def wD4 : List Write := c5.words.filter fun w => !(w.r == 0 && (w.off == 120 || w.off == 168)) && w.r != rPool

/-- D4's words between two dispatches. -/
def wD4p : List Write := wD4 ++ wPool

/-- The job's environment at `1344(%rsp)` (each `+ 8`): the execution, `&2168(%rsp)`, `&928(%rsp)`, `&960(%rsp)`. -/
def wJob4 : List Write :=
  [⟨0, 1352, 8, .ptr 1 0⟩, ⟨0, 1360, 8, .ptr 0 2176⟩, ⟨0, 1368, 8, .ptr 0 936⟩, ⟨0, 1376, 8, .ptr 0 968⟩]

/-- The tasks, `len >> 10`. -/
def tasks4 : Sym := .bin .shr .W64 (.var 24) (.lit 10)

/-- D4's words once the job is set up: `IN_TASK` set (`wD4`'s cleared byte dropped). -/
def wD4s : List Write := (wD4.filter fun w => w.r != 4) ++ wJob4 ++ wSet3

/-- The published job and the `Pool` (as D3's `wPub3`): `160(%rsp)` "was panicking" `0`, `112(%rsp)` the lock's
address. -/
def wPub4 : List Write :=
  [⟨0, 168, 4, .lit 0⟩, ⟨0, 120, 8, .bin .add .W64 (.var 83) (.lit 536)⟩, ⟨rPool, 128, 8, .lit 0⟩,
    ⟨rPool, 256, 8, .lit 0⟩, ⟨rPool, 384, 8, .lit 0⟩, ⟨rPool, 512, 8, .ptr 0 1352⟩, ⟨rPool, 520, 8, .label memVt⟩,
    ⟨rPool, 528, 8, tasks4⟩, ⟨rPool, 536, 4, .lit 1⟩, ⟨rPool, 540, 1, .lit 0⟩, ⟨rPool, 544, 4, .lit 0⟩,
    ⟨rPool, 548, 1, .lit 0⟩, ⟨rPool, 552, 8, .lit 0⟩, ⟨rPool, 576, 8, .var 86⟩, ⟨rPool, 584, 8, nThreads⟩]

/-- The `Pool` at `drain`'s return. -/
def wJoin4 : List Write :=
  [⟨0, 168, 4, .lit 0⟩, ⟨0, 120, 8, .bin .add .W64 (.var 83) (.lit 536)⟩, ⟨rPool, 256, 8, .lit 0⟩,
    ⟨rPool, 384, 8, .lit 0⟩, ⟨rPool, 536, 4, .lit 1⟩, ⟨rPool, 540, 1, .lit 0⟩, ⟨rPool, 544, 4, .lit 0⟩,
    ⟨rPool, 548, 1, .lit 0⟩, ⟨rPool, 552, 8, .lit 0⟩, ⟨rPool, 576, 8, .var 86⟩, ⟨rPool, 584, 8, nThreads⟩]

/-- The wake loop's registers: as D3's, R13 `&1264(%rsp)`. -/
def regsW4 : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbx, .var 218), (.rbp, .var 83), (.r12, .var 217), (.r13, .ptr 0 1272), (.r14, .var 86),
    (.r15, .label "syscall")]

/-- **The wake loop's head** (`.LBB325_534`, 3447): worker `t + 1`. -/
def cWH4 : Cut2 :=
  { cutD3 3447 regsW4 (wD4s ++ wPub4) with
    rs := rs3 ++ [(216, 24)], aliases := aliasW3, born := c3.born ++ [rW], ro := c3.ro ++ [rW] }

/-- **A parked started worker** (3455): RSI its thread's handle, its parker word. -/
def cWP4 : Cut2 :=
  { cutD3 3455 (regsW4 ++ [(.rsi, .var 219)]) (wD4s ++ wPub4) with
    rs := rs3 ++ [(216, 24), (220, 4)], aliases := aliasW3 ++ [(.var 219, rW + 1, -40)],
    born := c3.born ++ [rW, rW + 1], ro := c3.ro ++ [rW], ret := 3465 }

/-- **After the futex wake** (3465). -/
def cWF4 : Cut2 := cutD3 3465 regsW4 (wD4s ++ wPub4)

/-- **`drain`'s call** (`.LBB325_359`, 2229): RBP the `Pool`, R13 `&1264(%rsp)`; R12 is reloaded after the join. -/
def cS4 : Cut2 :=
  { cutD3 2229 [(.rsp, .ptr 0 8), (.rbp, .var 83), (.r13, .ptr 0 1272)] (wD4s ++ wPub4) with ret := 2232 }

/-- **After `drain`** (2232): the join. -/
def cJ4 : Cut2 := cutD3 2232 [(.rsp, .ptr 0 8), (.rbp, .var 83), (.r13, .ptr 0 1272)] (wD4s ++ wJoin4)

/-- **After the closure's direct call** (2336): R12 the output words' buffer, R13 `&1264(%rsp)`, R14 `IN_TASK`,
R15 the windows. -/
def cR4 : Cut2 :=
  cutD3 2336 [(.rsp, .ptr 0 8), (.r12, .ptr rOut 0), (.r13, .ptr 0 1272), (.r14, inTaskS), (.r15, .ptr rWin 0)]
    (wD4s ++ wPool)

/-! ## The small memory's fill -/

/-- The small fill's registers: RCX, RDX, R9 the panics' and `Cell::UNWRITTEN`'s labels, R12 the output words'
buffer, R13 `&1264(%rsp)`, R15 the windows. -/
def regsL4 : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.r12, .ptr rOut 0), (.rcx, .label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.179"),
    (.rdx, .label ".Lanon.fa7bb112913a791c48da4d7d7df50f96.146"), (.r9, .label unwrittenLabel),
    (.r13, .ptr 0 1272), (.r15, .ptr rWin 0)]

/-- **The pages' buffer's first word** (2165): RAX it (region `rN`, ghost 231), RCX the execution. -/
def cP4 : Cut2 :=
  { cutD3 2165 [(.rsp, .ptr 0 8), (.rax, .ptr rN 0), (.rcx, .ptr 1 0), (.r12, .ptr rOut 0), (.r13, .ptr 0 1272),
      (.r15, .ptr rWin 0)] wD4p with
    rs := rs3 ++ [(231, 8)], ro := c3.ro ++ [rN] }

/-- **The small fill's head** (`.LBB325_386`, 2348): RAX the first page or `0` (ghost 232), R8 the cell (233). -/
def cL4 : Cut2 := cutD3 2348 (regsL4 ++ [(.rax, .var 232), (.r8, .var 233)]) wD4p

/-- **The cell** (`.LBB325_389`, 2362): RDI it (region `rN`, ghost 234), R10 `&1264(%rsp)`. -/
def cC4 : Cut2 :=
  { cutD3 2362 (regsL4 ++ [(.rax, .var 232), (.r8, .var 233), (.rdi, .ptr rN 0), (.r10, .ptr 0 1272)]) wD4p with
    rs := rs3 ++ [(234, 32)], ro := c3.ro ++ [rN] }

/-- Where `(%x,%y,8)` is, `x` and `y` the registers' values. -/
def idx8 (x y : Sym) : Sym := mkAdd64 (mkAdd64 x (mkBin .mul .W64 y (.lit 8))) (.lit 0)

/-- **The cell's `g_powers` entry and the columns' words** (2370): R10 `g_powers`' buffer, R11 the cell's index into
it (ghost 235); RSI, RBX, RDI the cell's words `16`, `0`, `8` (237 to 239); the entry (region `rN`, ghost 236) and
the four columns' words `i` (regions `rN + 1` to `rN + 4`, ghosts 240 to 243). -/
def cG4 : Cut2 :=
  { cutD3 2370 (regsL4 ++ [(.rax, .var 232), (.r8, .var 233), (.r10, .var 22), (.r11, .var 235), (.rsi, .var 237),
      (.rbx, .var 238), (.rdi, .var 239)]) wD4p with
    rs := rs3 ++ [(236, 8), (240, 8), (241, 8), (242, 8), (243, 8)]
    aliases := c3.aliases ++ [(idx8 (.var 22) (.var 235), rN, 0), (idx8 (.var 227) (.var 233), rN + 1, 0),
      (idx8 (.var 228) (.var 233), rN + 2, 0), (idx8 (.var 229) (.var 233), rN + 3, 0),
      (idx8 (.var 230) (.var 233), rN + 4, 0)]
    born := c3.born ++ [rN, rN + 1, rN + 2, rN + 3, rN + 4]
    ro := c3.ro ++ [rN] }

/-- **S5's start** (`.LBB325_391`, 2382): R12 the output words' buffer, R13 `&1264(%rsp)`, R15 the windows;
`IN_TASK` clear. -/
def c6 : Cut2 := cutD3 2382 [(.rsp, .ptr 0 8), (.r12, .ptr rOut 0), (.r13, .ptr 0 1272), (.r15, .ptr rWin 0)] wD4p

/-! ## The panics -/

/-- The workers' count, `g 84 + g 85`. -/
def nW4 : Sym := .bin .add .W64 (.var 84) (.var 85)

/-- The panic of the cell's index `bzhi(i, 16)` above `65535` (`7566`, the small fill's head). -/
def pBzhi : List (SBool × Bool) :=
  [(.and (.not (.cmp .ult .W64 (.bin .bzhi .W64 (.var 233) (.lit 16)) (.lit 65535)))
    (.not (.cmp .eq .W64 (.bin .bzhi .W64 (.var 233) (.lit 16)) (.lit 65535))), true)]

/-- The panic of no worker (`g 84 + g 85 = 0`) with at least two threads (`7310`, D4's start). -/
def pWorkers : List (SBool × Bool) :=
  [(.cmp .eq .W64 (.bin .and .W64 nW4 nW4) (.lit 0), true),
    (.cmp .ult .W64 (.bin .add .W64 (.var 85) (.var 84)) (.lit 2), false)]

/-- The panic of the cell's count at least `g_powers`' length (ghost 26) (`7566`, the cell). -/
def pCount : List (SBool × Bool) :=
  [(.or (.cmp .ult .W64 (.var 26) (.load rN 24 4)) (.cmp .eq .W64 (.var 26) (.load rN 24 4)), true)]

/-- **The panics a walk of D4 from `A` may reach**, each by the conditions its leaf carries, which the proofs refute
(none is a stop of the run): the cell's count's at the cell (`cC4`), else the index's and the workers'. -/
def panicsD4 (A : Cut2) : List (List (SBool × Bool)) := if A.i == 2362 then [pCount] else [pBzhi, pWorkers]

/-- **A stop leaf carries a panic's conditions** (one of `ps`). -/
def stopPanic (ps : List (List (SBool × Bool))) (lf : Leaf) : Bool :=
  match lf.stop with
  | .at j => !stopSites.contains j || ps.any fun p => p.all lf.conds.contains
  | _ => true

/-- D4's cuts' directives. -/
def cutsD4 : List Nat := [2165, 2229, 2232, 2336, 2348, 2362, 2370, 2382, 3447, 3455, 3465] ++ stopSites

/-- D4's cut at directive `i`. -/
def cutD4 : Nat → Option Cut2
  | 2165 => some cP4 | 2229 => some cS4 | 2232 => some cJ4 | 2336 => some cR4 | 2348 => some cL4
  | 2362 => some cC4 | 2370 => some cG4 | 2382 => some c6 | 3447 => some cWH4 | 3455 => some cWP4
  | 3465 => some cWF4 | _ => none

end

end ProverAsm.Layout.X64.Build
