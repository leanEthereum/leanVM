module

public import ProverAsm.Layout.X64.Build.S2BCuts
public import ProverAsm.Layout.X64.Build.D1Walks
public import Elf.X64.Sym.Cfg.Call2

/-!
# The pad tail's dispatch (D2): its cuts

D2 runs from `c1038` (`.LBB325_164`, `split_stack`'s placements' end, `Build.S2BCuts`) to `c1552`
(`.LBB325_250`, S3's start). It writes the pad tail's job (`parallel::chunks_mut` of `q`'s rest, chunks of
`65536` words: the chunk view at `1344(%rsp)`, the pair of addresses at `2192(%rsp)`, their address at
`320(%rsp)`), checks `IN_TASK` clear (else `panic_fmt`, 1462) and sets it, then reads `TOPOLOGY`: with fewer than
`65537` words or fewer than two threads it zeroes the chunks inline, one `memset` a chunk (the loop at 1186, its
task count by a 64- or 32-bit `div`, 1198 and 1207); else it publishes the job in the pool, wakes the workers (1227
to 1256), calls `drain` (1107) and joins (1108 to 1171), as D1 does.

Its cuts have the placements' regions (`rsB rsWin`, 0 to `rD + 3`: the dispatch's, the output and input words,
`.LCPI325_1`, the windows). The wake loop's worker `t + 1` (region `rD + 4`, ghost 88) and parked worker's parker word
(region `rD + 5`, ghost 91) are D1's (`Build.D1Cuts`), as are its ghosts 89, 90 and 92. Ghosts from 260: the inline
loop's task (260), a `div`'s quotient and remainder (261, 262).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-! ## The words -/

/-- The pad tail's job: the closure's (zero-sized) environment `191(%rsp)` at `240`, the chunk view (`q`'s rest,
`65536`, its length) at `1344`, the pair of their addresses at `2192`, its address at `320` (each `+ 8`). -/
def wJ2 : List Write :=
  [⟨0, 248, 8, .ptr 0 199⟩, ⟨0, 1352, 8, .var 182⟩, ⟨0, 1360, 8, .lit 65536⟩, ⟨0, 1368, 8, .var 183⟩,
    ⟨0, 2200, 8, .ptr 0 248⟩, ⟨0, 2208, 8, .ptr 0 1352⟩, ⟨0, 328, 8, .ptr 0 2200⟩]

/-- D2's words: the placements' end's, the job, `IN_TASK` set. -/
def wT2 : List Write := ovr c1038.words (wJ2 ++ [⟨4, 0, 1, .lit 1⟩])

/-- The pad tail's job's vtable. -/
def padTailVt : Label := ".Lanon.fa7bb112913a791c48da4d7d7df50f96.18"

/-- The task count `⌈len / 65536⌉`, as RBX holds it. -/
def tasks2 : Sym := .bin .shr .W64 (.bin .add .W64 (.var 183) (.lit 65535)) (.lit 16)

/-- The published job and the `Pool` (D1's `wPub`), the dispatch lock's "was panicking" at `160(%rsp)`. -/
def wPub2 : List Write :=
  ovr wT2 ([⟨0, 168, 4, .lit 0⟩] ++ (wPub.filter fun w => w.r != 0 || w.off != 88).map fun w =>
    if w.r == rPool && w.off == 520 then { w with v := .label padTailVt }
    else if w.r == rPool && w.off == 528 then { w with v := tasks2 } else w)

/-- The `Pool` at `drain`'s return (D1's `wJoin`), "was panicking" at `160(%rsp)`. -/
def wJoin2 : List Write := ovr wT2 ([⟨0, 168, 4, .lit 0⟩] ++ wJoin.filter fun w => w.r != 0 || w.off != 88)

/-! ## The cuts -/

/-- A cut of D2: directive, regions past `rD + 3`, registers, words, those regions born and read-only, aliases, dirty
ranges, `ret`. -/
def cutD2 (i : Nat) (xs : List (Nat × Nat)) (regs : List (Reg64 × Sym)) (words : List Write)
    (born ro : List Nat := []) (al : List (Sym × Nat × Int) := []) (dirty : List (Nat × Nat × Nat) := [])
    (ret : Nat := 0) : Cut2 :=
  cutB i (rsWin ++ xs) regs words (born := [rD + 3] ++ born) (ro := [rD + 2] ++ ro)
    (dirty := [(rD + 3, 0, 3360)] ++ dirty)
    (al := alC ++ al) (ret := ret)

/-- **The inline loop's head** (`.LBB325_193`, 1186) at task `t` (ghost 260): RBX the task count, R14 the job's
pair, RBP `memset`, R12 the output words. -/
def cMS : Cut2 :=
  cutD2 1186 [] [(.rbx, tasks2), (.r14, .ptr 0 2200), (.r15, .var 260), (.rbp, .label "memset"), (.r12, .ptr rD 0)]
    wT2 (ret := 1226)

/-- **After a chunk's `memset`** (1226). -/
def cMR : Cut2 := { cMS with i := 1226, ret := 0 }

/-- **`drain`'s call** (`.LBB325_174`, 1104): RBP the `Pool`. -/
def cS2 : Cut2 := cutD2 1104 [] [(.rbp, .var 83)] wPub2 (ret := 1108)

/-- **After `drain`** (1108): the join. -/
def cJ2 : Cut2 := cutD2 1108 [] [(.rbp, .var 83)] wJoin2

/-- The wake loop's registers: R12 the counter, RBX the limit, R15 `syscall`, RBP the `Pool`, R14 the workers. -/
def regsW2 : List (Reg64 × Sym) :=
  [(.rbx, .var 90), (.r12, .var 89), (.r15, .label "syscall"), (.rbp, .var 83), (.r14, .var 86)]

/-- Worker `t + 1` at the counter (region `rD + 4`). -/
def alW2 : List (Sym × Nat × Int) := [(.bin .add .W64 (.var 86) (.var 89), rD + 4, -24)]

/-- **The wake loop's head** (`.LBB325_201`, 1237): worker `t + 1` (region `rD + 4`). -/
def cWH2 : Cut2 := cutD2 1237 [(88, 24)] regsW2 wPub2 (born := [rD + 4]) (ro := [rD + 4]) (al := alW2)

/-- **A parked started worker** (1245): RSI its thread's handle (ghost 92), its parker word (region `rD + 5`, outer
memory, written). -/
def cWP2 : Cut2 :=
  cutD2 1245 [(88, 24), (91, 4)] (regsW2 ++ [(.rsi, .var 92)]) wPub2 (born := [rD + 4, rD + 5]) (ro := [rD + 4])
    (al := alW2 ++ [(.var 92, rD + 5, -40)]) (dirty := [(rD + 5, 0, 4)]) (ret := 1256)

/-- **After the futex wake** (1256). -/
def cWF2 : Cut2 := cutD2 1256 [] regsW2 wPub2

/-- **S3's start** (`.LBB325_250`, 1552), as D2 leaves it: R12 the output words, `IN_TASK` set, the `Pool` between
two dispatches. -/
def c1552 : Cut2 :=
  cutD2 1552 [] [(.r12, .ptr rD 0)] ((ovr wT2 wPool).filter fun w => w.r != 0 || w.off != 168)

/-! ## The walks' targets -/

/-- D2's cuts' directives. -/
def cutsD2 : List Nat := [1104, 1108, 1186, 1226, 1237, 1245, 1256, 1552] ++ stopSites

/-- The state after a `div`: RAX and RDX the ghosts `261` and `262`, the flags unknown. -/
def afterDiv2 (S : SState) : SState :=
  ((S.setReg .rax (some (.var 261))).setReg .rdx (some (.var 262))).setFlags unknownFlags

/-- The inline loop's `div`s, by the chunk's `65536` words (RCX), RDX `0`. -/
def divs2 : List Nat := [1198, 1207]

/-- To the wake loop's head: worker `1`, the counter `0`, the limit (D1's `σDW`). -/
def eWH2 : EdgeB := { B := cWH2, extra := fun _ => σDW }

/-- To the next head (D1's `σWW`). -/
def eWW2 : EdgeB := { B := cWH2, extra := fun _ => σWW }

def tgt1038 : Nat → Option EdgeB
  | 1104 => some { B := cS2 }
  | 1237 => some eWH2
  | 1186 => some { B := cMS }
  | 1552 => some { B := c1552 }
  | _ => none

def tgtMS : Nat → Option EdgeB
  | 1186 => some { B := cMS }
  | 1226 => some { B := cMR, call := some "memset" }
  | 1552 => some { B := c1552 }
  | _ => none

def tgtMR : Nat → Option EdgeB
  | 1186 => some { B := cMS }
  | 1552 => some { B := c1552 }
  | _ => none

def tgtS2 : Nat → Option EdgeB
  | 1108 => some { B := cJ2, call := some "_RNvCsbEINLP2WzYj_8parallel5drain", clim := [(rPool, 0, 256)] }
  | _ => none

def tgtJ2 : Nat → Option EdgeB
  | 1552 => some { B := c1552 }
  | _ => none

def tgtWH2 : Nat → Option EdgeB
  | 1104 => some { B := cS2 }
  | 1237 => some eWW2
  | 1245 => some { B := cWP2, extra := fun _ =>
      [(92, .load (rD + 4) 0 8), (91, .bin .add .W64 (.load (rD + 4) 0 8) (.lit 40))] }
  | _ => none

def tgtWP2 : Nat → Option EdgeB
  | 1104 => some { B := cS2 }
  | 1237 => some eWW2
  | 1256 => some { B := cWF2, call := some "syscall" }
  | _ => none

def tgtWF2 : Nat → Option EdgeB
  | 1104 => some { B := cS2 }
  | 1237 => some eWW2
  | _ => none

end

end ProverAsm.Layout.X64.Build
