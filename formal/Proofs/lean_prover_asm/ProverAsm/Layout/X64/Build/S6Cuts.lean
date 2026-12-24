module

public import ProverAsm.Layout.X64.Build.D5Cuts

/-!
# The build's end (S6): its cuts

S6 runs from `c7` (2581) to `c8` (2656, the call of `drop_glue::<Trace>`, the fragment's stop). It clears
`IN_TASK`, frees the windows (to `cF7`, 2586), moves the `Witness` into `1824(%rsp)` (the stack `q`, the output
and input words' `Vec`s, the `Layout`, `log_mem`, the reduction's `n_log`, depth and steps), frees `g_powers`'
buffer if any (to `cG7`, 2624), moves the execution into `480(%rsp)` (`memcpy`, to `cM7`, 2632, `448(%rsp)` its
`mem_used`), frees its pages one by one (the loop's head `cP7`, 2639, page `i`; after each `free`, `cPf7`, 2643),
their `Vec`'s buffer (to `cV7`, 2650) and the unconstrained reads' buffer (to `cU7`, 2655).

Ghosts from 264: the moved execution's words `0`, `8`, `16`, `32`, `40` (264 to 268: the pages' capacity, buffer and
length, the reads' capacity and buffer), the page's index 269, the page 270, the execution's `mem_used` 271.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- S6's words before the `memcpy`: S5's, `IN_TASK` clear. -/
def wS6 : List Write := wS5 ++ wPool

/-- The `Witness` at `1824(%rsp)` (each `+ 8`): the stack `q` (`Vec`: capacity and length its words 68, buffer
67), the output words' `Vec` (`36`, R12's buffer), the input words' (`27`), the `Layout`'s 26 words (ghosts 30 to
55, moved from `480(%rsp)`), `log_mem` (69), the reduction's `n_log` (214), depth `12` and steps (the `Blocks`'
length, 29). -/
def wWit : List Write :=
  [⟨0, 1832, 8, .var 68⟩, ⟨0, 1840, 8, .var 67⟩, ⟨0, 1848, 8, .var 68⟩, ⟨0, 1856, 8, .lit 36⟩,
    ⟨0, 1864, 8, .ptr rOut 0⟩, ⟨0, 1872, 8, .lit 36⟩, ⟨0, 1880, 8, .lit 27⟩, ⟨0, 1888, 8, .ptr rIn 0⟩,
    ⟨0, 1896, 8, .lit 27⟩] ++ (List.range 26).map (fun i => ⟨0, 1904 + 8 * i, 8, .var (30 + i)⟩) ++
    [⟨0, 2112, 8, .var 69⟩, ⟨0, 2120, 8, .var 214⟩, ⟨0, 2128, 8, .lit 12⟩, ⟨0, 2136, 8, .var 29⟩]

/-- S6's registers: RBP the program, R12 the output words' buffer. -/
def regs6 : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .var Reg64.r12.idx), (.r12, .ptr rOut 0)]

/-- **After the windows' `free`** (2586). -/
def cF7 : Cut2 := { cutD3 2586 regs6 wS6 with ret := 2624 }

/-- **After `g_powers`' buffer's `free`** (2624). -/
def cG7 : Cut2 := { cutD3 2624 regs6 (wS6 ++ wWit) with ret := 2632 }

/-- The frame words the `memcpy` overwrites, `448(%rsp)` and `480(%rsp)` to `776(%rsp)` (each `+ 8`). -/
def clobS6 (o : Nat) : Bool := o == 456 || (488 ≤ o && o < 784)

/-- S6's words after the `memcpy`: the moved execution's (ghosts 264 to 268), `448(%rsp)` its `mem_used` (271). -/
def wS6m : List Write :=
  (wS6 ++ wWit).filter (fun w => !(w.r == 0 && clobS6 w.off)) ++
    [⟨0, 456, 8, .var 271⟩, ⟨0, 488, 8, .var 264⟩, ⟨0, 496, 8, .var 265⟩, ⟨0, 504, 8, .var 266⟩,
      ⟨0, 520, 8, .var 267⟩, ⟨0, 528, 8, .var 268⟩]

/-- **After the `memcpy`** (2632). -/
def cM7 : Cut2 := { cutD3 2632 regs6 wS6m with ret := 2650 }

/-- The pages' loop's registers: RBX the pages' buffer, R12 `free`, R14 their length, R15 the page's index. -/
def regsP7 : List (Reg64 × Sym) :=
  [(.rsp, .ptr 0 8), (.rbp, .var Reg64.r12.idx), (.rbx, .var 265), (.r12, .label "free"), (.r14, .var 266),
    (.r15, .var 269)]

/-- **The pages' loop's head** (`.LBB325_430`, 2639): page `i` (ghost 269), its word (region `rN`, ghost 270). -/
def cP7 : Cut2 :=
  { cutD3 2639 regsP7 wS6m with
    rs := rs3 ++ [(270, 8)], aliases := c3.aliases ++ [(idx8 (.var 265) (.var 269), rN, 0)],
    born := c3.born ++ [rN], ro := c3.ro ++ [rN], ret := 2643 }

/-- **After a page's `free`** (2643): R15 the next page's index. -/
def cPf7 : Cut2 := { cutD3 2643 regsP7 wS6m with ret := 2650 }

/-- S6's registers once R12 holds `free` (2635): RBP the program. -/
def regs6f : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .var Reg64.r12.idx)]

/-- **After the pages' `Vec`'s `free`** (2650). -/
def cV7 : Cut2 := { cutD3 2650 regs6f wS6m with ret := 2655 }

/-- **After the unconstrained reads' `free`** (2655). -/
def cU7 : Cut2 := cutD3 2655 regs6f wS6m

/-- **The fragment's stop** (2656, before `drop_glue::<Trace>`'s argument and call): RBP the program. -/
def c8 : Cut2 := cutD3 2656 regs6f wS6m

/-- S6's cuts' directives. -/
def cuts6 : List Nat := [2586, 2624, 2632, 2639, 2643, 2650, 2655, 2656] ++ stopSites

/-- S6's cut at directive `i`. -/
def cut6 : Nat → Option Cut2
  | 2586 => some cF7 | 2624 => some cG7 | 2632 => some cM7 | 2639 => some cP7 | 2643 => some cPf7
  | 2650 => some cV7 | 2655 => some cU7 | 2656 => some c8 | _ => none

end

end ProverAsm.Layout.X64.Build
