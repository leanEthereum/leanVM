module

public import X86.Pilot.CovFillWalks
public import X86.Cfg.Sim2HeapLib
public meta import X86.Code.F.Coverage_sorted_firsts
public meta import X86.Sym
public meta import X86.Cfg.Sim2Heap
public meta import X86.Pilot.CovFillWalks

/-!
# `coverage::sorted_firsts`: the exit's cut and walk

Every path reaches the exit at 238 with the result's capacity in R13, its pointer in R12 and its length in RAX. The
cut `c238 hp ho` holds `out` (the entry's RDI, 24 bytes) as region 1, an element region of heap range `ho` of the heap
`hp` (its predecessor's, `out` among them). Its walk writes the three words and returns (`okX`).
-/

namespace X86.Pilot.CovExit

open X86 X86.Sym X86.Cfg X86.Code.F.Coverage_sorted_firsts X86.Pilot.CovFill

@[expose] public section

/-- The exit's cut without its heap: `out` region 1 (ghost 21); capacity, pointer, length ghosts 19, 18, 20. -/
def c238b : Cut2 where
  i := 238
  rs := [(17, 184), (21, 24)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 20), (.r12, .var 18), (.r13, .var 19), (.rbx, .var Reg64.rbx.idx),
    (.r14, .var Reg64.r14.idx), (.r15, .var Reg64.r15.idx)]
  words := fw
  aliases := [(.var Reg64.rdi.idx, 1, 0)]
  dirty := [(0, 0, 176)]

/-- The exit's cut over the heap `hp`, `out` inside its range `ho`. -/
def c238 (hp : List (Sym × Sym)) (ho : Nat) : Cut2H := { toCut2 := c238b, heap := hp, hregs := [(1, ho)] }

sym_walk w238 := run code jumps [] 238 c238b.S

theorem okX : exitOk 176 c238b.toCut w238.S0 (.var 16) [(1, 0, 24)] = true := by decide +kernel
theorem limX : writesWithin w238.S0 [(1, 0, 24)] = true := by decide +kernel
theorem fitX : fits c238b.toCut [(1, 0, 24)] = true := by decide +kernel
theorem ldX0 : loadSym w238.S0.mem 1 0 8 = .var 19 := by decide +kernel
theorem ldX8 : loadSym w238.S0.mem 1 8 8 = .var 18 := by decide +kernel
theorem ldX16 : loadSym w238.S0.mem 1 16 8 = .var 20 := by decide +kernel

end

end X86.Pilot.CovExit
