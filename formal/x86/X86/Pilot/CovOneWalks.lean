module

public import X86.Pilot.CovFill2Walks
public import X86.Pilot.CovExitWalks
public import X86.Pilot.CovZeroWalks
public meta import X86.Code.F.Coverage_sorted_firsts
public meta import X86.Sym
public meta import X86.Cfg.Sim2Heap
public meta import X86.Pilot.CovFillWalks
public meta import X86.Pilot.CovFill2Walks
public meta import X86.Pilot.CovExitWalks
public meta import X86.Pilot.CovZeroWalks

/-!
# `coverage::sorted_firsts`: the cuts and walks of `n = 1`

At 40 `out` joins the heap (`c40o`), the vector's block first (`c40p`); the walk calls `free` on it (`w40.S2`). Back at
171 (`c171o`: the order at ghost 18, `out`) the walk reaches the exit (`w171.S1`) with `Vec { cap: n, ptr: order,
len: n }`.
-/

namespace X86.Pilot.CovOne

open X86 X86.Sym X86.Cfg X86.Code.F.Coverage_sorted_firsts X86.Pilot.CovFill X86.Pilot.CovExit X86.Pilot.CovZero

@[expose] public section

/-- `c40` with `out` a heap range. -/
def c40o : Cut2H := { c40 with heap := [(.var 18, n8S), (.var 22, n8S), (.var Reg64.rdi.idx, .lit 24)] }

/-- `c40o`, the vector's block first. -/
def c40p : Cut2H := { c40 with heap := [(.var 22, n8S), (.var 18, n8S), (.var Reg64.rdi.idx, .lit 24)] }

/-- Back from `free`: the order (ghost 18) and `out` the heap. -/
def c171o : Cut2H where
  i := 171
  rs := [(17, 184)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var Reg64.rbx.idx), (.rbp, .var Reg64.rdx.idx), (.r12, .var 18),
    (.r13, .var Reg64.rdx.idx), (.r14, .var Reg64.r14.idx), (.r15, .var Reg64.r15.idx)]
  words := fw
  dirty := [(0, 0, 176)]
  heap := [(.var 18, n8S), (.var Reg64.rdi.idx, .lit 24)]

sym_walk w40 := run code jumps [46, 64, 84, 114, 119, 180, 194, 210, 225, 238] 40 c40.toCut2.S

theorem ok40f : freeOk2H [] [] [] c40p c171o w40.S2 [(0, 0, 8)] [] = true := by decide +kernel
theorem fc40f : frameCall c40.toCut w40.S2 176 = true := by decide +kernel
theorem di40f : w40.S2.reg .rdi = some (.var 22) := by decide +kernel
theorem lim40f : writesWithin w40.S2 [(0, 0, 8)] = true := by decide +kernel
theorem fit40f : fits c40.toCut [(0, 0, 8)] = true := by decide +kernel
theorem gs40f : ([Reg64.rdx.idx, 18].all fun j => sv (infer [] (exOf [] []) c40p.toCut c171o.toCut w40.S2) j ==
    .var j) = true := by decide +kernel

sym_walk w171 := run code jumps [180, 194, 210, 225, 238] 171 c171o.toCut2.S

theorem ok171 : edgeOk2H σX c171o (c238 c171o.heap 1) 1 w171.S1 [] = true := by decide +kernel
theorem al171 : (c238 c171o.heap 1).aliases.all
    (aliasOk (infer σX [] c171o.toCut (c238 c171o.heap 1).toCut w171.S1) [] c171o.toCut (c238 c171o.heap 1).toCut) =
      true := by decide +kernel
theorem inf171_21 : (infer σX [] c171o.toCut (c238 c171o.heap 1).toCut w171.S1).lookup 21 =
    some (.var Reg64.rdi.idx) := by decide +kernel
theorem inf171_18 : (infer σX [] c171o.toCut (c238 c171o.heap 1).toCut w171.S1).lookup 18 = some (.var 18) := by
  decide +kernel
theorem inf171_19 : (infer σX [] c171o.toCut (c238 c171o.heap 1).toCut w171.S1).lookup 19 =
    some (.var Reg64.rdx.idx) := by decide +kernel
theorem inf171_20 : (infer σX [] c171o.toCut (c238 c171o.heap 1).toCut w171.S1).lookup 20 =
    some (.var Reg64.rdx.idx) := by decide +kernel
theorem inf171N : (infer σX [] c171o.toCut (c238 c171o.heap 1).toCut w171.S1).lookup Reg64.rdx.idx = none := by
  decide +kernel
theorem lim171 : writesWithin w171.S1 [] = true := by decide +kernel

end

end X86.Pilot.CovOne
