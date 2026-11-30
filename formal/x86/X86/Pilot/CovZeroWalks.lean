module

public import X86.Pilot.CovEntryWalks
public import X86.Pilot.CovFill2Walks
public import X86.Pilot.CovExitWalks
public meta import X86.Code.F.Coverage_sorted_firsts
public meta import X86.Sym
public meta import X86.Cfg.Sim2Heap
public meta import X86.Pilot.CovFillWalks
public meta import X86.Pilot.CovEntryWalks
public meta import X86.Pilot.CovFill2Walks
public meta import X86.Pilot.CovExitWalks

/-!
# `coverage::sorted_firsts`: the cuts and walks of `n = 0`

At `n = 0` the entry jumps to 32 with the empty order `Vec { cap: 0, ptr: 8, len: 0 }` in R13, R12, RBP (`c32`, from
`w0z.S0`). Its walk calls `vec![0; 0]` (`w32.S0`); back at 40 (`c40z`, the vector's empty block the heap range at
ghost 22), `out` joins the heap (`c40zo`) and the walk reaches the exit (`w40z`, leaf `S0`) with the order's words.
-/

namespace X86.Pilot.CovZero

open X86 X86.Sym X86.Cfg X86.Code.F.Coverage_sorted_firsts X86.Pilot.CovFill X86.Pilot.CovEntry X86.Pilot.CovExit

@[expose] public section

/-- The merge at 32 from `n = 0`. -/
def c32 : Cut2H where
  i := 32
  rs := [(17, 184)]
  regs := [(.rsp, .ptr 0 8), (.r12, .lit 8), (.r13, .lit 0), (.rbp, .lit 0), (.rbx, .var Reg64.rbx.idx),
    (.r14, .var Reg64.r14.idx), (.r15, .var Reg64.r15.idx)]
  words := fw
  dirty := [(0, 0, 176)]
  ret := 40

-- `w0` again, its leaves visible here.
sym_walk w0z := run code jumps [21, 32] 0 c0.toCut2.S

theorem lim0z : writesWithin w0z.S0 [(0, 16, 32), (0, 80, 88), (0, 128, 176)] = true := by decide +kernel
theorem ok0z : edgeOk2H [] c0 c32 1 w0z.S0 [(0, 16, 32), (0, 80, 88), (0, 128, 176)] = true := by decide +kernel
theorem fit0z : fits c0.toCut [(0, 16, 32), (0, 80, 88), (0, 128, 176)] = true := by decide +kernel
theorem inf0zN : (infer [] [] c0.toCut c32.toCut w0z.S0).lookup Reg64.rdx.idx = none := by decide +kernel

/-- Back from `vec![0; 0]`. -/
def c40z : Cut2H where
  i := 40
  rs := [(17, 184)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var Reg64.rbx.idx), (.rbp, .lit 0), (.r12, .lit 8), (.r13, .lit 0),
    (.r14, .var Reg64.r14.idx), (.r15, .var Reg64.r15.idx)]
  words := fw ++ [⟨0, 32, 8, .lit 0⟩, ⟨0, 40, 8, .lit 8⟩, ⟨0, 48, 8, .lit 0⟩, ⟨0, 56, 8, .var 23⟩,
    ⟨0, 64, 8, .var 22⟩, ⟨0, 72, 8, .var 24⟩]
  dirty := [(0, 0, 176)]
  heap := [(.var 22, n8S)]
  ret := 171

/-- `c40z` with `out` a heap range. -/
def c40zo : Cut2H := { c40z with heap := [(.var 22, n8S), (.var Reg64.rdi.idx, .lit 24)] }

sym_walk w32 := run code jumps [21, 32] 32 c32.toCut2.S

theorem ok32 : callOk2H [] [] resM40 c32 c40z w32.S0 [(0, 0, 8), (0, 32, 56)] [(0, 56, 80)] = true := by
  decide +kernel
theorem fc32 : frameCall c32.toCut w32.S0 176 = true := by decide +kernel
theorem di32 : w32.S0.reg .rdi = some (.ptr 0 56) := by decide +kernel
theorem si32 : w32.S0.reg .rsi = some (.lit 0) := by decide +kernel
theorem dx32 : w32.S0.reg .rdx = some (.var Reg64.rdx.idx) := by decide +kernel
theorem lim32 : writesWithin w32.S0 [(0, 0, 8), (0, 32, 56)] = true := by decide +kernel
theorem fit32 : fits c32.toCut [(0, 0, 8), (0, 32, 56)] = true := by decide +kernel
theorem gs32 : ([Reg64.rdx.idx].all fun j => sv (infer [] (exOf [] resM40) c32.toCut c40z.toCut w32.S0) j ==
    .var j) = true := by decide +kernel

sym_walk w40z := run code jumps [46, 64, 84, 114, 119, 180, 194, 210, 225, 238] 40 c40zo.toCut2.S

/-- `out`'s region at the exit. -/
def σX : List (Nat × Sym) := [(21, .var Reg64.rdi.idx)]

theorem ok40z : edgeOk2H σX c40zo (c238 c40zo.heap 1) 1 w40z.S0 [] = true := by decide +kernel
theorem al40z : (c238 c40zo.heap 1).aliases.all
    (aliasOk (infer σX [] c40zo.toCut (c238 c40zo.heap 1).toCut w40z.S0) [] c40zo.toCut (c238 c40zo.heap 1).toCut) =
      true := by decide +kernel
theorem inf40z21 : (infer σX [] c40zo.toCut (c238 c40zo.heap 1).toCut w40z.S0).lookup 21 =
    some (.var Reg64.rdi.idx) := by decide +kernel
theorem inf40z18 : (infer σX [] c40zo.toCut (c238 c40zo.heap 1).toCut w40z.S0).lookup 18 = some (.lit 8) := by
  decide +kernel
theorem inf40z19 : (infer σX [] c40zo.toCut (c238 c40zo.heap 1).toCut w40z.S0).lookup 19 = some (.lit 0) := by
  decide +kernel
theorem inf40z20 : (infer σX [] c40zo.toCut (c238 c40zo.heap 1).toCut w40z.S0).lookup 20 = some (.lit 0) := by
  decide +kernel
theorem inf40zN : (infer σX [] c40zo.toCut (c238 c40zo.heap 1).toCut w40z.S0).lookup Reg64.rdx.idx = none := by
  decide +kernel
theorem lim40z : writesWithin w40z.S0 [] = true := by decide +kernel

end

end X86.Pilot.CovZero
