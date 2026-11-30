module

public import X86.Cfg.Sim2HeapLib
public import X86.Pilot.CovFillWalks
public meta import X86.Code.F.Coverage_sorted_firsts
public meta import X86.Sym
public meta import X86.Cfg.Sim2Heap
public meta import X86.Pilot.CovFillWalks

/-!
# `coverage::sorted_firsts`: the entry's cuts and walks

The entry `c0` (frame region 0, 184 bytes up to the return address's end, no heap) walks to `__rust_alloc(8 n, 8)`
(leaf `w0.S1`) or, at `n = 0`, to the merge at 32 (`w0.S0`). Back from the call, `c16` holds the block as its heap
range (ghost 21, `8 n` bytes); its walk enters the fill loop `c21` (`w16.S1`) or traps on a null block.
-/

namespace X86.Pilot.CovEntry

open X86 X86.Sym X86.Cfg X86.Code.F.Coverage_sorted_firsts X86.Pilot.CovFill

@[expose] public section

/-- The entry. -/
def c0 : Cut2H := { toCut2 := Cut2.entry 176 [] [] [] 16 }

/-- Back from `__rust_alloc`: the block at ghost 21. -/
def c16 : Cut2H where
  i := 16
  rs := [(17, 184)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 21), (.rbx, .var Reg64.rbx.idx), (.rbp, .var Reg64.rbp.idx),
    (.r12, .var Reg64.r12.idx), (.r13, .var Reg64.r13.idx), (.r14, .var Reg64.r14.idx), (.r15, .var Reg64.r15.idx)]
  words := fw
  dirty := [(0, 0, 176)]
  heap := [(.var 21, .bin .mul .W64 (.var Reg64.rdx.idx) (.lit 8))]

sym_walk w0 := run code jumps [21, 32] 0 c0.toCut2.S
sym_walk w16 := run code jumps [21, 32] 16 c16.toCut2.S

/-- The rust_alloc leaf's argument registers. -/
theorem di0 : w0.S1.reg .rdi = some (.bin .mul .W64 (.var Reg64.rdx.idx) (.lit 8)) := by decide +kernel
theorem si0 : w0.S1.reg .rsi = some (.lit 8) := by decide +kernel
theorem lim0 : writesWithin w0.S1 [(0, 0, 8), (0, 16, 32), (0, 80, 88), (0, 128, 176)] = true := by decide +kernel

/-- The call's edge to `c16`. -/
theorem ok0 : callOk2H [] [(.rax, 21)] [] c0 c16 w0.S1 [(0, 0, 8), (0, 16, 32), (0, 80, 88), (0, 128, 176)] [] =
    true := by decide +kernel
theorem fc0 : frameCall c0.toCut w0.S1 176 = true := by decide +kernel

/-- The fill loop's first element, `order + 8 * 0`. -/
def σ16 : List (Nat × Sym) := [(20, .bin .add .W64 (.var 21) (.bin .mul .W64 (.lit 0) (.lit 8)))]

theorem ok16 : edgeOk2H σ16 c16 c21 1 w16.S1 [] = true := by decide +kernel
theorem al16 : c21.aliases.all (aliasOk (infer σ16 [] c16.toCut c21.toCut w16.S1) [] c16.toCut c21.toCut) = true := by
  decide +kernel
theorem inf16_19 : (infer σ16 [] c16.toCut c21.toCut w16.S1).lookup 19 = some (.lit 0) := by decide +kernel
theorem inf16_18 : (infer σ16 [] c16.toCut c21.toCut w16.S1).lookup 18 = some (.var 21) := by decide +kernel
theorem inf16_N : (infer σ16 [] c16.toCut c21.toCut w16.S1).lookup Reg64.rdx.idx = none := by decide +kernel

theorem gs16 :
    ([Reg64.rdx.idx].all fun j => sv (infer [] (exOf [(.rax, 21)] []) c0.toCut c16.toCut w0.S1) j == .var j) =
      true := by decide +kernel

theorem fit0 : fits c0.toCut [(0, 0, 8), (0, 16, 32), (0, 80, 88), (0, 128, 176)] = true := by decide +kernel

theorem lim16 : writesWithin w16.S1 [] = true := by decide +kernel

end

end X86.Pilot.CovEntry
