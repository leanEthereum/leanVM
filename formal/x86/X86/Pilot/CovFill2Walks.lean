module

public import X86.Pilot.CovFillWalks
public import X86.Cfg.Sim2HeapLib
public meta import X86.Code.F.Coverage_sorted_firsts
public meta import X86.Sym
public meta import X86.Cfg.Sim2Heap
public meta import X86.Pilot.CovFillWalks

/-!
# `coverage::sorted_firsts`: back from `vec![0; n]`

The fill loop's last turn calls `vec::from_elem_global(out = frame + 56, 0, n)` (`w21x.S1`). Back at 40, `c40` holds
the order (ghost 18) and the vector's block (ghost 22) as heap ranges of `8 n` bytes each; the order's `Vec` at frame
offsets 32 to 56, the new one's at 56 to 80 (memory results 23, 22, 24).
-/

namespace X86.Pilot.CovFill

open X86 X86.Sym X86.Cfg X86.Code.F.Coverage_sorted_firsts

@[expose] public section

/-- `8 n`. -/
def n8S : Sym := .bin .mul .W64 (.var Reg64.rdx.idx) (.lit 8)

/-- Back from `from_elem`. -/
def c40 : Cut2H where
  i := 40
  rs := [(17, 184)]
  regs := [(.rsp, .ptr 0 8), (.rbx, .var Reg64.rbx.idx), (.rbp, .var Reg64.rdx.idx), (.r12, .var 18),
    (.r13, .var Reg64.rdx.idx), (.r14, .var Reg64.r14.idx), (.r15, .var Reg64.r15.idx)]
  words := fw ++ [⟨0, 32, 8, .var Reg64.rdx.idx⟩, ⟨0, 40, 8, .var 18⟩, ⟨0, 48, 8, .var Reg64.rdx.idx⟩,
    ⟨0, 56, 8, .var 23⟩, ⟨0, 64, 8, .var 22⟩, ⟨0, 72, 8, .var 24⟩]
  dirty := [(0, 0, 176)]
  heap := [(.var 18, n8S), (.var 22, n8S)]
  ret := 171

-- `w21` again, its leaves visible here.
sym_walk w21x := run code jumps [21, 46, 64, 84, 114, 119, 180, 194, 210, 225] 21 c21.toCut2.S

theorem okB : edgeOk2H σ21 c21 c21 1 w21x.S0 [(1, 0, 8)] = true := by decide +kernel
theorem alB : c21.aliases.all (aliasOk (infer σ21 [] c21.toCut c21.toCut w21x.S0) [] c21.toCut c21.toCut) = true := by
  decide +kernel
theorem infB19 : (infer σ21 [] c21.toCut c21.toCut w21x.S0).lookup 19 = some (.bin .add .W64 (.var 19) (.lit 1)) := by
  decide +kernel
theorem infB20 : (infer σ21 [] c21.toCut c21.toCut w21x.S0).lookup 20 =
    some (eltS (.bin .add .W64 (.var 19) (.lit 1))) := by decide +kernel
theorem infB18 : (infer σ21 [] c21.toCut c21.toCut w21x.S0).lookup 18 = some (.var 18) := by decide +kernel
theorem infBN : (infer σ21 [] c21.toCut c21.toCut w21x.S0).lookup Reg64.rdx.idx = none := by decide +kernel
theorem ldBa : loadSym w21x.S0.mem 1 0 8 = .var 19 := by decide +kernel
theorem ldBb : loadSym w21x.S1.mem 1 0 8 = .var 19 := by decide +kernel
theorem limBa : writesWithin w21x.S0 [(1, 0, 8)] = true := by decide +kernel
theorem limBb : writesWithin w21x.S1 [(0, 0, 8), (0, 32, 56), (1, 0, 8)] = true := by decide +kernel

/-- The vector's words, memory results. -/
def resM40 : List (Nat × Nat × Nat) := [(0, 56, 23), (0, 64, 22), (0, 72, 24)]

theorem ok40 : callOk2H [] [] resM40 c21 c40 w21x.S1 [(0, 0, 8), (0, 32, 56), (1, 0, 8)] [(0, 56, 80)] = true := by
  decide +kernel
theorem fc40 : frameCall c21.toCut w21x.S1 176 = true := by decide +kernel
theorem di40 : w21x.S1.reg .rdi = some (.ptr 0 56) := by decide +kernel
theorem si40 : w21x.S1.reg .rsi = some (.lit 0) := by decide +kernel
theorem dx40 : w21x.S1.reg .rdx = some (.var Reg64.rdx.idx) := by decide +kernel
theorem gs40 : ([Reg64.rdx.idx, 18].all fun j => sv (infer [] (exOf [] resM40) c21.toCut c40.toCut w21x.S1) j ==
    .var j) = true := by decide +kernel

theorem fitBa : fits c21.toCut [(1, 0, 8)] = true := by decide +kernel
theorem fitBb : fits c21.toCut [(0, 0, 8), (0, 32, 56), (1, 0, 8)] = true := by decide +kernel

end

end X86.Pilot.CovFill
