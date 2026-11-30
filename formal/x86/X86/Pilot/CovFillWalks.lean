module

public import X86.Cfg.Sim2HeapCall
public import X86.Code.F.Coverage_sorted_firsts
public meta import X86.Code.F.Coverage_sorted_firsts
public meta import X86.Sym
public meta import X86.Cfg.Sim2Heap

/-!
# `coverage::sorted_firsts`: the fill loop's cut and walk

The loop at directive 21 writes `order[i] = i` into the block `__rust_alloc` returned, `8 n` bytes, one word per turn.
The block is the cut's heap range (ghost 18, length `8 n`, `n` the entry's RDX); `order[i]` its element region 1
(ghost 20, the alias `order + 8 i`, `i` ghost 19). Region 0 is the frame, RSP at offset 8. The back edge is one
decision (`ok21`, `al21`); its leaf writes only the element (`ww21`).
-/

namespace X86.Pilot.CovFill

open X86 X86.Sym X86.Cfg X86.Code.F.Coverage_sorted_firsts

@[expose] public section

/-- The frame's words: the return address, the saves, `n`, `claims`, `out`. -/
def fw : List Write := [⟨0, 176, 8, .var 16⟩, ⟨0, 128, 8, .var Reg64.rbx.idx⟩, ⟨0, 136, 8, .var Reg64.r12.idx⟩,
  ⟨0, 144, 8, .var Reg64.r13.idx⟩, ⟨0, 152, 8, .var Reg64.r14.idx⟩, ⟨0, 160, 8, .var Reg64.r15.idx⟩,
  ⟨0, 168, 8, .var Reg64.rbp.idx⟩, ⟨0, 16, 8, .var Reg64.rdx.idx⟩, ⟨0, 24, 8, .var Reg64.rsi.idx⟩,
  ⟨0, 80, 8, .var Reg64.rdi.idx⟩]

/-- The element's address, `order + 8 i`. -/
def eltS (i : Sym) : Sym := .bin .add .W64 (.var 18) (.bin .mul .W64 i (.lit 8))

/-- The fill loop's head. -/
def c21 : Cut2H where
  i := 21
  rs := [(17, 184), (20, 8)]
  regs := [(.rsp, .ptr 0 8), (.rax, .var 19), (.r12, .var 18), (.rbp, .var Reg64.rdx.idx),
    (.rbx, .var Reg64.rbx.idx), (.r13, .var Reg64.r13.idx), (.r14, .var Reg64.r14.idx), (.r15, .var Reg64.r15.idx)]
  words := fw
  aliases := [(eltS (.var 19), 1, 0)]
  ret := 40
  dirty := [(0, 0, 176)]
  heap := [(.var 18, .bin .mul .W64 (.var Reg64.rdx.idx) (.lit 8))]
  hregs := [(1, 0)]

sym_walk w21 := run code jumps [21, 46, 64, 84, 114, 119, 180, 194, 210, 225] 21 c21.toCut2.S

/-- The back edge's new element, `order + 8 (i + 1)`. -/
def σ21 : List (Nat × Sym) := [(20, eltS (.bin .add .W64 (.var 19) (.lit 1)))]

theorem ok21 : edgeOk2H σ21 c21 c21 1 w21.S0 [(1, 0, 8)] = true := by decide +kernel

theorem al21 : c21.aliases.all (aliasOk (infer σ21 [] c21.toCut c21.toCut w21.S0) [] c21.toCut c21.toCut) = true := by
  decide +kernel

/-- The ghosts the back edge gives. -/
theorem inf19 : (infer σ21 [] c21.toCut c21.toCut w21.S0).lookup 19 = some (.bin .add .W64 (.var 19) (.lit 1)) := by
  decide +kernel
theorem inf20 : (infer σ21 [] c21.toCut c21.toCut w21.S0).lookup 20 = some (eltS (.bin .add .W64 (.var 19) (.lit 1))) :=
  by decide +kernel
theorem inf18 : (infer σ21 [] c21.toCut c21.toCut w21.S0).lookup 18 = some (.var 18) := by decide +kernel
theorem infN : (infer σ21 [] c21.toCut c21.toCut w21.S0).lookup Reg64.rdx.idx = none := by decide +kernel

/-- Both leaves (the back edge, the call to `from_elem`) write `order[i] = i`. -/
theorem ld21a : loadSym w21.S0.mem 1 0 8 = .var 19 := by decide +kernel
theorem ld21b : loadSym w21.S1.mem 1 0 8 = .var 19 := by decide +kernel
theorem lim21a : writesWithin w21.S0 [(1, 0, 8)] = true := by decide +kernel
theorem lim21b : writesWithin w21.S1 [(0, 0, 8), (0, 32, 56), (1, 0, 8)] = true := by decide +kernel

end

end X86.Pilot.CovFill
