module

public import X86.Cfg.Sim2HeapCall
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

open X86 X86.Sym X86.Cfg

@[expose] public section

/-- The frame's words: the return address, the saves, `n`, `claims`, `out`. -/
def fw : List Write := [⟨0, 176, 8, .var 16⟩, ⟨0, 128, 8, .var Reg64.rbx.idx⟩, ⟨0, 136, 8, .var Reg64.r12.idx⟩,
  ⟨0, 144, 8, .var Reg64.r13.idx⟩, ⟨0, 152, 8, .var Reg64.r14.idx⟩, ⟨0, 160, 8, .var Reg64.r15.idx⟩,
  ⟨0, 168, 8, .var Reg64.rbp.idx⟩, ⟨0, 16, 8, .var Reg64.rdx.idx⟩, ⟨0, 24, 8, .var Reg64.rsi.idx⟩,
  ⟨0, 80, 8, .var Reg64.rdi.idx⟩]

/-- The element's address, `order + 8 i`. -/
def eltS (i : Sym) : Sym := .bin .add .W64 (.var 18) (.bin .mul .W64 i (.lit 8))

/-- The back edge's new element, `order + 8 (i + 1)`. -/
def σ21 : List (Nat × Sym) := [(20, eltS (.bin .add .W64 (.var 19) (.lit 1)))]

end

end X86.Pilot.CovFill
