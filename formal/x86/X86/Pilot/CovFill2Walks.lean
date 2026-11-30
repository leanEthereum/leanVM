module

public import X86.Pilot.CovFillWalks
public import X86.Cfg.Sim2HeapLib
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

open X86 X86.Sym X86.Cfg

@[expose] public section

/-- `8 n`. -/
def n8S : Sym := .bin .mul .W64 (.var Reg64.rdx.idx) (.lit 8)

/-- The vector's words, memory results. -/
def resM40 : List (Nat × Nat × Nat) := [(0, 56, 23), (0, 64, 22), (0, 72, 24)]

end

end X86.Pilot.CovFill
