module

public import X86.Pilot.CovPassWalks
public meta import X86.Sym
public meta import X86.Cfg.Sim2Heap
public meta import X86.Pilot.CovFillWalks
public meta import X86.Pilot.CovPassWalks

/-!
# `coverage::sorted_firsts`: the dedup's cuts

After `free`, the heap is the sorted order (ghost 18, `8 n` bytes), the claims and `out`; R12 the order, R13 its
capacity (ghost 19), RBP its length (ghost 20). Phase one (180, 197) reads `order[r]` and `order[r - 1]` (RAX `r`)
until two claims agree; phase two (210, 228) moves each `order[c]` (RCX `c`) whose claim differs from the last one
kept (`order[a - 1]`, RAX `a`) to `order[a]`. At 197 and 228 the two claims' bytes are element regions.
-/

namespace X86.Pilot.CovDedup

open X86 X86.Sym X86.Cfg X86.Pilot.CovFill X86.Pilot.CovPass

@[expose] public section

/-- The registers of the dedup: R12 the order, R13 its capacity, RBP `n`, RAX the index. -/
def dr : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rax, .var 54), (.rbp, .var 20), (.r12, .var 18), (.r13, .var 19)]

/-- `order[x]`'s address. -/
def ordAt (x : Sym) : Sym := .bin .add .W64 (.var 18) (.bin .mul .W64 x (.lit 8))

/-- `order[a - 1]`'s address, `a` in RAX. -/
def ordPrev : Sym := .bin .add .W64 (ordAt (.var 54)) (.lit 18446744073709551608)

/-- `out`'s region at the exit. -/
def σX : List (Nat × Sym) := [(21, .var Reg64.rdi.idx)]

end

end X86.Pilot.CovDedup
