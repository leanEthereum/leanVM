module

public import X86.Cfg.PoolSegDKit
public import X86.Auto.Cmd
public import X86.Code.F.Stable_parallel_dispatch_b14088d6
public meta import X86.Cfg.PoolSegDKit
public meta import X86.Auto.Cmd
public meta import X86.Code.F.Stable_parallel_dispatch_b14088d6
public meta import X86.Sym

/-!
# The dispatcher's segments: the prologue's walks

`wD0`: from `dispatch`'s entry, the pushes and `subq $88, %rsp` (writes up to the return address, `okP`), to the
`cmpb $0, %fs:IN_TASK` (8). `wD9`: the `jne` after it, the arguments saved, to `movb $1, %fs:IN_TASK` (13).
-/

namespace X86.Conc.Rel

open X86 X86.Sym X86.Code.F.Stable_parallel_dispatch_b14088d6

@[expose] public section

/-- The prologue's check: writes below the return address. -/
def okP : Nat → Directive → SState → SState → Exit → Bool := fun _ _ _ S' _ ↦ writesWithin S' [(0, 0, 144)]

/-- The entry's walk start: RSP at the return address. -/
def dS0 : SState := init [152] [(.rsp, .ptr 0 144)]

auto_walk wD0 := runC okP code jumps cutsD 0 dS0
auto_walk wD9 := runC okD code jumps cutsD 9 (dS [])

end

end X86.Conc.Rel
