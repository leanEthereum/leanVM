module

public import X86.Spec.Kit
public import X86.Code.F.Layout_layout_of_b7fbef7d
public meta import X86.Code.F.Layout_layout_of_b7fbef7d
public meta import X86.Sym

/-!
# `cpu::layout::layout_of`: the walks from block 56

To the scan's head (`f362`), a column's scan (`f375`: past the last column, a `None`, a push with room, a push
through `grow_one`; `f375x` past the last column), back from `grow_one` (`f389`), the push (`f392`), to
`stack_offsets` (`f400`). Region 0 is the frame from 16 below RSP (960 bytes); in the scan region 1 is the column's
kappa entry (RCX), in the push the vector's slot (RAX + 8 R13).
-/

namespace X86.Pilot.LayoutOfFinWalks

open X86.Sym X86.Code.F.Layout_layout_of_b7fbef7d

@[expose] public section

def fc : List Nat := [375, 389, 392, 400, 407, 426, 438, 443, 463, 473, 478, 483]

def SF : SState := (init [960] [(.rsp, .ptr 0 16)]).withAlign 0 4
def S375 : SState := ((init [960, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rcx) 1 0
def S392 : SState := ((init [960, 8] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias
  (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .r13) (.lit 8))) 1 0

def kps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

end

end X86.Pilot.LayoutOfFinWalks
