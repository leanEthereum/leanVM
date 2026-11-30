module

public import X86.Pilot.ApplyHintWalks
public import X86.Spec.CallFrame
public meta import X86.Code.F.Execute_apply_hint_73260f48
public meta import X86.Sym

/-!
# `cpu::execute::apply_hint`, arm 6 (`WitnessStack`): the walk

`w506` (`.L_32`) reads the hint's `base`, `len` and `name` (region 1, the hint) and either goes to the
`Fault::OutOfMemory` tail (695) when `fp + base + len` passes `MAX_CELLS`, or pops the frame and jumps to
`put_witness`. Region 0 is the frame, RSP 8 into it.
-/

namespace X86.Pilot.AHxWit

open X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Pilot.ApplyHint

@[expose] public section

def S506 : SState := init [216, 40] [(.rsp, .ptr 0 8), (.r13, .ptr 1 0)]

sym_walk w506 := run code jumps [695] 506 S506

/-- `fp + base + len`, the walk's term. -/
def endS : Sym := .bin .add .W64 (.bin .add .W64 (.load 1 4 4) (.un .trunc .W32 (.reg .r14))) (.load 1 8 4)

theorem w506_ok : (w506.S0.reg .rsp == some (.ptr 0 8) && w506.S0.mem == [] && w506.S0.regions == [216, 40] &&
    w506.S1.reg .rdi == some (.reg .rbp) && w506.S1.reg .rsi == some (.reg .r12) &&
    w506.S1.reg .rdx == some (.load 1 24 8) && w506.S1.reg .rcx == some (.load 1 32 8) &&
    w506.S1.reg .r8 == some (.bin .add .W64 (.load 1 4 4) (.un .trunc .W32 (.reg .r14))) &&
    w506.S1.reg .r9 == some (.load 1 8 4) && w506.S1.reg .rsp == some (.ptr 0 208) && popsOk w506.S1 0 pushes &&
    w506.S1.mem == [] && w506.S1.regions == [216, 40]) = true := by
  decide +kernel

end

end X86.Pilot.AHxWit
