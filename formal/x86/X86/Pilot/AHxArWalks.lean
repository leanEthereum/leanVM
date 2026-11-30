module

public import X86.Pilot.ApplyHintOomWalks

/-!
# `cpu::execute::apply_hint`, arms 1 to 4 (the allocations): the walks

`w343` (`.L_19`): the frame popped and the tail jump to `alloc(m, g, &advice.next_free, fp, ptr, size)`, the
arguments as the arm left them. `w303` (arm 2, `Alloc`): `ptr`, `size` from the hint (region 1), `next_free` at
`advice + 40`, to 343.
-/

namespace X86.Pilot.AHxAr

open X86.Sym X86.Code.F.Execute_apply_hint_73260f48 X86.Pilot.ApplyHint

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def S343 : SState := init [216] [(.rsp, .ptr 0 8)]

sym_walk w343 := run code jumps [] 343 S343

theorem w343_ok : (w343.S0.reg .rsp == some (.ptr 0 208) && popsOk w343.S0 0 pushes &&
    keeps w343.S0 [.rdi, .rsi, .rdx, .rcx, .r8, .r9] && writesWithin w343.S0 [] &&
    w343.S0.regions == [216]) = true := by
  decide +kernel

def S303 : SState := init [216, 12] [(.rsp, .ptr 0 8), (.r13, .ptr 1 0)]

sym_walk w303 := run code jumps [343] 303 S303

theorem w303_ok : (w303.S0.reg .rsp == some (.ptr 0 8) && w303.S0.reg .rdi == some (.reg .rbp) &&
    w303.S0.reg .rsi == some (.reg .rcx) && w303.S0.reg .rdx == some (.bin .add .W64 (.lit 40) (.reg .r12)) &&
    w303.S0.reg .rcx == some (.un .trunc .W32 (.reg .r14)) && w303.S0.reg .r8 == some (.load 1 4 4) &&
    w303.S0.reg .r9 == some (.load 1 8 4) && keeps w303.S0 [.rbx, .rbp, .r14, .r15] &&
    writesWithin w303.S0 [] && w303.S0.regions == [216, 12]) = true := by
  decide +kernel

end

end X86.Pilot.AHxAr
