module

public import X86.Pilot.DRdWalks
public meta import X86.Code.F.Deferred_round
public meta import X86.Sym
public meta import X86.Pilot.DRdWalks

/-!
# `round`: the walk from 167, cut at 173

`w167g` starts at directive 167 with region 1 at `challenges`' header (the frame's 48) and stops at 173: not full, the
jump to 173 (`S0`); full, the call to `grow_one` (`S1`), back at 173.
-/

namespace X86.Pilot.DRd.F3

open X86 X86.Sym X86.Code.F.Deferred_round
open X86.Pilot.DRdWalks (keeps)

@[expose] public section

/-- Walk `w167g` from directive 167; region 1 at `.load 0 48 8`. -/
def S167g : SState := ((init [160, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.load 0 48 8) 1 0

sym_walk w167g := run code jumps [31, 173] 167 S167g

theorem w167g_ok : (keeps w167g.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w167g.S0.reg .rbx == some (.load 1 16 8) && w167g.S0.reg .r14 == some (.load 0 48 8) &&
    w167g.S0.reg .rsp == some (.ptr 0 16) && w167g.S0.mem == [] && w167g.S0.regions == [160, 24] &&
    keeps w167g.S1 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w167g.S1.reg .rbx == some (.load 1 16 8) && w167g.S1.reg .r14 == some (.load 0 48 8) &&
    w167g.S1.reg .rdi == some (.load 0 48 8) && w167g.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym w167g.S1.mem 0 8 8 == .retAddr && writesWithin w167g.S1 [(0, 8, 16)] &&
    w167g.S1.regions == [160, 24]) = true := by
  decide +kernel

end

end X86.Pilot.DRd.F3
