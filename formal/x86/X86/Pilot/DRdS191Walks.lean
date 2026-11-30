module

public import X86.Pilot.DRdWalks
public meta import X86.Code.F.Deferred_round
public meta import X86.Sym
public meta import X86.Pilot.DRdWalks

/-!
# `round`: the walk from 191, cut at 196

`DRdWalks.w191` reaches two calls (`fold(m)` when `u`'s capacity is zero, `free` else); `w191c` stops the first path at
196, so the walk has one return address.
-/

namespace X86.Pilot.DRd.F4

open X86 X86.Sym X86.Code.F.Deferred_round X86.Pilot.DRdWalks

@[expose] public section

sym_walk w191c := run code jumps [31, 196] 191 S191

theorem w191c_ok : (keeps w191c.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w191c.S1.reg .rdi == some (.reg .rbx) && w191c.S1.reg .rsp == some (.ptr 0 8) &&
    w191c.S1.reg .r14 == some (.load 0 72 8) && loadSym w191c.S1.mem 0 8 8 == .retAddr &&
    writesWithin w191c.S1 [(0, 8, 16)] && w191c.S1.regions == [160, 24, 24]) = true := by
  decide +kernel

end

end X86.Pilot.DRd.F4
