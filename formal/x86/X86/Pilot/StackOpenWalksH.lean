module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open
public meta import X86.Code.F.Stack_open_open
public meta import X86.Sym

/-!
# `stack_open::open`: the samples' store walk with its own regions

`w146` (directive 146, a challenge stored at `B m + 1264 + rbx`, then the next sample or the copy) with region 0 the
32 bytes below the body's RSP (the return address's slot) and region 1 the 1280 bytes from `B m + rbx`, apart: the
generated walk's region 0 (the whole frame) overlaps region 1.
-/

namespace X86.Pilot.StackOpenWalksH

open X86.Sym X86.Code.F.Stack_open_open

@[expose] public section

/-- Walk `w146`'s start: region 0 at `B m - 32`, region 1 at `.bin .add .W64 (.ptr 0 32) (.reg .rbx)`. -/
def S146 : SState := ((init [32, 1280] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add .W64 (.ptr 0 32)
    (.reg .rbx)) 1 0

sym_walk w146 := run code jumps [56, 95, 118, 143, 159, 179, 195, 209, 353, 380, 385, 479, 508, 547, 582, 601, 621,
    798, 851, 855, 871, 972, 1151, 1171, 1292, 1425, 1455, 1475, 1495, 1554, 1587, 1658, 1807, 1962, 1973, 1984, 2086,
    2120, 2145, 2171, 2353] 146 S146

theorem w146_ok : (
    (([.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] : List Reg64).all fun q =>
      w146.S0.reg q == some (.reg q)) &&
    w146.S0.reg .rbx == some (.bin .add .W64 (.lit 16) (.reg .rbx)) && w146.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym w146.S0.mem 1 1272 8 == .reg .rdx && loadSym w146.S0.mem 1 1264 8 == .reg .rax &&
    writesWithin w146.S0 [(1, 1264, 1280)] && w146.S0.regions == [32, 1280] &&
    (([.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] : List Reg64).all fun q =>
      w146.S1.reg q == some (.reg q)) &&
    w146.S1.reg .rbx == some (.bin .add .W64 (.lit 16) (.reg .rbx)) && w146.S1.reg .rdx == some (.lit 256) &&
    w146.S1.reg .rsi == some (.ptr 0 1296) && w146.S1.reg .rdi == some (.ptr 0 336) &&
    w146.S1.reg .rsp == some (.ptr 0 24) && loadSym w146.S1.mem 0 24 8 == .retAddr &&
    loadSym w146.S1.mem 1 1272 8 == .reg .rdx && loadSym w146.S1.mem 1 1264 8 == .reg .rax &&
    writesWithin w146.S1 [(0, 24, 32), (1, 1264, 1280)] && w146.S1.regions == [32, 1280]) = true := by
  decide +kernel

end

end X86.Pilot.StackOpenWalksH
