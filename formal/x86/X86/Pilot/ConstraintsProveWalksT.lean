module

public import X86.Pilot.ConstraintsProveWalksG
public meta import X86.Pilot.ConstraintsProveWalksG
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: the frees' walks from 819, cut at 828

`w819` reaches two calls to `free` with different return addresses (a state's, back at 824, and the tables', back at
833), so no single environment serves it. With 828 also cut: `w819t` reaches 819, 828 or the state's `free`; `w824t`
reaches 819 or 828; `w828` from 828 reaches 834 or the tables' `free` (back at 833).
-/

namespace X86.Pilot.ConstraintsProveWalksT

open X86.Sym X86.Code.F.Constraints_prove X86.Pilot.ConstraintsProveWalksG

@[expose] public section

/-- Walk `w828` from directive 828, `.LConstraints_prove_26:`. -/
def S828 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5

sym_walk w819t := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 828,
  834] 819 S819
sym_walk w824t := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 828,
  834] 824 S824
sym_walk w828 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 766, 819, 828,
  834] 828 S828

theorem w819t_ok : (
    keeps w819t.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w819t.S0.reg .rsp == some (.ptr 0 32) && w819t.S0.reg .r14 == some (.bin .add .W64 (.lit 72) (.reg .r14)) &&
    w819t.S0.mem == [] && w819t.S0.regions == [832, 16] &&
    csOk w819t.S1 && w819t.S1.reg .rdi == some (.load 1 8 8) && w819t.S1.reg .rsp == some (.ptr 0 24) &&
    loadSym w819t.S1.mem 0 24 8 == .retAddr && writesWithin w819t.S1 [(0, 24, 32)] &&
    w819t.S1.regions == [832, 16]) = true := by
  decide +kernel

theorem w824t_ok : (
    keeps w824t.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w824t.S0.reg .rsp == some (.ptr 0 32) && w824t.S0.reg .r14 == some (.bin .add .W64 (.lit 72) (.reg .r14)) &&
    w824t.S0.mem == [] && w824t.S0.regions == [832]) = true := by
  decide +kernel

theorem w828_ok : (w828.S0.reg .rsp == some (.ptr 0 32) && w828.S0.mem == [] && csOk w828.S1 &&
    w828.S1.reg .rdi == some (.reg .r13) && w828.S1.reg .rsp == some (.ptr 0 24) &&
    loadSym w828.S1.mem 0 24 8 == .retAddr && writesWithin w828.S1 [(0, 24, 32)] && w828.S1.regions == [832]) =
    true := by
  decide +kernel

end

end X86.Pilot.ConstraintsProveWalksT
