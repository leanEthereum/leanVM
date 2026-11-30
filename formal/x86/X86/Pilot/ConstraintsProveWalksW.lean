module

public import X86.Spec.Kit
public import X86.Code.F.Constraints_prove
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: the binds' tail from the weight's product, cut at 737 and 796

`w735t` stores the new weight in table `t`'s words 56 and 64 (region 1, the table at R13) and stops at 737. `w737`:
the next table (656), the next round (102), no airs (796, the `nA = 0` exit, refuted by the caller) or the
evaluations' head (766, `evals = Vec::new()` at 200).
-/

namespace X86.Pilot.ConstraintsProveWalksW

open X86.Sym X86.Code.F.Constraints_prove

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def S735t : SState := ((init [832, 72] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r13) 1 0
def S737 : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5

sym_walk w735t := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 737, 766, 796,
  819, 834] 735 S735t
sym_walk w737 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 737, 766, 796,
  819, 834] 737 S737

theorem w735t_ok : (keeps w735t.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14,
    .r15] && w735t.S0.reg .rsp == some (.ptr 0 32) && loadSym w735t.S0.mem 1 56 8 == .reg .rax &&
    loadSym w735t.S0.mem 1 64 8 == .reg .rdx && writesWithin w735t.S0 [(1, 56, 72)] &&
    w735t.S0.regions == [832, 72]) = true := by
  decide +kernel

theorem w737_ok : (keeps w737.S0 [.rax, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w737.S0.reg .rbx == some (.bin .add .W64 (.lit 18446744073709551544) (.reg .rbx)) &&
    w737.S0.reg .rcx == some (.reg .r12) && w737.S0.reg .rdx == some (.load 0 48 8) &&
    w737.S0.reg .r13 == some (.reg .r14) && w737.S0.reg .rsp == some (.ptr 0 32) &&
    writesWithin w737.S0 [] && w737.S0.regions == [832] &&
    keeps w737.S1 [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r12, .r14, .r15] &&
    w737.S1.reg .rax == some (.load 0 128 8) && w737.S1.reg .rbx == some (.load 0 192 8) &&
    w737.S1.reg .r11 == some (.load 0 160 8) && w737.S1.reg .r13 == some (.load 0 216 8) &&
    w737.S1.reg .rsp == some (.ptr 0 32) && writesWithin w737.S1 [] && w737.S1.regions == [832] &&
    keeps w737.S3 [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r12] &&
    w737.S3.reg .rbx == some (.load 0 624 8) && w737.S3.reg .r13 == some (.load 0 216 8) &&
    w737.S3.reg .r14 == some (.load 0 632 8) && w737.S3.reg .r15 == some (.lit 0) &&
    w737.S3.reg .rsp == some (.ptr 0 32) && loadSym w737.S3.mem 0 232 8 == .lit 0 &&
    loadSym w737.S3.mem 0 240 8 == .lit 8 && loadSym w737.S3.mem 0 248 8 == .lit 0 &&
    writesWithin w737.S3 [(0, 232, 256)] && w737.S3.regions == [832]) = true := by
  decide +kernel

end

end X86.Pilot.ConstraintsProveWalksW
