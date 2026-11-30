module

public import X86.Spec.Kit
public import X86.Code.F.Constraints_prove
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: the round polynomial's first walk, cut at 537 and 570

`w520` reaches two calls of `field::mul` with different return addresses; cut at the branch on `zeta_m = 0`:
`w520p` (520 to 537, `zeta_m ≠ 0`, or 570, `zeta_m = 0`; the `eq` table's length halved; the bounds check), `w537`
and `w570` (each to its `field::mul`).
-/

namespace X86.Pilot.ConstraintsProveWalksP

open X86.Sym X86.Code.F.Constraints_prove

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def S520p : SState := ((init [832, 16] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.load 0 56 8) 1 0
def S0p : SState := (init [832] [(.rsp, .ptr 0 32)]).withAlign 0 5

sym_walk w520p := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 537, 570, 656, 686, 766, 819,
    834] 520 S520p
sym_walk w537 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 537, 570, 656, 686, 766, 819,
    834] 537 S0p
sym_walk w570 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 537, 570, 656, 686, 766, 819,
    834] 570 S0p

theorem w520p_ok : (keeps w520p.S1 [.rbp, .r11, .r15] && w520p.S1.reg .rsp == some (.ptr 0 32) &&
    w520p.S1.reg .rbx == some (.load 1 0 8) && w520p.S1.reg .r12 == some (.load 1 8 8) &&
    w520p.S1.reg .r14 == some (.bin .xor .W64 (.load 1 0 8) (.lit 1)) && loadSym w520p.S1.mem 0 56 8 == .load 1 8 8 &&
    writesWithin w520p.S1 [(0, 56, 64)] && w520p.S1.regions == [832, 16] &&
    keeps w520p.S3 [.rbp, .r11, .r15] && w520p.S3.reg .rsp == some (.ptr 0 32) &&
    w520p.S3.reg .rbx == some (.load 1 0 8) && w520p.S3.reg .r12 == some (.load 1 8 8) &&
    w520p.S3.reg .r14 == some (.bin .xor .W64 (.load 1 0 8) (.lit 1)) && loadSym w520p.S3.mem 0 56 8 == .load 1 8 8 &&
    loadSym w520p.S3.mem 0 520 8 == .reg .rax && writesWithin w520p.S3 [(0, 56, 64), (0, 520, 528)] &&
    w520p.S3.regions == [832, 16]) = true := by
  decide +kernel

theorem w537_ok : (keeps w537.S0 [.rbx, .rbp, .r11, .r13, .r14] && w537.S0.reg .rsp == some (.ptr 0 24) &&
    w537.S0.reg .rcx == some (.load 0 768 8) && w537.S0.reg .rdx == some (.load 0 48 8) &&
    w537.S0.reg .rsi == some (.reg .r12) && w537.S0.reg .rdi == some (.reg .r14) &&
    w537.S0.reg .r12 == some (.load 0 768 8) && w537.S0.reg .r15 == some (.reg .r11) &&
    loadSym w537.S0.mem 0 24 8 == .retAddr && loadSym w537.S0.mem 0 48 8 == .load 0 48 8 &&
    writesWithin w537.S0 [(0, 24, 32), (0, 48, 56)] && w537.S0.regions == [832]) = true := by
  decide +kernel

theorem w570_ok : (keeps w570.S0 [.rbp, .r11, .r12, .r14, .r15] && w570.S0.reg .rsp == some (.ptr 0 24) &&
    w570.S0.reg .rbx == some (.bin .xor .W64 (.load 0 64 8) (.reg .r11)) &&
    w570.S0.reg .rcx == some (.bin .xor .W64 (.load 0 64 8) (.reg .r11)) &&
    w570.S0.reg .rdx == some (.bin .xor .W64 (.load 0 72 8) (.load 0 128 8)) &&
    w570.S0.reg .r13 == some (.bin .xor .W64 (.load 0 72 8) (.load 0 128 8)) &&
    w570.S0.reg .rsi == some (.reg .r12) && w570.S0.reg .rdi == some (.reg .r14) &&
    loadSym w570.S0.mem 0 24 8 == .retAddr && writesWithin w570.S0 [(0, 24, 32)] &&
    w570.S0.regions == [832]) = true := by
  decide +kernel

end

end X86.Pilot.ConstraintsProveWalksP
