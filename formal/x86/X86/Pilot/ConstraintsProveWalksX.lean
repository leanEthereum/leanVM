module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Constraints_prove
public meta import X86.Code.F.Constraints_prove
public meta import X86.Sym

/-!
# `constraints::prove`: the fold's tail walks, cut at 711

`w702y` from `dispatch`'s return (702) with a cut at 711 (`unpack`'s arguments), so its calls all return at 735;
`w711` from 711 to `unpack` (back at 718); `w718y` from `unpack`'s return with a cut at 722, so its one call (`free`)
returns there.
-/

namespace X86.Pilot.ConstraintsProveWalksX

open X86.Sym X86.Code.F.Constraints_prove

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w702y` from directive 702; regions 1 at `.reg .r13`. -/
def S702y : SState := ((init [832, 72] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r13) 1 0
/-- Walk `w711` from directive 711; regions 1 at `.reg .r13`, 2 at `.load 1 24 8`. -/
def S711 : SState := (((init [832, 72, 48] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r13) 1 0).withAlias
    (.load 1 24 8) 2 0

/-- Walk `w718y` from directive 718 (`unpack` returned); regions 1 at `.reg .r13`. -/
def S718y : SState := ((init [832, 72] [(.rsp, .ptr 0 32)]).withAlign 0 5).withAlias (.reg .r13) 1 0

sym_walk w718y := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 711, 722, 766, 819,
    834] 718 S718y
sym_walk w702y := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 711, 766, 819, 834]
    702 S702y
sym_walk w711 := run code jumps [10, 36, 44, 54, 71, 102, 156, 159, 366, 406, 512, 520, 656, 686, 711, 766, 819, 834]
    711 S711

theorem w702y_ok2 : (keeps w702y.S2 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w702y.S2.reg .rcx == some (.load 0 56 8) && w702y.S2.reg .rdx == some (.load 0 96 8) &&
    w702y.S2.reg .rsi == some (.load 1 64 8) && w702y.S2.reg .rdi == some (.load 1 56 8) &&
    w702y.S2.reg .rsp == some (.ptr 0 24) && w702y.S2.reg .r14 == some (.bin .add .W64 (.reg .r13) (.lit 72)) &&
    w702y.S2.reg .r15 == some (.load 0 224 8) && loadSym w702y.S2.mem 0 24 8 == .retAddr &&
    loadSym w702y.S2.mem 1 16 8 == .reg .r14 && writesWithin w702y.S2 [(0, 24, 32), (1, 16, 24)] &&
    w702y.S2.regions == [832, 72]) = true := by
  decide +kernel

theorem w702y_ok3 : (keeps w702y.S3 [.rax, .rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w702y.S3.reg .rcx == some (.load 0 56 8) && w702y.S3.reg .rdx == some (.load 0 96 8) &&
    w702y.S3.reg .rsp == some (.ptr 0 32) && w702y.S3.reg .r15 == some (.load 0 224 8) &&
    loadSym w702y.S3.mem 1 16 8 == .reg .r14 && writesWithin w702y.S3 [(1, 16, 24)] &&
    w702y.S3.regions == [832, 72]) = true := by
  decide +kernel

theorem w711_ok : (keeps w711.S0 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w711.S0.reg .rax == some (.load 2 40 8) && w711.S0.reg .rcx == some (.lit 8) &&
    w711.S0.reg .rdx == some (.bin .add .W64 (.bin .mul .W64 (.load 2 40 8) (.lit 2)) (.lit 1)) &&
    w711.S0.reg .rsi == some (.reg .r13) && w711.S0.reg .rdi == some (.ptr 0 352) &&
    w711.S0.reg .rsp == some (.ptr 0 24) && loadSym w711.S0.mem 0 24 8 == .retAddr &&
    writesWithin w711.S0 [(0, 24, 32)] && w711.S0.regions == [832, 72, 48]) = true := by
  decide +kernel

theorem w718y_ok1 : (keeps w718y.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14,
    .r15] &&
    w718y.S1.reg .rdi == some (.load 1 8 8) && w718y.S1.reg .rsp == some (.ptr 0 24) &&
    loadSym w718y.S1.mem 0 24 8 == .retAddr && writesWithin w718y.S1 [(0, 24, 32)] &&
    w718y.S1.regions == [832, 72]) = true := by
  decide +kernel

end

end X86.Pilot.ConstraintsProveWalksX
