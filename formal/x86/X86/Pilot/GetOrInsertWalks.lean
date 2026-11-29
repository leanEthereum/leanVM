module

public import X86.Spec.Kit
public import X86.Code.F.Get_or_insert
public meta import X86.Code.F.Get_or_insert
public meta import X86.Sym

/-!
# `cpu::hints::WordMap::get_or_insert`'s walks (no proof yet)

Written by `scripts/walkgen.py Get_or_insert`: a draft for a pilot's walks module. Walk `wI` starts at directive `I`;
the cuts are the loop heads, the divisions, the frame's restores and joins. Region 0 is the stack: 176 bytes up to the
return address's end, RSP at its offset in each walk. Further regions are the aliases each walk's accesses need.
-/

namespace X86.Pilot.GetOrInsertWalks

open X86.Sym X86.Code.F.Get_or_insert

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry; regions 1 at `.reg .rdi`. -/
def S0 : SState := ((init [176, 32] [(.rsp, .ptr 0 168)]).withAlign 0 4).withAlias (.reg .rdi) 1 0
/-- Walk `w34` from directive 34, `testq %rax, %rax`. -/
def S34 : SState := (init [176] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w42` from directive 42, `.LGet_or_insert_8:`; regions 1 at `.reg .rax`, 2 at `.reg .r14`. -/
def S42 : SState := (((init [176, 8, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rax) 1 0).withAlias
    (.reg .r14) 2 0
/-- Walk `w65` from directive 65, `.LGet_or_insert_10:`; regions 1 at `.bin .add .W64 (.reg .rdi) (.reg .r14)`. -/
def S65 : SState := ((init [176, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .rdi) (.reg
    .r14)) 1 0
/-- Walk `w81` from directive 81, `cmpq %rbx, %rax`; regions 1 at `.bin .add .W64 (.reg .r15) (.bin .mul .W64
(.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 8))`. -/
def S81 : SState := ((init [176, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .r15) (.bin
    .mul .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 8))) 1 0
/-- Walk `w98` from directive 98, `movq %rbx, %rsi`. -/
def S98 : SState := (init [176] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w111` from directive 111, `cmpq %r13, %rax`; regions 1 at `.bin .add .W64 (.reg .r12) (.bin .mul .W64
(.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 8))`, 2 at `.reg .r14`. -/
def S111 : SState := (((init [176, 20, 32] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .r12)
    (.bin .mul .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 8))) 1 0).withAlias (.reg
    .r14) 2 0

sym_walk w0 := run code jumps [42, 65] 0 S0
sym_walk w34 := run code jumps [42, 65] 34 S34
sym_walk w42 := run code jumps [42, 65] 42 S42
sym_walk w65 := run code jumps [42, 65] 65 S65
sym_walk w81 := run code jumps [42, 65] 81 S81
sym_walk w98 := run code jumps [42, 65] 98 S98
sym_walk w111 := run code jumps [42, 65] 111 S111

theorem w0_ok : (keeps w0.S0 [.rcx, .r8, .r9, .r10, .r11] &&
    w0.S0.reg .rax == some (.bin .add .W64 (.bin .mul .W64 (.load 1 24 8) (.lit 2)) (.lit 2)) &&
    w0.S0.reg .rbx == some (.un .trunc .W32 (.reg .rdx)) && w0.S0.reg .rdx == some (.reg .rsi) &&
    w0.S0.reg .rsi == some (.load 1 16 8) && w0.S0.reg .rdi == some (.load 1 8 8) &&
    w0.S0.reg .rbp == some (.reg .rsi) && w0.S0.reg .rsp == some (.ptr 0 8) &&
    w0.S0.reg .r12 == some (.load 1 8 8) && w0.S0.reg .r13 == some (.load 1 16 8) &&
    w0.S0.reg .r14 == some (.reg .rdi) && w0.S0.reg .r15 == some (.load 1 24 8) &&
    loadSym w0.S0.mem 0 8 8 == .retAddr && loadSym w0.S0.mem 0 120 8 == .reg .rbx &&
    loadSym w0.S0.mem 0 128 8 == .reg .r12 && loadSym w0.S0.mem 0 136 8 == .reg .r13 &&
    loadSym w0.S0.mem 0 144 8 == .reg .r14 && loadSym w0.S0.mem 0 152 8 == .reg .r15 &&
    loadSym w0.S0.mem 0 160 8 == .reg .rbp && writesWithin w0.S0 [(0, 8, 16), (0, 120, 168)] &&
    w0.S0.regions == [176, 32] && keeps w0.S1 [.rcx, .rbp, .r8, .r9, .r10, .r11] &&
w0.S1.reg .rax == some (.bin .mul .W64 (.ite (.not (.cmp .ult .W64 (.bin .mul .W64 (.load 1 16 8) (.lit 2)) (.lit
      17))) (.bin .mul .W64 (.load 1 16 8) (.lit 2)) (.lit 16)) (.lit 8)) &&
    w0.S1.reg .rbx == some (.un .trunc .W32 (.reg .rdx)) && w0.S1.reg .rdx == some (.reg .rsi) &&
    w0.S1.reg .rsi == some (.lit 8) && w0.S1.reg .rsp == some (.ptr 0 8) &&
w0.S1.reg .r12 == some (.ite (.not (.cmp .ult .W64 (.bin .mul .W64 (.load 1 16 8) (.lit 2)) (.lit 17))) (.bin .mul
      .W64 (.load 1 16 8) (.lit 2)) (.lit 16)) && w0.S1.reg .r13 == some (.load 1 16 8) &&
    w0.S1.reg .r14 == some (.reg .rdi) && w0.S1.reg .r15 == some (.load 1 24 8) &&
    loadSym w0.S1.mem 0 8 8 == .retAddr && loadSym w0.S1.mem 0 48 8 == .reg .rsi &&
    loadSym w0.S1.mem 0 120 8 == .reg .rbx && loadSym w0.S1.mem 0 128 8 == .reg .r12 &&
    loadSym w0.S1.mem 0 136 8 == .reg .r13 && loadSym w0.S1.mem 0 144 8 == .reg .r14 &&
    loadSym w0.S1.mem 0 152 8 == .reg .r15 && loadSym w0.S1.mem 0 160 8 == .reg .rbp &&
    writesWithin w0.S1 [(0, 8, 16), (0, 48, 56), (0, 120, 168)] && w0.S1.regions == [176, 32] &&
    keeps w0.S2 [.rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11] && w0.S2.reg .rax == some (.lit 192153584101141162) &&
    w0.S2.reg .rbx == some (.un .trunc .W32 (.reg .rdx)) && w0.S2.reg .rdx == some (.reg .rsi) &&
    w0.S2.reg .rsp == some (.ptr 0 16) &&
w0.S2.reg .r12 == some (.ite (.not (.cmp .ult .W64 (.bin .mul .W64 (.load 1 16 8) (.lit 2)) (.lit 17))) (.bin .mul
      .W64 (.load 1 16 8) (.lit 2)) (.lit 16)) && w0.S2.reg .r13 == some (.load 1 16 8) &&
    w0.S2.reg .r14 == some (.reg .rdi) && w0.S2.reg .r15 == some (.load 1 24 8) &&
    loadSym w0.S2.mem 0 48 8 == .reg .rsi && loadSym w0.S2.mem 0 120 8 == .reg .rbx &&
    loadSym w0.S2.mem 0 128 8 == .reg .r12 && loadSym w0.S2.mem 0 136 8 == .reg .r13 &&
    loadSym w0.S2.mem 0 144 8 == .reg .r14 && loadSym w0.S2.mem 0 152 8 == .reg .r15 &&
    loadSym w0.S2.mem 0 160 8 == .reg .rbp && writesWithin w0.S2 [(0, 48, 56), (0, 120, 168)] &&
    w0.S2.regions == [176, 32]) = true := by
  decide +kernel

theorem w34_ok : (csOk w34.S0 && keeps w34.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w34.S0.reg .rsp == some (.ptr 0 16) && w34.S0.mem == [] && w34.S0.regions == [176] && csOk w34.S1 &&
    keeps w34.S1 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w34.S1.reg .rcx == some (.reg .r12) &&
    w34.S1.reg .rsp == some (.ptr 0 16) && loadSym w34.S1.mem 0 88 8 == .lit 0 &&
    loadSym w34.S1.mem 0 80 8 == .reg .rax && loadSym w34.S1.mem 0 72 8 == .reg .r12 &&
    loadSym w34.S1.mem 0 20 4 == .un .trunc .W32 (.reg .rbx) && loadSym w34.S1.mem 0 32 8 == .reg .r15 &&
    writesWithin w34.S1 [(0, 20, 24), (0, 32, 40), (0, 72, 96)] && w34.S1.regions == [176]) = true := by
  decide +kernel

theorem w42_ok : (csOk w42.S0 && keeps w42.S0 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w42.S0.reg .rax == some (.bin .add .W64 (.lit 24) (.reg .rax)) &&
    w42.S0.reg .rcx == some (.bin .sub .W64 (.reg .rcx) (.lit 1)) && w42.S0.reg .rsp == some (.ptr 0 16) &&
    loadSym w42.S0.mem 1 0 8 == .lit 0 && writesWithin w42.S0 [(1, 0, 8)] && w42.S0.regions == [176, 8, 24] &&
    keeps w42.S1 [.rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] && w42.S1.reg .rax == some (.reg .r12) &&
    w42.S1.reg .rbx == some (.reg .r12) &&
w42.S1.reg .rcx == some (.bin .add .W64 (.bin .shl .W64 (.reg .r13) (.lit 3)) (.bin .mul .W64 (.bin .shl .W64 (.reg
      .r13) (.lit 3)) (.lit 2))) && w42.S1.reg .rsi == some (.load 0 80 8) &&
    w42.S1.reg .rdi == some (.load 2 8 8) && w42.S1.reg .rsp == some (.ptr 0 16) &&
    w42.S1.reg .r13 == some (.bin .shl .W64 (.reg .r13) (.lit 3)) && w42.S1.reg .r14 == some (.lit 0) &&
loadSym w42.S1.mem 0 64 8 == .bin .add .W64 (.bin .shl .W64 (.reg .r13) (.lit 3)) (.bin .mul .W64 (.bin .shl .W64
      (.reg .r13) (.lit 3)) (.lit 2)) && loadSym w42.S1.mem 0 24 8 == .reg .r12 &&
    loadSym w42.S1.mem 0 40 8 == .reg .r14 && loadSym w42.S1.mem 2 8 8 == .load 0 80 8 &&
    loadSym w42.S1.mem 2 0 8 == .load 0 72 8 && loadSym w42.S1.mem 2 16 8 == .reg .r12 &&
    loadSym w42.S1.mem 0 56 8 == .load 2 0 8 && loadSym w42.S1.mem 0 112 8 == .reg .r12 &&
    loadSym w42.S1.mem 0 104 8 == .load 0 80 8 && loadSym w42.S1.mem 0 96 8 == .load 0 72 8 &&
    loadSym w42.S1.mem 1 0 8 == .lit 0 &&
    writesWithin w42.S1 [(0, 24, 32), (0, 40, 48), (0, 56, 72), (0, 96, 120), (1, 0, 8), (2, 0, 24)] &&
    w42.S1.regions == [176, 8, 24]) = true := by
  decide +kernel

theorem w65_ok : (keeps w65.S0 [.rax, .rcx, .r8, .r9, .r10, .r11] && w65.S0.reg .rbx == some (.load 0 20 4) &&
    w65.S0.reg .rdx == some (.load 0 48 8) && w65.S0.reg .rsi == some (.load 0 24 8) &&
    w65.S0.reg .rdi == some (.reg .rsi) && w65.S0.reg .rbp == some (.load 0 48 8) &&
    w65.S0.reg .rsp == some (.ptr 0 8) && w65.S0.reg .r12 == some (.reg .rsi) &&
    w65.S0.reg .r13 == some (.load 0 24 8) && w65.S0.reg .r14 == some (.load 0 40 8) &&
    w65.S0.reg .r15 == some (.load 0 32 8) && loadSym w65.S0.mem 0 8 8 == .retAddr &&
    writesWithin w65.S0 [(0, 8, 16)] && w65.S0.regions == [176, 24] &&
    keeps w65.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w65.S1.reg .rbx == some (.reg .rsi) && w65.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym w65.S1.mem 0 8 8 == .retAddr && writesWithin w65.S1 [(0, 8, 16)] && w65.S1.regions == [176, 24] &&
    keeps w65.S2 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w65.S2.reg .rax == some (.load 1 0 8) && w65.S2.reg .rsp == some (.ptr 0 16) &&
    w65.S2.reg .r14 == some (.bin .add .W64 (.lit 24) (.reg .r14)) && w65.S2.mem == [] &&
    w65.S2.regions == [176, 24] && keeps w65.S3 [.rcx, .r8, .r9, .r10, .r11] &&
    w65.S3.reg .rax == some (.load 1 0 8) && w65.S3.reg .rbx == some (.load 0 20 4) &&
    w65.S3.reg .rdx == some (.load 0 48 8) && w65.S3.reg .rsi == some (.load 0 24 8) &&
    w65.S3.reg .rdi == some (.reg .rsi) && w65.S3.reg .rbp == some (.load 0 48 8) &&
    w65.S3.reg .rsp == some (.ptr 0 8) && w65.S3.reg .r12 == some (.reg .rsi) &&
    w65.S3.reg .r13 == some (.load 0 24 8) && w65.S3.reg .r14 == some (.load 0 40 8) &&
    w65.S3.reg .r15 == some (.load 0 32 8) && loadSym w65.S3.mem 0 8 8 == .retAddr &&
    writesWithin w65.S3 [(0, 8, 16)] && w65.S3.regions == [176, 24] &&
    keeps w65.S4 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w65.S4.reg .rax == some (.load 1 0 8) && w65.S4.reg .rbx == some (.reg .rsi) &&
    w65.S4.reg .rsp == some (.ptr 0 8) && loadSym w65.S4.mem 0 8 8 == .retAddr && writesWithin w65.S4 [(0, 8, 16)] &&
    w65.S4.regions == [176, 24] && keeps w65.S5 [.rbx, .rcx, .r8, .r9, .r10, .r11, .r14] &&
    w65.S5.reg .rax == some (.load 1 0 8) && w65.S5.reg .rdx == some (.load 1 8 8) &&
    w65.S5.reg .rsi == some (.reg .rbx) && w65.S5.reg .rdi == some (.reg .rsi) &&
    w65.S5.reg .rbp == some (.load 1 16 8) && w65.S5.reg .rsp == some (.ptr 0 8) &&
    w65.S5.reg .r12 == some (.reg .rdi) && w65.S5.reg .r13 == some (.load 1 8 8) &&
    w65.S5.reg .r15 == some (.reg .rsi) && loadSym w65.S5.mem 0 8 8 == .retAddr &&
    writesWithin w65.S5 [(0, 8, 16)] && w65.S5.regions == [176, 24]) = true := by
  decide +kernel

theorem w81_ok : (csOk w81.S0 && keeps w81.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w81.S0.reg .rsp == some (.ptr 0 16) && w81.S0.mem == [] && w81.S0.regions == [176, 24] &&
    keeps w81.S1 [.rbx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w81.S1.reg .rax == some (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) &&
    w81.S1.reg .rcx == some (.load 0 64 8) && w81.S1.reg .rsi == some (.reg .r15) &&
    w81.S1.reg .rdi == some (.reg .r12) && w81.S1.reg .rsp == some (.ptr 0 16) &&
    w81.S1.reg .r14 == some (.bin .add .W64 (.lit 24) (.reg .r14)) && loadSym w81.S1.mem 1 16 8 == .reg .rbp &&
    loadSym w81.S1.mem 1 8 8 == .reg .r13 && loadSym w81.S1.mem 1 0 8 == .lit 1 &&
    writesWithin w81.S1 [(1, 0, 24)] && w81.S1.regions == [176, 24]) = true := by
  decide +kernel

theorem w98_ok : (keeps w98.S0 [.rax, .rcx, .r8, .r9, .r10, .r11] && w98.S0.reg .rbx == some (.load 0 20 4) &&
    w98.S0.reg .rdx == some (.load 0 48 8) && w98.S0.reg .rsi == some (.load 0 24 8) &&
    w98.S0.reg .rdi == some (.reg .rbx) && w98.S0.reg .rbp == some (.load 0 48 8) &&
    w98.S0.reg .rsp == some (.ptr 0 8) && w98.S0.reg .r12 == some (.reg .rbx) &&
    w98.S0.reg .r13 == some (.load 0 24 8) && w98.S0.reg .r14 == some (.load 0 40 8) &&
    w98.S0.reg .r15 == some (.load 0 32 8) && loadSym w98.S0.mem 0 8 8 == .retAddr &&
    writesWithin w98.S0 [(0, 8, 16)] && w98.S0.regions == [176]) = true := by
  decide +kernel

theorem w111_ok : (csOk w111.S0 && keeps w111.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w111.S0.reg .rsp == some (.ptr 0 16) && w111.S0.mem == [] && w111.S0.regions == [176, 20, 32] &&
    keeps w111.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w111.S1.reg .rax == some (.un .trunc .W32 (.reg .rbx)) && w111.S1.reg .rbx == some (.load 0 120 8) &&
    w111.S1.reg .rbp == some (.load 0 160 8) && w111.S1.reg .rsp == some (.ptr 0 176) &&
    w111.S1.reg .r12 == some (.load 0 128 8) && w111.S1.reg .r13 == some (.load 0 136 8) &&
    w111.S1.reg .r14 == some (.load 0 144 8) && w111.S1.reg .r15 == some (.load 0 152 8) &&
    loadSym w111.S1.mem 2 24 8 == .bin .add .W64 (.reg .r15) (.lit 1) &&
    loadSym w111.S1.mem 1 16 4 == .un .trunc .W32 (.reg .rbx) && loadSym w111.S1.mem 1 8 8 == .reg .rbp &&
    loadSym w111.S1.mem 1 0 8 == .lit 1 && writesWithin w111.S1 [(1, 0, 20), (2, 24, 32)] &&
    w111.S1.regions == [176, 20, 32] && keeps w111.S2 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w111.S2.reg .rax == some (.load 1 16 4) && w111.S2.reg .rbx == some (.load 0 120 8) &&
    w111.S2.reg .rbp == some (.load 0 160 8) && w111.S2.reg .rsp == some (.ptr 0 176) &&
    w111.S2.reg .r12 == some (.load 0 128 8) && w111.S2.reg .r13 == some (.load 0 136 8) &&
    w111.S2.reg .r14 == some (.load 0 144 8) && w111.S2.reg .r15 == some (.load 0 152 8) && w111.S2.mem == [] &&
    w111.S2.regions == [176, 20, 32]) = true := by
  decide +kernel

end

end X86.Pilot.GetOrInsertWalks
