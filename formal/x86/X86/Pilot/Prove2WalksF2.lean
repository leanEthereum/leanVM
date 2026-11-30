module

public import X86.Spec.Kit
public import X86.Code.F.Prove_2
public meta import X86.Code.F.Prove_2
public meta import X86.Sym

/-!
# `StableProver::prove`: walks from directive 800 to 886

From `scripts/walkgen.py Prove_2` (its walks starting at 800 to 886, the cuts of the whole function), each long
check split by leaf state (`wI_okK`: the facts of leaf `K`, `wI_okK_J` its parts). Region 0 is the stack: 2464 bytes
up to the return address's end, the body's RSP at 16.
-/

namespace X86.Pilot.Prove2WalksF2

open X86.Sym X86.Code.F.Prove_2

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w814` from directive 814, `.LProve_2_98:`; regions 1 at `.reg .r12`. -/
def S814 : SState := ((init [2464, 40] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r12) 1 0
/-- Walk `w825` from directive 825, `movq %rdx, %r8`. -/
def S825 : SState := (init [2464] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w838` from directive 838, `jmp .LProve_2_107`. -/
def S838 : SState := (init [2464] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w846` from directive 846, `.LProve_2_107:`. -/
def S846 : SState := (init [2464] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w855` from directive 855, `.LProve_2_104:`. -/
def S855 : SState := (init [2464] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w878` from directive 878, `.LProve_2_110:`. -/
def S878 : SState := (init [2464] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w814 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 814 S814

sym_walk w825 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 825 S825

sym_walk w838 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 838 S838

sym_walk w846 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 846 S846

sym_walk w855 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 855 S855

sym_walk w878 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 878 S878

theorem w814_ok0 : (keeps w814.S0 [.rax, .rbx, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w814.S0.reg .rcx ==
    some (.load 0 424 8) && w814.S0.reg .rdx == some (.load 0 432 8) && w814.S0.reg .rsi == some (.bin .add .W64
    (.load 0 96 8) (.lit 1)) && w814.S0.reg .rbp == some (.load 1 0 8) && w814.S0.reg .rsp == some (.ptr 0 16) &&
    w814.S0.reg .r14 == some (.load 0 416 8) && w814.S0.mem == [] && w814.S0.regions == [2464, 40]) = true := by
  decide +kernel

theorem w814_ok1 : (keeps w814.S1 [.rbx, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w814.S1.reg .rax == some
    (.bin .add .W64 (.lit 1176) (.bin .add .W64 (.ptr 0 16) (.bin .add .W64 (.lit 88) (.load 0 176 8)))) &&
    w814.S1.reg .rcx == some (.bin .add .W64 (.lit 88) (.load 0 176 8)) && w814.S1.reg .rdx == some (.load 0 432 8) &&
    w814.S1.reg .rsi == some (.bin .add .W64 (.load 0 96 8) (.lit 1)) && w814.S1.reg .rbp == some (.load 1 0 8) &&
    w814.S1.reg .rsp == some (.ptr 0 16) && w814.S1.reg .r14 == some (.load 0 416 8) && loadSym w814.S1.mem 0 176 8 ==
    .bin .add .W64 (.lit 88) (.load 0 176 8) && loadSym w814.S1.mem 0 168 8 == .bin .add .W64 (.load 0 168 8) (.lit 1)
    && writesWithin w814.S1 [(0, 168, 184)] && w814.S1.regions == [2464, 40]) = true := by
  decide +kernel

theorem w814_ok2_0 : (keeps w814.S2 [.rbx, .r10, .r11, .r12, .r13, .r15] && w814.S2.reg .rax == some (.bin .add .W64
    (.lit 1176) (.bin .add .W64 (.ptr 0 16) (.bin .add .W64 (.lit 88) (.load 0 176 8)))) && w814.S2.reg .rcx == some
    (.load 0 392 8) && w814.S2.reg .rdx == some (.lit 6) && w814.S2.reg .rsi == some (.load 0 40 8) && w814.S2.reg
    .rdi == some (.ptr 0 480) && w814.S2.reg .rbp == some (.load 1 0 8) && w814.S2.reg .rsp == some (.ptr 0 8) &&
    w814.S2.reg .r8 == some (.load 0 416 8) && w814.S2.reg .r9 == some (.ptr 0 1552) && w814.S2.reg .r14 == some
    (.load 0 416 8) && loadSym w814.S2.mem 0 8 8 == .retAddr) = true := by
  decide +kernel

theorem w814_ok2_1 : (loadSym w814.S2.mem 0 176 8 == .bin .add .W64 (.lit 88) (.load 0 176 8) && loadSym w814.S2.mem 0
    168 8 == .bin .add .W64 (.load 0 168 8) (.lit 1) && writesWithin w814.S2 [(0, 8, 16), (0, 168, 184)] &&
    w814.S2.regions == [2464, 40]) = true := by
  decide +kernel

theorem w814_ok3_0 : (keeps w814.S3 [.rbx, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w814.S3.reg .rax == some (.bin
    .add .W64 (.lit 1176) (.bin .add .W64 (.ptr 0 16) (.bin .add .W64 (.lit 88) (.load 0 176 8)))) && w814.S3.reg .rcx
    == some (.bin .add .W64 (.lit 88) (.load 0 176 8)) && w814.S3.reg .rdx == some (.load 0 432 8) && w814.S3.reg .rsi
    == some (.bin .add .W64 (.load 0 96 8) (.lit 1)) && w814.S3.reg .rdi == some (.load 0 384 8) && w814.S3.reg .rbp
    == some (.load 1 0 8) && w814.S3.reg .rsp == some (.ptr 0 8) && w814.S3.reg .r14 == some (.load 0 416 8) &&
    loadSym w814.S3.mem 0 8 8 == .retAddr && loadSym w814.S3.mem 0 176 8 == .bin .add .W64 (.lit 88) (.load 0 176 8)
    && loadSym w814.S3.mem 0 168 8 == .bin .add .W64 (.load 0 168 8) (.lit 1)) = true := by
  decide +kernel

theorem w814_ok3_1 : (writesWithin w814.S3 [(0, 8, 16), (0, 168, 184)] && w814.S3.regions == [2464, 40]) = true := by
  decide +kernel

theorem w814_ok4 : (keeps w814.S4 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w814.S4.reg .rdi == some (.load 0 64 8) && w814.S4.reg .rbp == some (.load 1 0 8) && w814.S4.reg .rsp == some
    (.ptr 0 8) && loadSym w814.S4.mem 0 8 8 == .retAddr && writesWithin w814.S4 [(0, 8, 16)] && w814.S4.regions ==
    [2464, 40]) = true := by
  decide +kernel

theorem w814_ok5 : (keeps w814.S5 [.rax, .rbx, .r8, .r9, .r10, .r11, .r12, .r15] && w814.S5.reg .rcx == some (.load 1
    32 8) && w814.S5.reg .rdx == some (.load 1 24 8) && w814.S5.reg .rsi == some (.reg .r15) && w814.S5.reg .rdi ==
    some (.reg .rbx) && w814.S5.reg .rbp == some (.load 1 0 8) && w814.S5.reg .rsp == some (.ptr 0 8) && w814.S5.reg
    .r13 == some (.load 1 8 8) && w814.S5.reg .r14 == some (.load 1 16 8) && loadSym w814.S5.mem 0 8 8 == .retAddr &&
    writesWithin w814.S5 [(0, 8, 16)] && w814.S5.regions == [2464, 40]) = true := by
  decide +kernel

theorem w825_ok0 : (keeps w825.S0 [.rax, .rbx, .rbp, .r9, .r10, .r11, .r12, .r14, .r15] && w825.S0.reg .rcx == some
    (.reg .rdx) && w825.S0.reg .rdx == some (.reg .rax) && w825.S0.reg .rsi == some (.bin .sub .W64 (.reg .r13) (.load
    0 48 8)) && w825.S0.reg .rdi == some (.load 0 32 8) && w825.S0.reg .rsp == some (.ptr 0 8) && w825.S0.reg .r8 ==
    some (.reg .rdx) && w825.S0.reg .r13 == some (.bin .sub .W64 (.reg .r13) (.load 0 48 8)) && loadSym w825.S0.mem 0
    8 8 == .retAddr && writesWithin w825.S0 [(0, 8, 16)] && w825.S0.regions == [2464]) = true := by
  decide +kernel

theorem w825_ok1 : (csOk w825.S1 && keeps w825.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .r9, .r10, .r11] && w825.S1.reg .rsp
    == some (.ptr 0 16) && w825.S1.reg .r8 == some (.reg .rdx) && w825.S1.mem == [] && w825.S1.regions == [2464]) =
    true := by
  decide +kernel

theorem w825_ok2 : (keeps w825.S2 [.rax, .rbx, .rbp, .r9, .r10, .r11, .r12, .r15] && w825.S2.reg .rcx == some (.reg
    .rax) && w825.S2.reg .rdx == some (.bin .sub .W64 (.reg .r14) (.load 0 48 8)) && w825.S2.reg .rsi == some (.bin
    .sub .W64 (.reg .r13) (.load 0 48 8)) && w825.S2.reg .rdi == some (.load 0 32 8) && w825.S2.reg .rsp == some (.ptr
    0 8) && w825.S2.reg .r8 == some (.reg .rdx) && w825.S2.reg .r13 == some (.bin .sub .W64 (.reg .r13) (.load 0 48
    8)) && w825.S2.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.load 0 48 8)) && loadSym w825.S2.mem 0 8 8 ==
    .retAddr && writesWithin w825.S2 [(0, 8, 16)] && w825.S2.regions == [2464]) = true := by
  decide +kernel

theorem w838_ok0 : (keeps w838.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15]
    && w838.S0.reg .rsp == some (.ptr 0 16) && w838.S0.reg .r12 == some (.bin .add .W64 (.lit 40) (.reg .r12)) &&
    w838.S0.mem == [] && w838.S0.regions == [2464]) = true := by
  decide +kernel

theorem w838_ok1 : (keeps w838.S1 [.rax, .rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] && w838.S1.reg .rcx ==
    some (.load 0 424 8) && w838.S1.reg .rdx == some (.load 0 432 8) && w838.S1.reg .rsi == some (.bin .add .W64
    (.load 0 96 8) (.lit 1)) && w838.S1.reg .rsp == some (.ptr 0 16) && w838.S1.reg .r12 == some (.bin .add .W64 (.lit
    40) (.reg .r12)) && w838.S1.reg .r14 == some (.load 0 416 8) && w838.S1.mem == [] && w838.S1.regions == [2464]) =
    true := by
  decide +kernel

theorem w838_ok2 : (keeps w838.S2 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] && w838.S2.reg .rax == some
    (.bin .add .W64 (.lit 1176) (.bin .add .W64 (.ptr 0 16) (.bin .add .W64 (.lit 88) (.load 0 176 8)))) &&
    w838.S2.reg .rcx == some (.bin .add .W64 (.lit 88) (.load 0 176 8)) && w838.S2.reg .rdx == some (.load 0 432 8) &&
    w838.S2.reg .rsi == some (.bin .add .W64 (.load 0 96 8) (.lit 1)) && w838.S2.reg .rsp == some (.ptr 0 16) &&
    w838.S2.reg .r12 == some (.bin .add .W64 (.lit 40) (.reg .r12)) && w838.S2.reg .r14 == some (.load 0 416 8) &&
    loadSym w838.S2.mem 0 176 8 == .bin .add .W64 (.lit 88) (.load 0 176 8) && loadSym w838.S2.mem 0 168 8 == .bin
    .add .W64 (.load 0 168 8) (.lit 1) && writesWithin w838.S2 [(0, 168, 184)] && w838.S2.regions == [2464]) = true :=
    by
  decide +kernel

theorem w838_ok3_0 : (keeps w838.S3 [.rbx, .rbp, .r10, .r11, .r13, .r15] && w838.S3.reg .rax == some (.bin .add .W64
    (.lit 1176) (.bin .add .W64 (.ptr 0 16) (.bin .add .W64 (.lit 88) (.load 0 176 8)))) && w838.S3.reg .rcx == some
    (.load 0 392 8) && w838.S3.reg .rdx == some (.lit 6) && w838.S3.reg .rsi == some (.load 0 40 8) && w838.S3.reg
    .rdi == some (.ptr 0 480) && w838.S3.reg .rsp == some (.ptr 0 8) && w838.S3.reg .r8 == some (.load 0 416 8) &&
    w838.S3.reg .r9 == some (.ptr 0 1552) && w838.S3.reg .r12 == some (.bin .add .W64 (.lit 40) (.reg .r12)) &&
    w838.S3.reg .r14 == some (.load 0 416 8) && loadSym w838.S3.mem 0 8 8 == .retAddr) = true := by
  decide +kernel

theorem w838_ok3_1 : (loadSym w838.S3.mem 0 176 8 == .bin .add .W64 (.lit 88) (.load 0 176 8) && loadSym w838.S3.mem 0
    168 8 == .bin .add .W64 (.load 0 168 8) (.lit 1) && writesWithin w838.S3 [(0, 8, 16), (0, 168, 184)] &&
    w838.S3.regions == [2464]) = true := by
  decide +kernel

theorem w838_ok4_0 : (keeps w838.S4 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] && w838.S4.reg .rax == some (.bin
    .add .W64 (.lit 1176) (.bin .add .W64 (.ptr 0 16) (.bin .add .W64 (.lit 88) (.load 0 176 8)))) && w838.S4.reg .rcx
    == some (.bin .add .W64 (.lit 88) (.load 0 176 8)) && w838.S4.reg .rdx == some (.load 0 432 8) && w838.S4.reg .rsi
    == some (.bin .add .W64 (.load 0 96 8) (.lit 1)) && w838.S4.reg .rdi == some (.load 0 384 8) && w838.S4.reg .rsp
    == some (.ptr 0 8) && w838.S4.reg .r12 == some (.bin .add .W64 (.lit 40) (.reg .r12)) && w838.S4.reg .r14 == some
    (.load 0 416 8) && loadSym w838.S4.mem 0 8 8 == .retAddr && loadSym w838.S4.mem 0 176 8 == .bin .add .W64 (.lit
    88) (.load 0 176 8) && loadSym w838.S4.mem 0 168 8 == .bin .add .W64 (.load 0 168 8) (.lit 1)) = true := by
  decide +kernel

theorem w838_ok4_1 : (writesWithin w838.S4 [(0, 8, 16), (0, 168, 184)] && w838.S4.regions == [2464]) = true := by
  decide +kernel

theorem w838_ok5 : (keeps w838.S5 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w838.S5.reg .rdi == some (.load 0 64 8) && w838.S5.reg .rsp == some (.ptr 0 8) && w838.S5.reg .r12 == some (.bin
    .add .W64 (.lit 40) (.reg .r12)) && loadSym w838.S5.mem 0 8 8 == .retAddr && writesWithin w838.S5 [(0, 8, 16)] &&
    w838.S5.regions == [2464]) = true := by
  decide +kernel

theorem w846_ok0 : (keeps w846.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15]
    && w846.S0.reg .rsp == some (.ptr 0 16) && w846.S0.reg .r12 == some (.bin .add .W64 (.lit 40) (.reg .r12)) &&
    w846.S0.mem == [] && w846.S0.regions == [2464]) = true := by
  decide +kernel

theorem w846_ok1 : (keeps w846.S1 [.rax, .rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] && w846.S1.reg .rcx ==
    some (.load 0 424 8) && w846.S1.reg .rdx == some (.load 0 432 8) && w846.S1.reg .rsi == some (.bin .add .W64
    (.load 0 96 8) (.lit 1)) && w846.S1.reg .rsp == some (.ptr 0 16) && w846.S1.reg .r12 == some (.bin .add .W64 (.lit
    40) (.reg .r12)) && w846.S1.reg .r14 == some (.load 0 416 8) && w846.S1.mem == [] && w846.S1.regions == [2464]) =
    true := by
  decide +kernel

theorem w846_ok2 : (keeps w846.S2 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] && w846.S2.reg .rax == some
    (.bin .add .W64 (.lit 1176) (.bin .add .W64 (.ptr 0 16) (.bin .add .W64 (.lit 88) (.load 0 176 8)))) &&
    w846.S2.reg .rcx == some (.bin .add .W64 (.lit 88) (.load 0 176 8)) && w846.S2.reg .rdx == some (.load 0 432 8) &&
    w846.S2.reg .rsi == some (.bin .add .W64 (.load 0 96 8) (.lit 1)) && w846.S2.reg .rsp == some (.ptr 0 16) &&
    w846.S2.reg .r12 == some (.bin .add .W64 (.lit 40) (.reg .r12)) && w846.S2.reg .r14 == some (.load 0 416 8) &&
    loadSym w846.S2.mem 0 176 8 == .bin .add .W64 (.lit 88) (.load 0 176 8) && loadSym w846.S2.mem 0 168 8 == .bin
    .add .W64 (.load 0 168 8) (.lit 1) && writesWithin w846.S2 [(0, 168, 184)] && w846.S2.regions == [2464]) = true :=
    by
  decide +kernel

theorem w846_ok3_0 : (keeps w846.S3 [.rbx, .rbp, .r10, .r11, .r13, .r15] && w846.S3.reg .rax == some (.bin .add .W64
    (.lit 1176) (.bin .add .W64 (.ptr 0 16) (.bin .add .W64 (.lit 88) (.load 0 176 8)))) && w846.S3.reg .rcx == some
    (.load 0 392 8) && w846.S3.reg .rdx == some (.lit 6) && w846.S3.reg .rsi == some (.load 0 40 8) && w846.S3.reg
    .rdi == some (.ptr 0 480) && w846.S3.reg .rsp == some (.ptr 0 8) && w846.S3.reg .r8 == some (.load 0 416 8) &&
    w846.S3.reg .r9 == some (.ptr 0 1552) && w846.S3.reg .r12 == some (.bin .add .W64 (.lit 40) (.reg .r12)) &&
    w846.S3.reg .r14 == some (.load 0 416 8) && loadSym w846.S3.mem 0 8 8 == .retAddr) = true := by
  decide +kernel

theorem w846_ok3_1 : (loadSym w846.S3.mem 0 176 8 == .bin .add .W64 (.lit 88) (.load 0 176 8) && loadSym w846.S3.mem 0
    168 8 == .bin .add .W64 (.load 0 168 8) (.lit 1) && writesWithin w846.S3 [(0, 8, 16), (0, 168, 184)] &&
    w846.S3.regions == [2464]) = true := by
  decide +kernel

theorem w846_ok4_0 : (keeps w846.S4 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] && w846.S4.reg .rax == some (.bin
    .add .W64 (.lit 1176) (.bin .add .W64 (.ptr 0 16) (.bin .add .W64 (.lit 88) (.load 0 176 8)))) && w846.S4.reg .rcx
    == some (.bin .add .W64 (.lit 88) (.load 0 176 8)) && w846.S4.reg .rdx == some (.load 0 432 8) && w846.S4.reg .rsi
    == some (.bin .add .W64 (.load 0 96 8) (.lit 1)) && w846.S4.reg .rdi == some (.load 0 384 8) && w846.S4.reg .rsp
    == some (.ptr 0 8) && w846.S4.reg .r12 == some (.bin .add .W64 (.lit 40) (.reg .r12)) && w846.S4.reg .r14 == some
    (.load 0 416 8) && loadSym w846.S4.mem 0 8 8 == .retAddr && loadSym w846.S4.mem 0 176 8 == .bin .add .W64 (.lit
    88) (.load 0 176 8) && loadSym w846.S4.mem 0 168 8 == .bin .add .W64 (.load 0 168 8) (.lit 1)) = true := by
  decide +kernel

theorem w846_ok4_1 : (writesWithin w846.S4 [(0, 8, 16), (0, 168, 184)] && w846.S4.regions == [2464]) = true := by
  decide +kernel

theorem w846_ok5 : (keeps w846.S5 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w846.S5.reg .rdi == some (.load 0 64 8) && w846.S5.reg .rsp == some (.ptr 0 8) && w846.S5.reg .r12 == some (.bin
    .add .W64 (.lit 40) (.reg .r12)) && loadSym w846.S5.mem 0 8 8 == .retAddr && writesWithin w846.S5 [(0, 8, 16)] &&
    w846.S5.regions == [2464]) = true := by
  decide +kernel

theorem w855_ok0 : (keeps w855.S0 [.rax, .rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w855.S0.reg .rcx
    == some (.load 0 424 8) && w855.S0.reg .rdx == some (.load 0 432 8) && w855.S0.reg .rsi == some (.bin .add .W64
    (.load 0 96 8) (.lit 1)) && w855.S0.reg .rsp == some (.ptr 0 16) && w855.S0.reg .r14 == some (.load 0 416 8) &&
    w855.S0.mem == [] && w855.S0.regions == [2464]) = true := by
  decide +kernel

theorem w855_ok1 : (keeps w855.S1 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w855.S1.reg .rax ==
    some (.bin .add .W64 (.lit 1176) (.bin .add .W64 (.ptr 0 16) (.bin .add .W64 (.lit 88) (.load 0 176 8)))) &&
    w855.S1.reg .rcx == some (.bin .add .W64 (.lit 88) (.load 0 176 8)) && w855.S1.reg .rdx == some (.load 0 432 8) &&
    w855.S1.reg .rsi == some (.bin .add .W64 (.load 0 96 8) (.lit 1)) && w855.S1.reg .rsp == some (.ptr 0 16) &&
    w855.S1.reg .r14 == some (.load 0 416 8) && loadSym w855.S1.mem 0 176 8 == .bin .add .W64 (.lit 88) (.load 0 176
    8) && loadSym w855.S1.mem 0 168 8 == .bin .add .W64 (.load 0 168 8) (.lit 1) && writesWithin w855.S1 [(0, 168,
    184)] && w855.S1.regions == [2464]) = true := by
  decide +kernel

theorem w855_ok2_0 : (keeps w855.S2 [.rbx, .rbp, .r10, .r11, .r12, .r13, .r15] && w855.S2.reg .rax == some (.bin .add
    .W64 (.lit 1176) (.bin .add .W64 (.ptr 0 16) (.bin .add .W64 (.lit 88) (.load 0 176 8)))) && w855.S2.reg .rcx ==
    some (.load 0 392 8) && w855.S2.reg .rdx == some (.lit 6) && w855.S2.reg .rsi == some (.load 0 40 8) &&
    w855.S2.reg .rdi == some (.ptr 0 480) && w855.S2.reg .rsp == some (.ptr 0 8) && w855.S2.reg .r8 == some (.load 0
    416 8) && w855.S2.reg .r9 == some (.ptr 0 1552) && w855.S2.reg .r14 == some (.load 0 416 8) && loadSym w855.S2.mem
    0 8 8 == .retAddr && loadSym w855.S2.mem 0 176 8 == .bin .add .W64 (.lit 88) (.load 0 176 8)) = true := by
  decide +kernel

theorem w855_ok2_1 : (loadSym w855.S2.mem 0 168 8 == .bin .add .W64 (.load 0 168 8) (.lit 1) && writesWithin w855.S2
    [(0, 8, 16), (0, 168, 184)] && w855.S2.regions == [2464]) = true := by
  decide +kernel

theorem w855_ok3_0 : (keeps w855.S3 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w855.S3.reg .rax == some
    (.bin .add .W64 (.lit 1176) (.bin .add .W64 (.ptr 0 16) (.bin .add .W64 (.lit 88) (.load 0 176 8)))) &&
    w855.S3.reg .rcx == some (.bin .add .W64 (.lit 88) (.load 0 176 8)) && w855.S3.reg .rdx == some (.load 0 432 8) &&
    w855.S3.reg .rsi == some (.bin .add .W64 (.load 0 96 8) (.lit 1)) && w855.S3.reg .rdi == some (.load 0 384 8) &&
    w855.S3.reg .rsp == some (.ptr 0 8) && w855.S3.reg .r14 == some (.load 0 416 8) && loadSym w855.S3.mem 0 8 8 ==
    .retAddr && loadSym w855.S3.mem 0 176 8 == .bin .add .W64 (.lit 88) (.load 0 176 8) && loadSym w855.S3.mem 0 168 8
    == .bin .add .W64 (.load 0 168 8) (.lit 1) && writesWithin w855.S3 [(0, 8, 16), (0, 168, 184)]) = true := by
  decide +kernel

theorem w855_ok3_1 : (w855.S3.regions == [2464]) = true := by
  decide +kernel

theorem w878_ok0 : (csOk w878.S0 && keeps w878.S0 [.rax, .r10, .r11] && w878.S0.reg .rcx == some (.load 0 392 8) &&
    w878.S0.reg .rdx == some (.lit 6) && w878.S0.reg .rsi == some (.load 0 40 8) && w878.S0.reg .rdi == some (.ptr 0
    480) && w878.S0.reg .rsp == some (.ptr 0 8) && w878.S0.reg .r8 == some (.reg .r14) && w878.S0.reg .r9 == some
    (.ptr 0 1552) && loadSym w878.S0.mem 0 8 8 == .retAddr && writesWithin w878.S0 [(0, 8, 16)] && w878.S0.regions ==
    [2464]) = true := by
  decide +kernel

end

end X86.Pilot.Prove2WalksF2
