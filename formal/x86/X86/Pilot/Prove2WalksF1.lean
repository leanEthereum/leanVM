module

public import X86.Spec.Kit
public import X86.Code.F.Prove_2
public meta import X86.Code.F.Prove_2
public meta import X86.Sym

/-!
# `StableProver::prove`: walks from directive 707 to 799

From `scripts/walkgen.py Prove_2` (its walks starting at 707 to 799, the cuts of the whole function), each long
check split by leaf state (`wI_okK`: the facts of leaf `K`, `wI_okK_J` its parts). Region 0 is the stack: 2464 bytes
up to the return address's end, the body's RSP at 16.
-/

namespace X86.Pilot.Prove2WalksF1

open X86.Sym X86.Code.F.Prove_2

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w707` from directive 707, `.LProve_2_88:`; regions 1 at `.reg .rax`, 2 at `.bin .add .W64 (.ptr 0 560)
(.bin .shl .W64 (.load 0 168 8) (.lit 4))`. -/
def S707 : SState := (((init [2464, 72, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rax) 1 0).withAlias
    (.bin .add .W64 (.ptr 0 560) (.bin .shl .W64 (.load 0 168 8) (.lit 4))) 2 0
/-- Walk `w730` from directive 730, `.LProve_2_90:`; regions 1 at `.bin .add .W64 (.reg .rcx) (.bin .shl .W64
(.bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.reg .rsi) (.lit 4))) (.lit 4))`, 2 at `.bin .add .W64 (.load 0
440 8) (.bin .mul .W64 (.reg .rsi) (.lit 8))`, 3 at `.load 0 104 8`. -/
def S730 : SState := ((((init [2464, 72, 8, 88] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg
    .rcx) (.bin .shl .W64 (.bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.reg .rsi) (.lit 4))) (.lit 4))) 1 0).withAlias
    (.bin .add .W64 (.load 0 440 8) (.bin .mul .W64 (.reg .rsi) (.lit 8))) 2 0).withAlias (.load 0 104 8) 3 0
/-- Walk `w757` from directive 757, `.LProve_2_94:`; regions 1 at `.reg .rbp` -8. -/
def S757 : SState := ((init [2464, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rbp) 1 8
/-- Walk `w766` from directive 766, `movq %rax, %rbx`; regions 1 at `.load 0 104 8`. -/
def S766 : SState := ((init [2464, 88] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.load 0 104 8) 1 0
/-- Walk `w785` from directive 785, `movq 56(%rsp), %rax`; regions 1 at `.bin .add .W64 (.bin .mul .W64 (.load 0
72 8) (.lit 8)) (.label ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.8")`. -/
def S785 : SState := ((init [2464, 8] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.bin .mul .W64
    (.load 0 72 8) (.lit 8)) (.label ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.8" )) 1 0
/-- Walk `w796` from directive 796, `movq 24(%rsp), %rcx`; regions 1 at `.bin .add .W64 (.load 0 40 8) (.reg
.r14)`. -/
def S796 : SState := ((init [2464, 64] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.load 0 40 8)
    (.reg .r14)) 1 0

sym_walk w707 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 707 S707

sym_walk w730 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 730 S730

sym_walk w757 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 757 S757

sym_walk w766 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 766 S766

sym_walk w785 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 785 S785

sym_walk w796 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 796 S796

theorem w707_ok0 : (csOk w707.S0 && keeps w707.S0 [.rsi, .rdi, .r8, .r9, .r10, .r11] && w707.S0.reg .rax == some (.bin
    .add .W64 (.lit 1176) (.bin .add .W64 (.ptr 0 16) (.bin .add .W64 (.lit 88) (.load 0 176 8)))) && w707.S0.reg .rcx
    == some (.bin .add .W64 (.lit 88) (.load 0 176 8)) && w707.S0.reg .rdx == some (.ite (.cmp .ult .W64 (.load 1 64
    8) (.load 1 16 8)) (.load 1 64 8) (.load 1 16 8)) && w707.S0.reg .rsp == some (.ptr 0 16) && loadSym w707.S0.mem 0
    176 8 == .bin .add .W64 (.lit 88) (.load 0 176 8) && loadSym w707.S0.mem 0 168 8 == .bin .add .W64 (.load 0 168 8)
    (.lit 1) && loadSym w707.S0.mem 0 104 8 == .reg .rax && writesWithin w707.S0 [(0, 104, 112), (0, 168, 184)] &&
    w707.S0.regions == [2464, 72, 16]) = true := by
  decide +kernel

theorem w707_ok1_0 : (csOk w707.S1 && keeps w707.S1 [.r10, .r11] && w707.S1.reg .rax == some (.bin .add .W64 (.lit
    1176) (.bin .add .W64 (.ptr 0 16) (.bin .add .W64 (.lit 88) (.load 0 176 8)))) && w707.S1.reg .rcx == some (.load
    0 392 8) && w707.S1.reg .rdx == some (.lit 6) && w707.S1.reg .rsi == some (.load 0 40 8) && w707.S1.reg .rdi ==
    some (.ptr 0 480) && w707.S1.reg .rsp == some (.ptr 0 8) && w707.S1.reg .r8 == some (.reg .r14) && w707.S1.reg .r9
    == some (.ptr 0 1552) && loadSym w707.S1.mem 0 8 8 == .retAddr && loadSym w707.S1.mem 0 176 8 == .bin .add .W64
    (.lit 88) (.load 0 176 8)) = true := by
  decide +kernel

theorem w707_ok1_1 : (loadSym w707.S1.mem 0 168 8 == .bin .add .W64 (.load 0 168 8) (.lit 1) && loadSym w707.S1.mem 0
    104 8 == .reg .rax && writesWithin w707.S1 [(0, 8, 16), (0, 104, 112), (0, 168, 184)] && w707.S1.regions == [2464,
    72, 16]) = true := by
  decide +kernel

theorem w707_ok2_0 : (csOk w707.S2 && keeps w707.S2 [.rsi, .r8, .r9, .r10, .r11] && w707.S2.reg .rax == some (.bin
    .add .W64 (.lit 1176) (.bin .add .W64 (.ptr 0 16) (.bin .add .W64 (.lit 88) (.load 0 176 8)))) && w707.S2.reg .rcx
    == some (.bin .add .W64 (.lit 88) (.load 0 176 8)) && w707.S2.reg .rdx == some (.ite (.cmp .ult .W64 (.load 1 64
    8) (.load 1 16 8)) (.load 1 64 8) (.load 1 16 8)) && w707.S2.reg .rdi == some (.load 0 384 8) && w707.S2.reg .rsp
    == some (.ptr 0 8) && loadSym w707.S2.mem 0 8 8 == .retAddr && loadSym w707.S2.mem 0 176 8 == .bin .add .W64 (.lit
    88) (.load 0 176 8) && loadSym w707.S2.mem 0 168 8 == .bin .add .W64 (.load 0 168 8) (.lit 1) && loadSym
    w707.S2.mem 0 104 8 == .reg .rax && writesWithin w707.S2 [(0, 8, 16), (0, 104, 112), (0, 168, 184)]) = true := by
  decide +kernel

theorem w707_ok2_1 : (w707.S2.regions == [2464, 72, 16]) = true := by
  decide +kernel

theorem w707_ok3_0 : (csOk w707.S3 && keeps w707.S3 [.rdi, .r8, .r9, .r10, .r11] && w707.S3.reg .rax == some (.load 1
    8 8) && w707.S3.reg .rcx == some (.load 1 56 8) && w707.S3.reg .rdx == some (.ite (.cmp .ult .W64 (.load 1 64 8)
    (.load 1 16 8)) (.load 1 64 8) (.load 1 16 8)) && w707.S3.reg .rsi == some (.lit 0) && w707.S3.reg .rsp == some
    (.ptr 0 16) && loadSym w707.S3.mem 0 424 8 == .load 1 56 8 && loadSym w707.S3.mem 0 432 8 == .ite (.cmp .ult .W64
    (.load 1 64 8) (.load 1 16 8)) (.load 1 64 8) (.load 1 16 8) && loadSym w707.S3.mem 0 440 8 == .load 1 8 8 &&
    loadSym w707.S3.mem 0 80 8 == .load 2 8 8 && loadSym w707.S3.mem 0 88 8 == .load 2 0 8) = true := by
  decide +kernel

theorem w707_ok3_1 : (loadSym w707.S3.mem 0 104 8 == .reg .rax && writesWithin w707.S3 [(0, 80, 96), (0, 104, 112),
    (0, 424, 448)] && w707.S3.regions == [2464, 72, 16]) = true := by
  decide +kernel

theorem w730_ok0 : (csOk w730.S0 && keeps w730.S0 [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11] && w730.S0.reg .rsi == some
    (.bin .add .W64 (.reg .rsi) (.lit 1)) && w730.S0.reg .rdi == some (.bin .shl .W64 (.bin .add .W64 (.reg .rsi)
    (.bin .mul .W64 (.reg .rsi) (.lit 4))) (.lit 4)) && w730.S0.reg .rsp == some (.ptr 0 16) && w730.S0.mem == [] &&
    w730.S0.regions == [2464, 72, 8, 88]) = true := by
  decide +kernel

theorem w730_ok1 : (csOk w730.S1 && keeps w730.S1 [.rdx, .r8, .r9, .r10, .r11] && w730.S1.reg .rax == some (.bin .add
    .W64 (.lit 1176) (.bin .add .W64 (.ptr 0 16) (.bin .add .W64 (.lit 88) (.load 0 176 8)))) && w730.S1.reg .rcx ==
    some (.bin .add .W64 (.lit 88) (.load 0 176 8)) && w730.S1.reg .rsi == some (.bin .add .W64 (.reg .rsi) (.lit 1))
    && w730.S1.reg .rdi == some (.bin .shl .W64 (.bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.reg .rsi) (.lit 4)))
    (.lit 4)) && w730.S1.reg .rsp == some (.ptr 0 16) && loadSym w730.S1.mem 0 176 8 == .bin .add .W64 (.lit 88)
    (.load 0 176 8) && loadSym w730.S1.mem 0 168 8 == .bin .add .W64 (.load 0 168 8) (.lit 1) && writesWithin w730.S1
    [(0, 168, 184)] && w730.S1.regions == [2464, 72, 8, 88]) = true := by
  decide +kernel

theorem w730_ok2_0 : (csOk w730.S2 && keeps w730.S2 [.r10, .r11] && w730.S2.reg .rax == some (.bin .add .W64 (.lit
    1176) (.bin .add .W64 (.ptr 0 16) (.bin .add .W64 (.lit 88) (.load 0 176 8)))) && w730.S2.reg .rcx == some (.load
    0 392 8) && w730.S2.reg .rdx == some (.lit 6) && w730.S2.reg .rsi == some (.load 0 40 8) && w730.S2.reg .rdi ==
    some (.ptr 0 480) && w730.S2.reg .rsp == some (.ptr 0 8) && w730.S2.reg .r8 == some (.reg .r14) && w730.S2.reg .r9
    == some (.ptr 0 1552) && loadSym w730.S2.mem 0 8 8 == .retAddr && loadSym w730.S2.mem 0 176 8 == .bin .add .W64
    (.lit 88) (.load 0 176 8)) = true := by
  decide +kernel

theorem w730_ok2_1 : (loadSym w730.S2.mem 0 168 8 == .bin .add .W64 (.load 0 168 8) (.lit 1) && writesWithin w730.S2
    [(0, 8, 16), (0, 168, 184)] && w730.S2.regions == [2464, 72, 8, 88]) = true := by
  decide +kernel

theorem w730_ok3 : (csOk w730.S3 && keeps w730.S3 [.rdx, .r8, .r9, .r10, .r11] && w730.S3.reg .rax == some (.bin .add
    .W64 (.lit 1176) (.bin .add .W64 (.ptr 0 16) (.bin .add .W64 (.lit 88) (.load 0 176 8)))) && w730.S3.reg .rcx ==
    some (.bin .add .W64 (.lit 88) (.load 0 176 8)) && w730.S3.reg .rsi == some (.bin .add .W64 (.reg .rsi) (.lit 1))
    && w730.S3.reg .rdi == some (.load 0 384 8) && w730.S3.reg .rsp == some (.ptr 0 8) && loadSym w730.S3.mem 0 8 8 ==
    .retAddr && loadSym w730.S3.mem 0 176 8 == .bin .add .W64 (.lit 88) (.load 0 176 8) && loadSym w730.S3.mem 0 168 8
    == .bin .add .W64 (.load 0 168 8) (.lit 1) && writesWithin w730.S3 [(0, 8, 16), (0, 168, 184)] && w730.S3.regions
    == [2464, 72, 8, 88]) = true := by
  decide +kernel

theorem w730_ok4 : (keeps w730.S4 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w730.S4.reg .rdi == some (.bin .add .W64 (.reg .rcx) (.bin .shl .W64 (.bin .add .W64 (.reg .rsi) (.bin .mul .W64
    (.reg .rsi) (.lit 4))) (.lit 4))) && w730.S4.reg .rbp == some (.load 1 64 8) && w730.S4.reg .rsp == some (.ptr 0
    16) && w730.S4.mem == [] && w730.S4.regions == [2464, 72, 8, 88]) = true := by
  decide +kernel

theorem w730_ok5_0 : (keeps w730.S5 [.r10, .r11, .r12, .r13] && w730.S5.reg .rax == some (.load 3 80 8) && w730.S5.reg
    .rbx == some (.load 0 88 8) && w730.S5.reg .rcx == some (.load 3 40 8) && w730.S5.reg .rdx == some (.load 2 0 8)
    && w730.S5.reg .rsi == some (.bin .add .W64 (.reg .rcx) (.bin .shl .W64 (.bin .add .W64 (.reg .rsi) (.bin .mul
    .W64 (.reg .rsi) (.lit 4))) (.lit 4))) && w730.S5.reg .rdi == some (.ptr 0 208) && w730.S5.reg .rbp == some (.load
    1 64 8) && w730.S5.reg .rsp == some (.ptr 0 8) && w730.S5.reg .r8 == some (.load 3 48 8) && w730.S5.reg .r9 ==
    some (.load 3 72 8) && w730.S5.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.load 1 64 8))) = true := by
  decide +kernel

theorem w730_ok5_1 : (w730.S5.reg .r15 == some (.load 0 80 8) && loadSym w730.S5.mem 0 8 8 == .retAddr && loadSym
    w730.S5.mem 0 24 8 == .lit 0 && loadSym w730.S5.mem 0 16 8 == .load 3 80 8 && loadSym w730.S5.mem 0 72 8 == .load
    1 8 8 && loadSym w730.S5.mem 0 48 8 == .bin .add .W64 (.reg .rcx) (.bin .shl .W64 (.bin .add .W64 (.reg .rsi)
    (.bin .mul .W64 (.reg .rsi) (.lit 4))) (.lit 4)) && loadSym w730.S5.mem 0 32 8 == .load 2 0 8 && loadSym
    w730.S5.mem 0 96 8 == .reg .rsi && writesWithin w730.S5 [(0, 8, 40), (0, 48, 56), (0, 72, 80), (0, 96, 104)] &&
    w730.S5.regions == [2464, 72, 8, 88]) = true := by
  decide +kernel

theorem w730_ok6_0 : (keeps w730.S6 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w730.S6.reg .rax == some (.load 1 8 8)
    && w730.S6.reg .rbx == some (.load 0 88 8) && w730.S6.reg .rdi == some (.bin .add .W64 (.reg .rcx) (.bin .shl .W64
    (.bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.reg .rsi) (.lit 4))) (.lit 4))) && w730.S6.reg .rbp == some (.bin
    .add .W64 (.load 0 408 8) (.bin .shl .W64 (.load 1 64 8) (.lit 4))) && w730.S6.reg .rsp == some (.ptr 0 16) &&
    w730.S6.reg .r12 == some (.lit 0) && w730.S6.reg .r13 == some (.un .not .W64 (.bin .shr .W64 (.load 2 0 8) (.load
    1 64 8))) && w730.S6.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.load 1 64 8)) && w730.S6.reg .r15 == some
    (.load 0 80 8) && loadSym w730.S6.mem 0 72 8 == .load 1 8 8 && loadSym w730.S6.mem 0 48 8 == .bin .add .W64 (.reg
    .rcx) (.bin .shl .W64 (.bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.reg .rsi) (.lit 4))) (.lit 4))) = true := by
  decide +kernel

theorem w730_ok6_1 : (loadSym w730.S6.mem 0 32 8 == .load 2 0 8 && loadSym w730.S6.mem 0 96 8 == .reg .rsi &&
    writesWithin w730.S6 [(0, 32, 40), (0, 48, 56), (0, 72, 80), (0, 96, 104)] && w730.S6.regions == [2464, 72, 8,
    88]) = true := by
  decide +kernel

theorem w757_ok0 : (csOk w757.S0 && keeps w757.S0 [.rax, .r8, .r9, .r10, .r11] && w757.S0.reg .rcx == some (.load 1 8
    8) && w757.S0.reg .rdx == some (.bin .xor .W64 (.bin .and .W32 (.bin .shr .W64 (.reg .r13) (.reg .r12)) (.lit 1))
    (.load 1 0 8)) && w757.S0.reg .rsi == some (.reg .r15) && w757.S0.reg .rdi == some (.reg .rbx) && w757.S0.reg .rsp
    == some (.ptr 0 8) && loadSym w757.S0.mem 0 8 8 == .retAddr && writesWithin w757.S0 [(0, 8, 16)] &&
    w757.S0.regions == [2464, 16]) = true := by
  decide +kernel

theorem w766_ok0 : (keeps w766.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14] && w766.S0.reg .rbx
    == some (.reg .rax) && w766.S0.reg .rbp == some (.bin .add .W64 (.lit 16) (.reg .rbp)) && w766.S0.reg .rsp == some
    (.ptr 0 16) && w766.S0.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) && w766.S0.reg .r15 == some (.reg
    .rdx) && w766.S0.mem == [] && w766.S0.regions == [2464, 88]) = true := by
  decide +kernel

theorem w766_ok1_0 : (keeps w766.S1 [.r10, .r11, .r13, .r14] && w766.S1.reg .rax == some (.load 1 80 8) && w766.S1.reg
    .rbx == some (.reg .rax) && w766.S1.reg .rcx == some (.load 1 40 8) && w766.S1.reg .rdx == some (.load 0 32 8) &&
    w766.S1.reg .rsi == some (.load 0 48 8) && w766.S1.reg .rdi == some (.ptr 0 208) && w766.S1.reg .rbp == some (.bin
    .add .W64 (.lit 16) (.reg .rbp)) && w766.S1.reg .rsp == some (.ptr 0 8) && w766.S1.reg .r8 == some (.load 1 48 8)
    && w766.S1.reg .r9 == some (.load 1 72 8) && w766.S1.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1))) =
    true := by
  decide +kernel

theorem w766_ok1_1 : (w766.S1.reg .r15 == some (.reg .rdx) && loadSym w766.S1.mem 0 8 8 == .retAddr && loadSym
    w766.S1.mem 0 24 8 == .lit 0 && loadSym w766.S1.mem 0 16 8 == .load 1 80 8 && writesWithin w766.S1 [(0, 8, 32)] &&
    w766.S1.regions == [2464, 88]) = true := by
  decide +kernel

theorem w785_ok0 : (csOk w785.S0 && keeps w785.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w785.S0.reg .rax
    == some (.load 0 72 8) && w785.S0.reg .rsp == some (.ptr 0 16) && w785.S0.mem == [] && w785.S0.regions == [2464,
    8]) = true := by
  decide +kernel

theorem w785_ok1 : (keeps w785.S1 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w785.S1.reg .rax == some
    (.load 1 0 8) && w785.S1.reg .rcx == some (.load 0 264 8) && w785.S1.reg .rdx == some (.load 0 256 8) &&
    w785.S1.reg .rsi == some (.reg .r15) && w785.S1.reg .rdi == some (.reg .rbx) && w785.S1.reg .rsp == some (.ptr 0
    8) && w785.S1.reg .r14 == some (.bin .mul .W64 (.load 0 72 8) (.lit 88)) && loadSym w785.S1.mem 0 8 8 == .retAddr
    && loadSym w785.S1.mem 0 48 8 == .load 1 0 8 && writesWithin w785.S1 [(0, 8, 16), (0, 48, 56)] && w785.S1.regions
    == [2464, 8]) = true := by
  decide +kernel

theorem w796_ok0_0 : (keeps w796.S0 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w796.S0.reg .rax ==
    some (.load 0 224 8) && w796.S0.reg .rcx == some (.load 0 424 8) && w796.S0.reg .rdx == some (.load 0 432 8) &&
    w796.S0.reg .rsi == some (.bin .add .W64 (.load 0 96 8) (.lit 1)) && w796.S0.reg .rsp == some (.ptr 0 16) &&
    w796.S0.reg .r14 == some (.load 0 416 8) && loadSym w796.S0.mem 0 64 8 == .load 0 216 8 && loadSym w796.S0.mem 0
    56 8 == .load 0 208 8 && loadSym w796.S0.mem 1 56 8 == .bin .xor .W64 (.load 1 56 8) (.reg .rdx) && loadSym
    w796.S0.mem 0 32 8 == .reg .r14 && loadSym w796.S0.mem 1 48 8 == .bin .xor .W64 (.load 1 48 8) (.reg .rax)) = true
    := by
  decide +kernel

theorem w796_ok0_1 : (writesWithin w796.S0 [(0, 32, 40), (0, 56, 72), (1, 48, 64)] && w796.S0.regions == [2464, 64]) =
    true := by
  decide +kernel

theorem w796_ok1_0 : (keeps w796.S1 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w796.S1.reg .rax ==
    some (.bin .add .W64 (.lit 1176) (.bin .add .W64 (.ptr 0 16) (.bin .add .W64 (.lit 88) (.load 0 176 8)))) &&
    w796.S1.reg .rcx == some (.bin .add .W64 (.lit 88) (.load 0 176 8)) && w796.S1.reg .rdx == some (.load 0 432 8) &&
    w796.S1.reg .rsi == some (.bin .add .W64 (.load 0 96 8) (.lit 1)) && w796.S1.reg .rsp == some (.ptr 0 16) &&
    w796.S1.reg .r14 == some (.load 0 416 8) && loadSym w796.S1.mem 0 176 8 == .bin .add .W64 (.lit 88) (.load 0 176
    8) && loadSym w796.S1.mem 0 168 8 == .bin .add .W64 (.load 0 168 8) (.lit 1) && loadSym w796.S1.mem 0 64 8 ==
    .load 0 216 8 && loadSym w796.S1.mem 0 56 8 == .load 0 208 8 && loadSym w796.S1.mem 1 56 8 == .bin .xor .W64
    (.load 1 56 8) (.reg .rdx)) = true := by
  decide +kernel

theorem w796_ok1_1 : (loadSym w796.S1.mem 0 32 8 == .reg .r14 && loadSym w796.S1.mem 1 48 8 == .bin .xor .W64 (.load 1
    48 8) (.reg .rax) && writesWithin w796.S1 [(0, 32, 40), (0, 56, 72), (0, 168, 184), (1, 48, 64)] &&
    w796.S1.regions == [2464, 64]) = true := by
  decide +kernel

theorem w796_ok2_0 : (keeps w796.S2 [.rbx, .rbp, .r10, .r11, .r12, .r13, .r15] && w796.S2.reg .rax == some (.bin .add
    .W64 (.lit 1176) (.bin .add .W64 (.ptr 0 16) (.bin .add .W64 (.lit 88) (.load 0 176 8)))) && w796.S2.reg .rcx ==
    some (.load 0 392 8) && w796.S2.reg .rdx == some (.lit 6) && w796.S2.reg .rsi == some (.load 0 40 8) &&
    w796.S2.reg .rdi == some (.ptr 0 480) && w796.S2.reg .rsp == some (.ptr 0 8) && w796.S2.reg .r8 == some (.load 0
    416 8) && w796.S2.reg .r9 == some (.ptr 0 1552) && w796.S2.reg .r14 == some (.load 0 416 8) && loadSym w796.S2.mem
    0 8 8 == .retAddr && loadSym w796.S2.mem 0 176 8 == .bin .add .W64 (.lit 88) (.load 0 176 8)) = true := by
  decide +kernel

theorem w796_ok2_1 : (loadSym w796.S2.mem 0 168 8 == .bin .add .W64 (.load 0 168 8) (.lit 1) && loadSym w796.S2.mem 0
    64 8 == .load 0 216 8 && loadSym w796.S2.mem 0 56 8 == .load 0 208 8 && loadSym w796.S2.mem 1 56 8 == .bin .xor
    .W64 (.load 1 56 8) (.reg .rdx) && loadSym w796.S2.mem 0 32 8 == .reg .r14 && loadSym w796.S2.mem 1 48 8 == .bin
    .xor .W64 (.load 1 48 8) (.reg .rax) && writesWithin w796.S2 [(0, 8, 16), (0, 32, 40), (0, 56, 72), (0, 168, 184),
    (1, 48, 64)] && w796.S2.regions == [2464, 64]) = true := by
  decide +kernel

theorem w796_ok3_0 : (keeps w796.S3 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w796.S3.reg .rax == some
    (.bin .add .W64 (.lit 1176) (.bin .add .W64 (.ptr 0 16) (.bin .add .W64 (.lit 88) (.load 0 176 8)))) &&
    w796.S3.reg .rcx == some (.bin .add .W64 (.lit 88) (.load 0 176 8)) && w796.S3.reg .rdx == some (.load 0 432 8) &&
    w796.S3.reg .rsi == some (.bin .add .W64 (.load 0 96 8) (.lit 1)) && w796.S3.reg .rdi == some (.load 0 384 8) &&
    w796.S3.reg .rsp == some (.ptr 0 8) && w796.S3.reg .r14 == some (.load 0 416 8) && loadSym w796.S3.mem 0 8 8 ==
    .retAddr && loadSym w796.S3.mem 0 176 8 == .bin .add .W64 (.lit 88) (.load 0 176 8) && loadSym w796.S3.mem 0 168 8
    == .bin .add .W64 (.load 0 168 8) (.lit 1) && loadSym w796.S3.mem 0 64 8 == .load 0 216 8) = true := by
  decide +kernel

theorem w796_ok3_1 : (loadSym w796.S3.mem 0 56 8 == .load 0 208 8 && loadSym w796.S3.mem 1 56 8 == .bin .xor .W64
    (.load 1 56 8) (.reg .rdx) && loadSym w796.S3.mem 0 32 8 == .reg .r14 && loadSym w796.S3.mem 1 48 8 == .bin .xor
    .W64 (.load 1 48 8) (.reg .rax) && writesWithin w796.S3 [(0, 8, 16), (0, 32, 40), (0, 56, 72), (0, 168, 184), (1,
    48, 64)] && w796.S3.regions == [2464, 64]) = true := by
  decide +kernel

theorem w796_ok4_0 : (csOk w796.S4 && keeps w796.S4 [.rdx, .rsi, .r8, .r9, .r10, .r11] && w796.S4.reg .rax == some
    (.load 0 224 8) && w796.S4.reg .rcx == some (.load 0 40 8) && w796.S4.reg .rdi == some (.load 0 216 8) &&
    w796.S4.reg .rsp == some (.ptr 0 8) && loadSym w796.S4.mem 0 8 8 == .retAddr && loadSym w796.S4.mem 0 64 8 ==
    .load 0 216 8 && loadSym w796.S4.mem 0 56 8 == .load 0 208 8 && loadSym w796.S4.mem 1 56 8 == .bin .xor .W64
    (.load 1 56 8) (.reg .rdx) && loadSym w796.S4.mem 0 32 8 == .reg .r14 && loadSym w796.S4.mem 1 48 8 == .bin .xor
    .W64 (.load 1 48 8) (.reg .rax)) = true := by
  decide +kernel

theorem w796_ok4_1 : (writesWithin w796.S4 [(0, 8, 16), (0, 32, 40), (0, 56, 72), (1, 48, 64)] && w796.S4.regions ==
    [2464, 64]) = true := by
  decide +kernel

theorem w796_ok5_0 : (keeps w796.S5 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w796.S5.reg .rax == some (.bin .add .W64 (.load 0 216 8) (.bin .mul .W64 (.bin .add .W64 (.load 0 224 8) (.bin
    .mul .W64 (.load 0 224 8) (.lit 4))) (.lit 8))) && w796.S5.reg .rcx == some (.bin .add .W64 (.load 0 40 8) (.reg
    .r14)) && w796.S5.reg .rsp == some (.ptr 0 16) && w796.S5.reg .r12 == some (.load 0 216 8) && loadSym w796.S5.mem
    0 72 8 == .bin .add .W64 (.load 0 216 8) (.bin .mul .W64 (.bin .add .W64 (.load 0 224 8) (.bin .mul .W64 (.load 0
    224 8) (.lit 4))) (.lit 8)) && loadSym w796.S5.mem 0 32 8 == .bin .add .W64 (.load 0 40 8) (.reg .r14) && loadSym
    w796.S5.mem 0 64 8 == .load 0 216 8 && loadSym w796.S5.mem 0 56 8 == .load 0 208 8 && loadSym w796.S5.mem 1 56 8
    == .bin .xor .W64 (.load 1 56 8) (.reg .rdx) && loadSym w796.S5.mem 1 48 8 == .bin .xor .W64 (.load 1 48 8) (.reg
    .rax) && writesWithin w796.S5 [(0, 32, 40), (0, 56, 80), (1, 48, 64)]) = true := by
  decide +kernel

theorem w796_ok5_1 : (w796.S5.regions == [2464, 64]) = true := by
  decide +kernel

end

end X86.Pilot.Prove2WalksF1
