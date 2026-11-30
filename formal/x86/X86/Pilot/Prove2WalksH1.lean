module

public import X86.Spec.Kit
public import X86.Code.F.Prove_2
public meta import X86.Code.F.Prove_2
public meta import X86.Sym

/-!
# `StableProver::prove`: walks from directive 1085 to 1199

From `scripts/walkgen.py Prove_2` (its walks starting at 1085 to 1199, the cuts of the whole function), each long
check split by leaf state (`wI_okK`: the facts of leaf `K`, `wI_okK_J` its parts). Region 0 is the stack: 2464 bytes
up to the return address's end, the body's RSP at 16.
-/

namespace X86.Pilot.Prove2WalksH1

open X86.Sym X86.Code.F.Prove_2

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w1085` from directive 1085, `testq %r14, %r14`. -/
def S1085 : SState := (init [2464] [(.rsp, .ptr 0 16), (.rbp, .ptr 0 208)]).withAlign 0 4
/-- Walk `w1093` from directive 1093, `.LProve_2_143:`; regions 1 at `.bin .add .W64 (.reg .r15) (.reg .r14)`. -/
def S1093 : SState := ((init [2464, 16] [(.rsp, .ptr 0 16), (.rbp, .ptr 0 208)]).withAlign 0 4).withAlias (.bin .add
    .W64 (.reg .r15) (.reg .r14)) 1 0
/-- Walk `w1098` from directive 1098, `.LProve_2_145:`. -/
def S1098 : SState := (init [2464] [(.rsp, .ptr 0 16), (.rbp, .ptr 0 208)]).withAlign 0 4
/-- Walk `w1104` from directive 1104, `.LProve_2_147:`. -/
def S1104 : SState := (init [2464] [(.rsp, .ptr 0 16), (.rbp, .ptr 0 208)]).withAlign 0 4
/-- Walk `w1107` from directive 1107, `testq %rax, %rax`; regions 1 at `.reg .rax`, 2 at `.bin .add .W64 (.load 0
192 8) (.bin .shl .W64 (.load 0 200 8) (.lit 5))`. -/
def S1107 : SState := (((init [2464, 24, 32] [(.rsp, .ptr 0 16), (.rbp, .ptr 0 208)]).withAlign 0 4).withAlias (.reg
    .rax) 1 0).withAlias (.bin .add .W64 (.load 0 192 8) (.bin .shl .W64 (.load 0 200 8) (.lit 5))) 2 0
/-- Walk `w1156` from directive 1156, `leaq 1536(%rsp), %rcx`; regions 1 at `.load 0 376 8`, 2 at `.reg .rbx`. -/
def S1156 : SState := (((init [2464, 120, 16] [(.rsp, .ptr 0 16), (.rbp, .ptr 0 1552)]).withAlign 0 4).withAlias
    (.load 0 376 8) 1 0).withAlias (.reg .rbx) 2 0

sym_walk w1085 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 1085 S1085

sym_walk w1093 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 1093 S1093

sym_walk w1098 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 1098 S1098

sym_walk w1104 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 1104 S1104

sym_walk w1107 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 1107 S1107

sym_walk w1156 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 1156 S1156

theorem w1085_ok0 : (keeps w1085.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1085.S0.reg .rdi == some (.lit 24) && w1085.S0.reg .rbp == some (.ptr 0 208) && w1085.S0.reg .rsp == some (.ptr 0
    8) && loadSym w1085.S0.mem 0 8 8 == .retAddr && writesWithin w1085.S0 [(0, 8, 16)] && w1085.S0.regions == [2464])
    = true := by
  decide +kernel

theorem w1085_ok1 : (keeps w1085.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r15] && w1085.S1.reg
    .rbp == some (.ptr 0 208) && w1085.S1.reg .rsp == some (.ptr 0 16) && w1085.S1.reg .r13 == some (.bin .shl .W64
    (.bin .add .W64 (.load 0 88 8) (.bin .add .W64 (.reg .rbx) (.reg .r13))) (.lit 3)) && w1085.S1.reg .r14 == some
    (.lit 0) && w1085.S1.mem == [] && w1085.S1.regions == [2464]) = true := by
  decide +kernel

theorem w1093_ok0 : (keeps w1093.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1093.S0.reg .rbp == some (.ptr 0 208) && w1093.S0.reg .rsp == some (.ptr 0 16) && w1093.S0.reg .r14 == some (.bin
    .add .W64 (.lit 24) (.reg .r14)) && w1093.S0.mem == [] && w1093.S0.regions == [2464, 16]) = true := by
  decide +kernel

theorem w1093_ok1 : (keeps w1093.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1093.S1.reg .rdi == some (.reg .r15) && w1093.S1.reg .rbp == some (.ptr 0 208) && w1093.S1.reg .rsp == some (.ptr
    0 8) && w1093.S1.reg .r14 == some (.bin .add .W64 (.lit 24) (.reg .r14)) && loadSym w1093.S1.mem 0 8 8 == .retAddr
    && writesWithin w1093.S1 [(0, 8, 16)] && w1093.S1.regions == [2464, 16]) = true := by
  decide +kernel

theorem w1093_ok2 : (keeps w1093.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1093.S2.reg .rdi == some (.load 1 8 8) && w1093.S2.reg .rbp == some (.ptr 0 208) && w1093.S2.reg .rsp == some
    (.ptr 0 8) && loadSym w1093.S2.mem 0 8 8 == .retAddr && writesWithin w1093.S2 [(0, 8, 16)] && w1093.S2.regions ==
    [2464, 16]) = true := by
  decide +kernel

theorem w1098_ok0 : (keeps w1098.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1098.S0.reg .rbp == some (.ptr 0 208) && w1098.S0.reg .rsp == some (.ptr 0 16) && w1098.S0.reg .r14 == some (.bin
    .add .W64 (.lit 24) (.reg .r14)) && w1098.S0.mem == [] && w1098.S0.regions == [2464]) = true := by
  decide +kernel

theorem w1098_ok1 : (keeps w1098.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1098.S1.reg .rdi == some (.reg .r15) && w1098.S1.reg .rbp == some (.ptr 0 208) && w1098.S1.reg .rsp == some (.ptr
    0 8) && w1098.S1.reg .r14 == some (.bin .add .W64 (.lit 24) (.reg .r14)) && loadSym w1098.S1.mem 0 8 8 == .retAddr
    && writesWithin w1098.S1 [(0, 8, 16)] && w1098.S1.regions == [2464]) = true := by
  decide +kernel

theorem w1104_ok0 : (keeps w1104.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1104.S0.reg .rdi == some (.lit 24) && w1104.S0.reg .rbp == some (.ptr 0 208) && w1104.S0.reg .rsp == some (.ptr 0
    8) && loadSym w1104.S0.mem 0 8 8 == .retAddr && writesWithin w1104.S0 [(0, 8, 16)] && w1104.S0.regions == [2464])
    = true := by
  decide +kernel

theorem w1107_ok0 : (keeps w1107.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
    && w1107.S0.reg .rbp == some (.ptr 0 208) && w1107.S0.reg .rsp == some (.ptr 0 16) && w1107.S0.mem == [] &&
    w1107.S0.regions == [2464, 24, 32]) = true := by
  decide +kernel

theorem w1107_ok1_0 : (keeps w1107.S1 [.r9, .r10, .r11, .r13, .r15] && w1107.S1.reg .rax == some (.bin .sub .W64
    (.load 0 184 8) (.load 0 200 8)) && w1107.S1.reg .rbx == some (.reg .rax) && w1107.S1.reg .rcx == some (.lit 8) &&
    w1107.S1.reg .rdx == some (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W64 (.load 0 328 8) (.lit
    18446744073709551615))) (.lit 1) (.lit 0))) && w1107.S1.reg .rsi == some (.load 0 200 8) && w1107.S1.reg .rdi ==
    some (.ptr 0 184) && w1107.S1.reg .rbp == some (.ptr 0 208) && w1107.S1.reg .rsp == some (.ptr 0 8) &&
    w1107.S1.reg .r8 == some (.lit 32) && w1107.S1.reg .r12 == some (.load 0 328 8) && w1107.S1.reg .r14 == some
    (.load 0 200 8)) = true := by
  decide +kernel

theorem w1107_ok1_1 : (loadSym w1107.S1.mem 0 8 8 == .retAddr && loadSym w1107.S1.mem 0 472 8 == .load 0 56 8 &&
    loadSym w1107.S1.mem 0 464 8 == .lit 1 && loadSym w1107.S1.mem 0 456 8 == .reg .rax && loadSym w1107.S1.mem 0 448
    8 == .lit 1 && loadSym w1107.S1.mem 0 856 8 == .load 0 216 8 && loadSym w1107.S1.mem 0 848 8 == .load 0 208 8 &&
    loadSym w1107.S1.mem 1 8 8 == .load 0 312 8 && loadSym w1107.S1.mem 1 0 8 == .load 0 304 8 && loadSym w1107.S1.mem
    1 16 8 == .load 0 320 8 && writesWithin w1107.S1 [(0, 8, 16), (0, 448, 480), (0, 848, 864), (1, 0, 24)] &&
    w1107.S1.regions == [2464, 24, 32]) = true := by
  decide +kernel

theorem w1107_ok2_0 : (keeps w1107.S2 [.r10, .r11, .r13] && w1107.S2.reg .rax == some (.bin .sub .W64 (.load 0 184 8)
    (.load 0 200 8)) && w1107.S2.reg .rbx == some (.reg .rax) && w1107.S2.reg .rcx == some (.load 0 192 8) &&
    w1107.S2.reg .rdx == some (.ptr 0 904) && w1107.S2.reg .rsi == some (.ptr 0 2296) && w1107.S2.reg .rdi == some
    (.ptr 0 1552) && w1107.S2.reg .rbp == some (.ptr 0 1552) && w1107.S2.reg .rsp == some (.ptr 0 8) && w1107.S2.reg
    .r8 == some (.load 0 200 8) && w1107.S2.reg .r9 == some (.ptr 0 448) && w1107.S2.reg .r12 == some (.load 0 328 8))
    = true := by
  decide +kernel

theorem w1107_ok2_1 : (w1107.S2.reg .r14 == some (.load 0 200 8) && w1107.S2.reg .r15 == some (.load 0 192 8) &&
    loadSym w1107.S2.mem 0 8 8 == .retAddr && loadSym w1107.S2.mem 0 472 8 == .load 0 56 8 && loadSym w1107.S2.mem 0
    464 8 == .lit 1 && loadSym w1107.S2.mem 0 456 8 == .reg .rax && loadSym w1107.S2.mem 0 448 8 == .lit 1 && loadSym
    w1107.S2.mem 0 856 8 == .load 0 216 8 && loadSym w1107.S2.mem 0 848 8 == .load 0 208 8 && loadSym w1107.S2.mem 1 8
    8 == .load 0 312 8 && loadSym w1107.S2.mem 1 0 8 == .load 0 304 8 && loadSym w1107.S2.mem 1 16 8 == .load 0 320 8)
    = true := by
  decide +kernel

theorem w1107_ok2_2 : (writesWithin w1107.S2 [(0, 8, 16), (0, 448, 480), (0, 848, 864), (1, 0, 24)] &&
    w1107.S2.regions == [2464, 24, 32]) = true := by
  decide +kernel

theorem w1107_ok3_0 : (keeps w1107.S3 [.r10, .r11, .r13] && w1107.S3.reg .rax == some (.bin .shl .W64 (.load 0 200 8)
    (.lit 5)) && w1107.S3.reg .rbx == some (.reg .rax) && w1107.S3.reg .rcx == some (.load 0 192 8) && w1107.S3.reg
    .rdx == some (.ptr 0 904) && w1107.S3.reg .rsi == some (.ptr 0 2296) && w1107.S3.reg .rdi == some (.ptr 0 1552) &&
    w1107.S3.reg .rbp == some (.ptr 0 1552) && w1107.S3.reg .rsp == some (.ptr 0 8) && w1107.S3.reg .r8 == some (.bin
    .add .W64 (.load 0 200 8) (.lit 1)) && w1107.S3.reg .r9 == some (.ptr 0 448) && w1107.S3.reg .r12 == some (.load 0
    328 8)) = true := by
  decide +kernel

theorem w1107_ok3_1 : (w1107.S3.reg .r14 == some (.bin .add .W64 (.load 0 200 8) (.lit 1)) && w1107.S3.reg .r15 ==
    some (.load 0 192 8) && loadSym w1107.S3.mem 0 8 8 == .retAddr && loadSym w1107.S3.mem 2 24 8 == .load 0 56 8 &&
    loadSym w1107.S3.mem 2 16 8 == .load 0 216 8 && loadSym w1107.S3.mem 2 8 8 == .load 0 208 8 && loadSym
    w1107.S3.mem 2 0 8 == .load 0 328 8 && loadSym w1107.S3.mem 0 472 8 == .load 0 56 8 && loadSym w1107.S3.mem 0 464
    8 == .lit 1 && loadSym w1107.S3.mem 0 456 8 == .reg .rax && loadSym w1107.S3.mem 0 448 8 == .lit 1 && loadSym
    w1107.S3.mem 0 856 8 == .load 0 216 8) = true := by
  decide +kernel

theorem w1107_ok3_2 : (loadSym w1107.S3.mem 0 848 8 == .load 0 208 8 && loadSym w1107.S3.mem 1 8 8 == .load 0 312 8 &&
    loadSym w1107.S3.mem 1 0 8 == .load 0 304 8 && loadSym w1107.S3.mem 1 16 8 == .load 0 320 8 && writesWithin
    w1107.S3 [(0, 8, 16), (0, 448, 480), (0, 848, 864), (1, 0, 24), (2, 0, 32)] && w1107.S3.regions == [2464, 24, 32])
    = true := by
  decide +kernel

theorem w1107_ok4_0 : (keeps w1107.S4 [.r9, .r10, .r11, .r13, .r15] && w1107.S4.reg .rax == some (.bin .sub .W64
    (.load 0 184 8) (.load 0 200 8)) && w1107.S4.reg .rbx == some (.reg .rax) && w1107.S4.reg .rcx == some (.lit 8) &&
    w1107.S4.reg .rdx == some (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W64 (.load 0 328 8) (.lit
    18446744073709551615))) (.lit 1) (.lit 0))) && w1107.S4.reg .rsi == some (.load 0 200 8) && w1107.S4.reg .rdi ==
    some (.ptr 0 184) && w1107.S4.reg .rbp == some (.ptr 0 208) && w1107.S4.reg .rsp == some (.ptr 0 8) &&
    w1107.S4.reg .r8 == some (.lit 32) && w1107.S4.reg .r12 == some (.load 0 328 8) && w1107.S4.reg .r14 == some
    (.load 0 200 8)) = true := by
  decide +kernel

theorem w1107_ok4_1 : (loadSym w1107.S4.mem 0 8 8 == .retAddr && loadSym w1107.S4.mem 0 472 8 == .load 0 56 8 &&
    loadSym w1107.S4.mem 0 464 8 == .lit 1 && loadSym w1107.S4.mem 0 456 8 == .reg .rax && loadSym w1107.S4.mem 0 448
    8 == .lit 1 && loadSym w1107.S4.mem 0 856 8 == .load 0 344 8 && loadSym w1107.S4.mem 0 848 8 == .load 0 336 8 &&
    loadSym w1107.S4.mem 0 216 8 == .load 0 344 8 && loadSym w1107.S4.mem 0 208 8 == .load 0 336 8 && loadSym
    w1107.S4.mem 1 8 8 == .load 0 312 8 && loadSym w1107.S4.mem 1 0 8 == .load 0 304 8 && loadSym w1107.S4.mem 1 16 8
    == .load 0 320 8) = true := by
  decide +kernel

theorem w1107_ok4_2 : (writesWithin w1107.S4 [(0, 8, 16), (0, 208, 224), (0, 448, 480), (0, 848, 864), (1, 0, 24)] &&
    w1107.S4.regions == [2464, 24, 32]) = true := by
  decide +kernel

theorem w1107_ok5_0 : (keeps w1107.S5 [.r10, .r11, .r13] && w1107.S5.reg .rax == some (.bin .sub .W64 (.load 0 184 8)
    (.load 0 200 8)) && w1107.S5.reg .rbx == some (.reg .rax) && w1107.S5.reg .rcx == some (.load 0 192 8) &&
    w1107.S5.reg .rdx == some (.ptr 0 904) && w1107.S5.reg .rsi == some (.ptr 0 2296) && w1107.S5.reg .rdi == some
    (.ptr 0 1552) && w1107.S5.reg .rbp == some (.ptr 0 1552) && w1107.S5.reg .rsp == some (.ptr 0 8) && w1107.S5.reg
    .r8 == some (.load 0 200 8) && w1107.S5.reg .r9 == some (.ptr 0 448) && w1107.S5.reg .r12 == some (.load 0 328 8))
    = true := by
  decide +kernel

theorem w1107_ok5_1 : (w1107.S5.reg .r14 == some (.load 0 200 8) && w1107.S5.reg .r15 == some (.load 0 192 8) &&
    loadSym w1107.S5.mem 0 8 8 == .retAddr && loadSym w1107.S5.mem 0 472 8 == .load 0 56 8 && loadSym w1107.S5.mem 0
    464 8 == .lit 1 && loadSym w1107.S5.mem 0 456 8 == .reg .rax && loadSym w1107.S5.mem 0 448 8 == .lit 1 && loadSym
    w1107.S5.mem 0 856 8 == .load 0 344 8 && loadSym w1107.S5.mem 0 848 8 == .load 0 336 8 && loadSym w1107.S5.mem 0
    216 8 == .load 0 344 8 && loadSym w1107.S5.mem 0 208 8 == .load 0 336 8 && loadSym w1107.S5.mem 1 8 8 == .load 0
    312 8) = true := by
  decide +kernel

theorem w1107_ok5_2 : (loadSym w1107.S5.mem 1 0 8 == .load 0 304 8 && loadSym w1107.S5.mem 1 16 8 == .load 0 320 8 &&
    writesWithin w1107.S5 [(0, 8, 16), (0, 208, 224), (0, 448, 480), (0, 848, 864), (1, 0, 24)] && w1107.S5.regions ==
    [2464, 24, 32]) = true := by
  decide +kernel

theorem w1107_ok6_0 : (keeps w1107.S6 [.r10, .r11, .r13] && w1107.S6.reg .rax == some (.bin .shl .W64 (.load 0 200 8)
    (.lit 5)) && w1107.S6.reg .rbx == some (.reg .rax) && w1107.S6.reg .rcx == some (.load 0 192 8) && w1107.S6.reg
    .rdx == some (.ptr 0 904) && w1107.S6.reg .rsi == some (.ptr 0 2296) && w1107.S6.reg .rdi == some (.ptr 0 1552) &&
    w1107.S6.reg .rbp == some (.ptr 0 1552) && w1107.S6.reg .rsp == some (.ptr 0 8) && w1107.S6.reg .r8 == some (.bin
    .add .W64 (.load 0 200 8) (.lit 1)) && w1107.S6.reg .r9 == some (.ptr 0 448) && w1107.S6.reg .r12 == some (.load 0
    328 8)) = true := by
  decide +kernel

theorem w1107_ok6_1 : (w1107.S6.reg .r14 == some (.bin .add .W64 (.load 0 200 8) (.lit 1)) && w1107.S6.reg .r15 ==
    some (.load 0 192 8) && loadSym w1107.S6.mem 0 8 8 == .retAddr && loadSym w1107.S6.mem 2 24 8 == .load 0 56 8 &&
    loadSym w1107.S6.mem 2 16 8 == .load 0 344 8 && loadSym w1107.S6.mem 2 8 8 == .load 0 336 8 && loadSym
    w1107.S6.mem 2 0 8 == .load 0 328 8 && loadSym w1107.S6.mem 0 472 8 == .load 0 56 8 && loadSym w1107.S6.mem 0 464
    8 == .lit 1 && loadSym w1107.S6.mem 0 456 8 == .reg .rax && loadSym w1107.S6.mem 0 448 8 == .lit 1 && loadSym
    w1107.S6.mem 0 856 8 == .load 0 344 8) = true := by
  decide +kernel

theorem w1107_ok6_2 : (loadSym w1107.S6.mem 0 848 8 == .load 0 336 8 && loadSym w1107.S6.mem 0 216 8 == .load 0 344 8
    && loadSym w1107.S6.mem 0 208 8 == .load 0 336 8 && loadSym w1107.S6.mem 1 8 8 == .load 0 312 8 && loadSym
    w1107.S6.mem 1 0 8 == .load 0 304 8 && loadSym w1107.S6.mem 1 16 8 == .load 0 320 8 && writesWithin w1107.S6 [(0,
    8, 16), (0, 208, 224), (0, 448, 480), (0, 848, 864), (1, 0, 24), (2, 0, 32)] && w1107.S6.regions == [2464, 24,
    32]) = true := by
  decide +kernel

theorem w1156_ok0_0 : (keeps w1156.S0 [.rbx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] && w1156.S0.reg .rax ==
    some (.load 0 360 8) && w1156.S0.reg .rcx == some (.load 0 1808 8) && w1156.S0.reg .rdx == some (.load 0 1816 8)
    && w1156.S0.reg .rsi == some (.load 0 1824 8) && w1156.S0.reg .rdi == some (.reg .rbx) && w1156.S0.reg .rbp ==
    some (.ptr 0 1552) && w1156.S0.reg .rsp == some (.ptr 0 8) && loadSym w1156.S0.mem 0 8 8 == .retAddr && loadSym
    w1156.S0.mem 1 112 8 == .load 0 360 8 && loadSym w1156.S0.mem 1 104 8 == .load 0 368 8 && loadSym w1156.S0.mem 1
    96 8 == .load 0 352 8) = true := by
  decide +kernel

theorem w1156_ok0_1 : (loadSym w1156.S0.mem 1 24 8 == .load 0 1808 8 && loadSym w1156.S0.mem 1 16 8 == .load 0 1800 8
    && loadSym w1156.S0.mem 1 40 8 == .load 0 1824 8 && loadSym w1156.S0.mem 1 8 8 == .load 0 1792 8 && loadSym
    w1156.S0.mem 1 0 8 == .load 0 1784 8 && loadSym w1156.S0.mem 1 56 8 == .load 0 1512 8 && loadSym w1156.S0.mem 1 48
    8 == .load 0 1504 8 && loadSym w1156.S0.mem 1 32 8 == .load 0 1816 8 && loadSym w1156.S0.mem 1 88 8 == .load 0
    1544 8 && loadSym w1156.S0.mem 1 80 8 == .load 0 1536 8 && loadSym w1156.S0.mem 1 72 8 == .load 0 1528 8 &&
    loadSym w1156.S0.mem 1 64 8 == .load 0 1520 8) = true := by
  decide +kernel

theorem w1156_ok0_2 : (loadSym w1156.S0.mem 0 296 8 == .load 0 1544 8 && loadSym w1156.S0.mem 0 288 8 == .load 0 1536
    8 && loadSym w1156.S0.mem 0 280 8 == .load 0 1528 8 && loadSym w1156.S0.mem 0 272 8 == .load 0 1520 8 && loadSym
    w1156.S0.mem 0 264 8 == .load 0 1512 8 && loadSym w1156.S0.mem 0 256 8 == .load 0 1504 8 && loadSym w1156.S0.mem 0
    248 8 == .load 0 1824 8 && loadSym w1156.S0.mem 0 240 8 == .load 0 1816 8 && loadSym w1156.S0.mem 0 232 8 == .load
    0 1808 8 && loadSym w1156.S0.mem 0 224 8 == .load 0 1800 8 && loadSym w1156.S0.mem 0 216 8 == .load 0 1792 8 &&
    loadSym w1156.S0.mem 0 208 8 == .load 0 1784 8) = true := by
  decide +kernel

theorem w1156_ok0_3 : (loadSym w1156.S0.mem 0 152 8 == .load 0 1824 8 && loadSym w1156.S0.mem 0 144 8 == .load 0 1816
    8 && loadSym w1156.S0.mem 0 136 8 == .load 0 1808 8 && loadSym w1156.S0.mem 0 120 8 == .load 0 1792 8 && loadSym
    w1156.S0.mem 0 112 8 == .load 0 1784 8 && loadSym w1156.S0.mem 0 128 8 == .load 0 1800 8 && writesWithin w1156.S0
    [(0, 8, 16), (0, 112, 160), (0, 208, 304), (1, 0, 120)] && w1156.S0.regions == [2464, 120, 16]) = true := by
  decide +kernel

theorem w1156_ok1_0 : (keeps w1156.S1 [.rbx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] && w1156.S1.reg .rax ==
    some (.load 0 360 8) && w1156.S1.reg .rcx == some (.load 0 1808 8) && w1156.S1.reg .rdx == some (.load 0 1816 8)
    && w1156.S1.reg .rsi == some (.load 0 1824 8) && w1156.S1.reg .rdi == some (.load 2 8 8) && w1156.S1.reg .rbp ==
    some (.ptr 0 1552) && w1156.S1.reg .rsp == some (.ptr 0 8) && loadSym w1156.S1.mem 0 8 8 == .retAddr && loadSym
    w1156.S1.mem 1 112 8 == .load 0 360 8 && loadSym w1156.S1.mem 1 104 8 == .load 0 368 8 && loadSym w1156.S1.mem 1
    96 8 == .load 0 352 8) = true := by
  decide +kernel

theorem w1156_ok1_1 : (loadSym w1156.S1.mem 1 24 8 == .load 0 1808 8 && loadSym w1156.S1.mem 1 16 8 == .load 0 1800 8
    && loadSym w1156.S1.mem 1 40 8 == .load 0 1824 8 && loadSym w1156.S1.mem 1 8 8 == .load 0 1792 8 && loadSym
    w1156.S1.mem 1 0 8 == .load 0 1784 8 && loadSym w1156.S1.mem 1 56 8 == .load 0 1512 8 && loadSym w1156.S1.mem 1 48
    8 == .load 0 1504 8 && loadSym w1156.S1.mem 1 32 8 == .load 0 1816 8 && loadSym w1156.S1.mem 1 88 8 == .load 0
    1544 8 && loadSym w1156.S1.mem 1 80 8 == .load 0 1536 8 && loadSym w1156.S1.mem 1 72 8 == .load 0 1528 8 &&
    loadSym w1156.S1.mem 1 64 8 == .load 0 1520 8) = true := by
  decide +kernel

theorem w1156_ok1_2 : (loadSym w1156.S1.mem 0 296 8 == .load 0 1544 8 && loadSym w1156.S1.mem 0 288 8 == .load 0 1536
    8 && loadSym w1156.S1.mem 0 280 8 == .load 0 1528 8 && loadSym w1156.S1.mem 0 272 8 == .load 0 1520 8 && loadSym
    w1156.S1.mem 0 264 8 == .load 0 1512 8 && loadSym w1156.S1.mem 0 256 8 == .load 0 1504 8 && loadSym w1156.S1.mem 0
    248 8 == .load 0 1824 8 && loadSym w1156.S1.mem 0 240 8 == .load 0 1816 8 && loadSym w1156.S1.mem 0 232 8 == .load
    0 1808 8 && loadSym w1156.S1.mem 0 224 8 == .load 0 1800 8 && loadSym w1156.S1.mem 0 216 8 == .load 0 1792 8 &&
    loadSym w1156.S1.mem 0 208 8 == .load 0 1784 8) = true := by
  decide +kernel

theorem w1156_ok1_3 : (loadSym w1156.S1.mem 0 152 8 == .load 0 1824 8 && loadSym w1156.S1.mem 0 144 8 == .load 0 1816
    8 && loadSym w1156.S1.mem 0 136 8 == .load 0 1808 8 && loadSym w1156.S1.mem 0 120 8 == .load 0 1792 8 && loadSym
    w1156.S1.mem 0 112 8 == .load 0 1784 8 && loadSym w1156.S1.mem 0 128 8 == .load 0 1800 8 && writesWithin w1156.S1
    [(0, 8, 16), (0, 112, 160), (0, 208, 304), (1, 0, 120)] && w1156.S1.regions == [2464, 120, 16]) = true := by
  decide +kernel

end

end X86.Pilot.Prove2WalksH1
