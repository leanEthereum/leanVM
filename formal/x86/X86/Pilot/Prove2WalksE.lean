module

public import X86.Spec.Kit
public import X86.Code.F.Prove_2
public meta import X86.Code.F.Prove_2
public meta import X86.Sym

/-!
# `StableProver::prove`: walks from directive 518 to 706

From `scripts/walkgen.py Prove_2` (its walks starting at 518 to 706, the cuts of the whole function), each long
check split by leaf state (`wI_okK`: the facts of leaf `K`, `wI_okK_J` its parts). Region 0 is the stack: 2464 bytes
up to the return address's end, the body's RSP at 16.
-/

namespace X86.Pilot.Prove2WalksE

open X86.Sym X86.Code.F.Prove_2

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w518` from directive 518, `callq _RNvNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu12xi_form_base`. -/
def S518 : SState := (init [2464] [(.rbx, .ptr 0 1552), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w519` from directive 519, `leaq 3(%rax), %r15`. -/
def S519 : SState := (init [2464] [(.rbx, .ptr 0 1552), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w539` from directive 539, `movq %rbx, %rdi`. -/
def S539 : SState := (init [2464] [(.rbx, .ptr 0 1552), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w541` from directive 541, `leaq 288(%rsp), %rdi`. -/
def S541 : SState := (init [2464] [(.rbx, .ptr 0 1552), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w545` from directive 545, `movl $528, %edi`. -/
def S545 : SState := (init [2464] [(.rbx, .ptr 0 1552), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w548` from directive 548, `movq %rax, 24(%rsp)`. -/
def S548 : SState := (init [2464] [(.rbx, .ptr 0 1552), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w566` from directive 566, `.LProve_2_65:`; regions 1 at `.reg .r10`, 2 at `.bin .add .W64 (.un .trunc
.W32 (.bin .mul .W64 (.un (.zext .W8) .W32 (.load 1 0 1)) (.lit 8))) (.label
".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.8")`, 3 at `.bin .add .W64 (.bin .mul .W64 (.un (.zext .W8) .W32
(.load 1 0 1)) (.lit 8)) (.label ".Lanon.3825c34f5a8ce124acc549245dc313b3.9")`, 4 at `.bin .add .W64 (.ptr 0
16) (.un .trunc .W32 (.bin .mul .W64 (.un (.zext .W8) .W32 (.load 1 0 1)) (.lit 8)))`, 5 at `.bin .add .W64
(.load 0 40 8) (.reg .rbx)` -80, 6 at `.bin .add .W64 (.load 0 80 8) (.bin .shl .W64 (.reg .r14) (.lit 4))`, 7
at `.bin .add .W64 (.load 0 312 8) (.bin .shl .W64 (.load 0 104 8) (.lit 4))`. -/
def S566 : SState := ((((((((init [2464, 1, 8, 8, 1056, 88, 32, 48] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias
    (.reg .r10) 1 0).withAlias (.bin .add .W64 (.un .trunc .W32 (.bin .mul .W64 (.un (.zext .W8) .W32 (.load 1 0 1))
    (.lit 8))) (.label ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.8" )) 2 0).withAlias (.bin .add .W64 (.bin .mul .W64
    (.un (.zext .W8) .W32 (.load 1 0 1)) (.lit 8)) (.label ".Lanon.3825c34f5a8ce124acc549245dc313b3.9" )) 3
    0).withAlias (.bin .add .W64 (.ptr 0 16) (.un .trunc .W32 (.bin .mul .W64 (.un (.zext .W8) .W32 (.load 1 0 1))
    (.lit 8)))) 4 0).withAlias (.bin .add .W64 (.load 0 40 8) (.reg .rbx)) 5 80).withAlias (.bin .add .W64 (.load 0 80
    8) (.bin .shl .W64 (.reg .r14) (.lit 4))) 6 0).withAlias (.bin .add .W64 (.load 0 312 8) (.bin .shl .W64 (.load 0
    104 8) (.lit 4))) 7 0
/-- Walk `w609` from directive 609, `movq (%r15,%r14), %r13`; regions 1 at `.bin .add .W64 (.reg .r15) (.reg
.r14)`. -/
def S609 : SState := ((init [2464, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .r15) (.reg
    .r14)) 1 0
/-- Walk `w617` from directive 617, `movl $5, %esi`. -/
def S617 : SState := (init [2464] [(.r15, .ptr 0 528), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w623` from directive 623, `movl $5, %esi`. -/
def S623 : SState := (init [2464] [(.r15, .ptr 0 528), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w629` from directive 629, `movq 56(%rsp), %r11`; regions 1 at `.bin .add .W64 (.load 0 40 8) (.reg
.rbx)` -80, 2 at `.bin .add .W64 (.load 0 312 8) (.bin .shl .W64 (.load 0 104 8) (.lit 4))`. -/
def S629 : SState := (((init [2464, 88, 48] [(.r15, .ptr 0 528), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin
    .add .W64 (.load 0 40 8) (.reg .rbx)) 1 80).withAlias (.bin .add .W64 (.load 0 312 8) (.bin .shl .W64 (.load 0 104
    8) (.lit 4))) 2 0

sym_walk w518 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 518 S518

sym_walk w519 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 519 S519

sym_walk w539 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 539 S539

sym_walk w541 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 541 S541

sym_walk w545 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 545 S545

sym_walk w548 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 548 S548

sym_walk w566 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 566 S566

sym_walk w609 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 609 S609

sym_walk w617 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 617 S617

sym_walk w623 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 623 S623

sym_walk w629 := run code jumps [73, 126, 132, 165, 210, 250, 323, 343, 393, 475, 492, 566, 707, 730, 757, 814, 888,
    902, 1093, 1219, 1255] 629 S629

theorem w518_ok0 : (keeps w518.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
    && w518.S0.reg .rbx == some (.ptr 0 1552) && w518.S0.reg .rsp == some (.ptr 0 8) && loadSym w518.S0.mem 0 8 8 ==
    .retAddr && writesWithin w518.S0 [(0, 8, 16)] && w518.S0.regions == [2464]) = true := by
  decide +kernel

theorem w519_ok0 : (keeps w519.S0 [.rax, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] && w519.S0.reg .rbx == some
    (.ptr 0 1552) && w519.S0.reg .rdx == some (.bin .add .W64 (.lit 18446744073709551615) (.ite (.cmp .addC .W64 (.lit
    18446744073709551614) (.bin .add .W64 (.reg .rax) (.lit 3))) (.lit 1) (.lit 0))) && w519.S0.reg .rdi == some (.ptr
    0 1552) && w519.S0.reg .rsp == some (.ptr 0 8) && w519.S0.reg .r15 == some (.bin .add .W64 (.reg .rax) (.lit 3))
    && loadSym w519.S0.mem 0 8 8 == .retAddr && loadSym w519.S0.mem 0 104 8 == .reg .rax && writesWithin w519.S0 [(0,
    8, 16), (0, 104, 112)] && w519.S0.regions == [2464]) = true := by
  decide +kernel

theorem w539_ok0 : (keeps w539.S0 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w539.S0.reg .rbx == some (.ptr 0 1552) && w539.S0.reg .rdi == some (.ptr 0 1552) && w539.S0.reg .rsp == some (.ptr
    0 8) && loadSym w539.S0.mem 0 8 8 == .retAddr && writesWithin w539.S0 [(0, 8, 16)] && w539.S0.regions == [2464]) =
    true := by
  decide +kernel

theorem w541_ok0 : (keeps w541.S0 [.rax, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] && w541.S0.reg .rbx
    == some (.ptr 0 1552) && w541.S0.reg .rcx == some (.reg .r15) && w541.S0.reg .rsi == some (.reg .rax) &&
    w541.S0.reg .rdi == some (.ptr 0 304) && w541.S0.reg .rsp == some (.ptr 0 8) && loadSym w541.S0.mem 0 8 8 ==
    .retAddr && writesWithin w541.S0 [(0, 8, 16)] && w541.S0.regions == [2464]) = true := by
  decide +kernel

theorem w545_ok0 : (keeps w545.S0 [.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w545.S0.reg .rbx == some (.ptr 0 1552) && w545.S0.reg .rsi == some (.lit 8) && w545.S0.reg .rdi == some (.lit 528)
    && w545.S0.reg .rsp == some (.ptr 0 8) && loadSym w545.S0.mem 0 8 8 == .retAddr && writesWithin w545.S0 [(0, 8,
    16)] && w545.S0.regions == [2464]) = true := by
  decide +kernel

theorem w548_ok0 : (keeps w548.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]
    && w548.S0.reg .rbx == some (.ptr 0 1552) && w548.S0.reg .rsp == some (.ptr 0 16) && loadSym w548.S0.mem 0 40 8 ==
    .reg .rax && writesWithin w548.S0 [(0, 40, 48)] && w548.S0.regions == [2464]) = true := by
  decide +kernel

theorem w548_ok1_0 : (keeps w548.S1 [.rcx, .rdx, .rsi, .rdi, .rbp, .r11, .r12, .r13, .r15] && w548.S1.reg .rax == some
    (.load 0 312 8) && w548.S1.reg .rbx == some (.lit 80) && w548.S1.reg .rsp == some (.ptr 0 16) && w548.S1.reg .r8
    == some (.load 0 56 8) && w548.S1.reg .r9 == some (.load 0 320 8) && w548.S1.reg .r10 == some (.ptr 0 224) &&
    w548.S1.reg .r14 == some (.lit 0) && loadSym w548.S1.mem 0 88 8 == .load 0 320 8 && loadSym w548.S1.mem 0 80 8 ==
    .load 0 312 8 && loadSym w548.S1.mem 0 228 2 == .lit 1284 && loadSym w548.S1.mem 0 224 4 == .lit 50462976) = true
    := by
  decide +kernel

theorem w548_ok1_1 : (loadSym w548.S1.mem 0 216 8 == .lit 6 && loadSym w548.S1.mem 0 208 8 == .lit 0 && loadSym
    w548.S1.mem 0 40 8 == .reg .rax && writesWithin w548.S1 [(0, 40, 48), (0, 80, 96), (0, 208, 230)] &&
    w548.S1.regions == [2464]) = true := by
  decide +kernel

theorem w566_ok0 : (keeps w566.S0 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] && w566.S0.reg .rax == some
    (.un (.zext .W8) .W32 (.load 1 0 1)) && w566.S0.reg .rcx == some (.un .trunc .W32 (.bin .mul .W64 (.un (.zext .W8)
    .W32 (.load 1 0 1)) (.lit 8))) && w566.S0.reg .rdx == some (.lit 0) && w566.S0.reg .rsi == some (.bin .merge .W8
    (.reg .rsi) (.ite (.cmp .eq .W32 (.un (.zext .W8) .W32 (.load 1 0 1)) (.lit 4)) (.lit 1) (.lit 0))) && w566.S0.reg
    .rdi == some (.bin .sub .W64 (.reg .r8) (.load 2 0 8)) && w566.S0.reg .rsp == some (.ptr 0 16) && w566.S0.reg .r12
    == some (.load 2 0 8) && w566.S0.mem == [] && w566.S0.regions == [2464, 1, 8, 8, 1056, 88, 32, 48]) = true := by
  decide +kernel

theorem w566_ok1 : (keeps w566.S1 [.rbx, .rbp, .r8, .r9, .r10, .r13, .r14, .r15] && w566.S1.reg .rax == some (.un
    (.zext .W8) .W32 (.load 1 0 1)) && w566.S1.reg .rcx == some (.un .trunc .W32 (.bin .mul .W64 (.un (.zext .W8) .W32
    (.load 1 0 1)) (.lit 8))) && w566.S1.reg .rdx == some (.lit 0) && w566.S1.reg .rsi == some (.bin .merge .W8 (.reg
    .rsi) (.ite (.cmp .eq .W32 (.un (.zext .W8) .W32 (.load 1 0 1)) (.lit 4)) (.lit 1) (.lit 0))) && w566.S1.reg .rdi
    == some (.bin .sub .W64 (.reg .r8) (.load 2 0 8)) && w566.S1.reg .rsp == some (.ptr 0 16) && w566.S1.reg .r11 ==
    some (.load 3 0 8) && w566.S1.reg .r12 == some (.load 2 0 8) && w566.S1.mem == [] && w566.S1.regions == [2464, 1,
    8, 8, 1056, 88, 32, 48]) = true := by
  decide +kernel

theorem w566_ok2 : (keeps w566.S2 [.rbx, .r8, .r9, .r10, .r13, .r14, .r15] && w566.S2.reg .rax == some (.un (.zext
    .W8) .W32 (.load 1 0 1)) && w566.S2.reg .rcx == some (.un .trunc .W32 (.bin .mul .W64 (.un (.zext .W8) .W32 (.load
    1 0 1)) (.lit 8))) && w566.S2.reg .rdx == some (.bin .merge .W8 (.lit 0) (.un .trunc .W8 (.bin .merge .W8 (.reg
    .rsi) (.ite (.cmp .eq .W32 (.un (.zext .W8) .W32 (.load 1 0 1)) (.lit 4)) (.lit 1) (.lit 0))))) && w566.S2.reg
    .rsi == some (.bin .merge .W8 (.reg .rsi) (.ite (.cmp .eq .W32 (.un (.zext .W8) .W32 (.load 1 0 1)) (.lit 4))
    (.lit 1) (.lit 0))) && w566.S2.reg .rdi == some (.bin .sub .W64 (.reg .r8) (.load 2 0 8)) && w566.S2.reg .rsp ==
    some (.ptr 0 16) && w566.S2.reg .r11 == some (.load 3 0 8) && w566.S2.reg .r12 == some (.load 2 0 8) &&
    w566.S2.mem == [] && w566.S2.regions == [2464, 1, 8, 8, 1056, 88, 32, 48]) = true := by
  decide +kernel

theorem w566_ok3 : (keeps w566.S3 [.rbx, .r8, .r9, .r10, .r13, .r14, .r15] && w566.S3.reg .rax == some (.un (.zext
    .W8) .W32 (.load 1 0 1)) && w566.S3.reg .rcx == some (.un .trunc .W32 (.bin .mul .W64 (.un (.zext .W8) .W32 (.load
    1 0 1)) (.lit 8))) && w566.S3.reg .rdx == some (.bin .merge .W8 (.lit 0) (.un .trunc .W8 (.bin .merge .W8 (.reg
    .rsi) (.ite (.cmp .eq .W32 (.un (.zext .W8) .W32 (.load 1 0 1)) (.lit 4)) (.lit 1) (.lit 0))))) && w566.S3.reg
    .rsi == some (.bin .merge .W8 (.reg .rsi) (.ite (.cmp .eq .W32 (.un (.zext .W8) .W32 (.load 1 0 1)) (.lit 4))
    (.lit 1) (.lit 0))) && w566.S3.reg .rdi == some (.bin .sub .W64 (.reg .r8) (.load 2 0 8)) && w566.S3.reg .rsp ==
    some (.ptr 0 16) && w566.S3.reg .r11 == some (.load 3 0 8) && w566.S3.reg .r12 == some (.load 2 0 8) &&
    w566.S3.mem == [] && w566.S3.regions == [2464, 1, 8, 8, 1056, 88, 32, 48]) = true := by
  decide +kernel

theorem w566_ok4_0 : (keeps w566.S4 [.r8, .r9, .r13, .r15] && w566.S4.reg .rax == some (.load 4 1048 8) && w566.S4.reg
    .rbx == some (.bin .add .W64 (.lit 88) (.reg .rbx)) && w566.S4.reg .rcx == some (.lit 0) && w566.S4.reg .rdx ==
    some (.lit 8) && w566.S4.reg .rsi == some (.lit 0) && w566.S4.reg .rdi == some (.load 0 40 8) && w566.S4.reg .rsp
    == some (.ptr 0 16) && w566.S4.reg .r10 == some (.bin .add .W64 (.reg .r10) (.lit 1)) && w566.S4.reg .r11 == some
    (.load 3 0 8) && w566.S4.reg .r12 == some (.bin .add .W64 (.load 0 160 8) (.bin .shl .W64 (.load 2 0 8) (.lit 4)))
    && loadSym w566.S4.mem 5 80 8 == .load 4 1048 8) = true := by
  decide +kernel

theorem w566_ok4_1 : (loadSym w566.S4.mem 5 72 8 == .load 3 0 8 && loadSym w566.S4.mem 5 64 8 == .bin .add .W64 (.load
    0 160 8) (.bin .shl .W64 (.load 2 0 8) (.lit 4)) && loadSym w566.S4.mem 5 56 8 == .vlane (.un .low .W128 (.reg
    .mm1)) 1 && loadSym w566.S4.mem 5 48 8 == .vlane (.un .low .W128 (.reg .mm1)) 0 && loadSym w566.S4.mem 5 40 8 ==
    .lit 0 && loadSym w566.S4.mem 5 32 8 == .lit 8 && loadSym w566.S4.mem 5 24 8 == .vlane (.un .low .W128 (.reg
    .mm1)) 1 && loadSym w566.S4.mem 5 16 8 == .vlane (.un .low .W128 (.reg .mm1)) 0 && loadSym w566.S4.mem 5 8 8 ==
    .lit 8 && loadSym w566.S4.mem 5 0 8 == .lit 0 && loadSym w566.S4.mem 0 120 8 == .vlane (.un .low .W128 (.reg
    .mm1)) 1 && loadSym w566.S4.mem 0 112 8 == .vlane (.un .low .W128 (.reg .mm1)) 0) = true := by
  decide +kernel

theorem w566_ok4_2 : (loadSym w566.S4.mem 0 488 8 == .vlane (.un .low .W128 (.reg .mm1)) 1 && loadSym w566.S4.mem 0
    480 8 == .vlane (.un .low .W128 (.reg .mm1)) 0 && loadSym w566.S4.mem 0 32 8 == .load 4 1048 8 && writesWithin
    w566.S4 [(0, 32, 40), (0, 112, 128), (0, 480, 496), (5, 0, 88)] && w566.S4.regions == [2464, 1, 8, 8, 1056, 88,
    32, 48]) = true := by
  decide +kernel

theorem w566_ok5_0 : (keeps w566.S5 [.r8, .r13, .r15] && w566.S5.reg .rax == some (.ite (.not (.cmp .ult .W64 (.reg
    .r9) (.load 0 104 8))) (.bin .sub .W64 (.reg .r9) (.load 0 104 8)) (.lit 0)) && w566.S5.reg .rbx == some (.bin
    .add .W64 (.lit 88) (.reg .rbx)) && w566.S5.reg .rcx == some (.load 0 104 8) && w566.S5.reg .rdx == some (.lit 8)
    && w566.S5.reg .rsi == some (.lit 0) && w566.S5.reg .rdi == some (.load 0 40 8) && w566.S5.reg .rsp == some (.ptr
    0 16) && w566.S5.reg .r9 == some (.bin .sub .W64 (.reg .r9) (.load 0 104 8)) && w566.S5.reg .r10 == some (.bin
    .add .W64 (.reg .r10) (.lit 1)) && w566.S5.reg .r11 == some (.load 3 0 8) && w566.S5.reg .r12 == some (.bin .add
    .W64 (.load 0 160 8) (.bin .shl .W64 (.load 2 0 8) (.lit 4)))) = true := by
  decide +kernel

theorem w566_ok5_1 : (loadSym w566.S5.mem 5 80 8 == .load 4 1048 8 && loadSym w566.S5.mem 5 72 8 == .load 3 0 8 &&
    loadSym w566.S5.mem 5 64 8 == .bin .add .W64 (.load 0 160 8) (.bin .shl .W64 (.load 2 0 8) (.lit 4)) && loadSym
    w566.S5.mem 5 56 8 == .vlane (.un .low .W128 (.reg .mm1)) 1 && loadSym w566.S5.mem 5 48 8 == .vlane (.un .low
    .W128 (.reg .mm1)) 0 && loadSym w566.S5.mem 5 40 8 == .lit 0 && loadSym w566.S5.mem 5 32 8 == .lit 8 && loadSym
    w566.S5.mem 5 24 8 == .vlane (.un .low .W128 (.reg .mm1)) 1 && loadSym w566.S5.mem 5 16 8 == .vlane (.un .low
    .W128 (.reg .mm1)) 0 && loadSym w566.S5.mem 5 8 8 == .lit 8 && loadSym w566.S5.mem 5 0 8 == .lit 0 && loadSym
    w566.S5.mem 0 120 8 == .vlane (.un .low .W128 (.reg .mm1)) 1) = true := by
  decide +kernel

theorem w566_ok5_2 : (loadSym w566.S5.mem 0 112 8 == .vlane (.un .low .W128 (.reg .mm1)) 0 && loadSym w566.S5.mem 0
    488 8 == .vlane (.un .low .W128 (.reg .mm1)) 1 && loadSym w566.S5.mem 0 480 8 == .vlane (.un .low .W128 (.reg
    .mm1)) 0 && loadSym w566.S5.mem 0 32 8 == .load 4 1048 8 && writesWithin w566.S5 [(0, 32, 40), (0, 112, 128), (0,
    480, 496), (5, 0, 88)] && w566.S5.regions == [2464, 1, 8, 8, 1056, 88, 32, 48]) = true := by
  decide +kernel

theorem w566_ok6_0 : (keeps w566.S6 [.r8, .r13, .r15] && w566.S6.reg .rax == some (.ptr 0 1240) && w566.S6.reg .rbx ==
    some (.bin .add .W64 (.lit 88) (.reg .rbx)) && w566.S6.reg .rcx == some (.lit 48) && w566.S6.reg .rdx == some
    (.lit 8) && w566.S6.reg .rsi == some (.lit 0) && w566.S6.reg .rdi == some (.load 0 40 8) && w566.S6.reg .rsp ==
    some (.ptr 0 16) && w566.S6.reg .r9 == some (.bin .sub .W64 (.reg .r9) (.load 0 104 8)) && w566.S6.reg .r10 ==
    some (.bin .add .W64 (.reg .r10) (.lit 1)) && w566.S6.reg .r11 == some (.load 3 0 8) && w566.S6.reg .r12 == some
    (.bin .add .W64 (.load 0 160 8) (.bin .shl .W64 (.load 2 0 8) (.lit 4)))) = true := by
  decide +kernel

theorem w566_ok6_1 : (w566.S6.reg .r14 == some (.load 0 1232 8) && loadSym w566.S6.mem 0 416 8 == .load 0 1232 8 &&
    loadSym w566.S6.mem 0 168 8 == .lit 0 && loadSym w566.S6.mem 0 176 8 == .lit 48 && loadSym w566.S6.mem 0 408 8 ==
    .bin .add .W64 (.lit 8) (.load 0 1224 8) && loadSym w566.S6.mem 0 392 8 == .load 0 1224 8 && loadSym w566.S6.mem 0
    600 8 == .load 7 40 8 && loadSym w566.S6.mem 0 592 8 == .load 7 32 8 && loadSym w566.S6.mem 0 584 8 == .load 7 24
    8 && loadSym w566.S6.mem 0 576 8 == .load 7 16 8 && loadSym w566.S6.mem 0 568 8 == .load 7 8 8 && loadSym
    w566.S6.mem 0 560 8 == .load 7 0 8) = true := by
  decide +kernel

theorem w566_ok6_2 : (loadSym w566.S6.mem 0 616 8 == .lit 0 && loadSym w566.S6.mem 0 608 8 == .lit 0 && loadSym
    w566.S6.mem 0 152 8 == .load 7 40 8 && loadSym w566.S6.mem 0 144 8 == .load 7 32 8 && loadSym w566.S6.mem 0 136 8
    == .load 7 24 8 && loadSym w566.S6.mem 0 128 8 == .load 7 16 8 && loadSym w566.S6.mem 0 120 8 == .load 7 8 8 &&
    loadSym w566.S6.mem 0 112 8 == .load 7 0 8 && loadSym w566.S6.mem 0 384 8 == .load 0 312 8 && loadSym w566.S6.mem
    5 80 8 == .load 4 1048 8 && loadSym w566.S6.mem 5 72 8 == .load 3 0 8 && loadSym w566.S6.mem 5 64 8 == .bin .add
    .W64 (.load 0 160 8) (.bin .shl .W64 (.load 2 0 8) (.lit 4))) = true := by
  decide +kernel

theorem w566_ok6_3 : (loadSym w566.S6.mem 5 56 8 == .vlane (.un .low .W128 (.reg .mm1)) 1 && loadSym w566.S6.mem 5 48
    8 == .vlane (.un .low .W128 (.reg .mm1)) 0 && loadSym w566.S6.mem 5 40 8 == .lit 0 && loadSym w566.S6.mem 5 32 8
    == .lit 8 && loadSym w566.S6.mem 5 24 8 == .vlane (.un .low .W128 (.reg .mm1)) 1 && loadSym w566.S6.mem 5 16 8 ==
    .vlane (.un .low .W128 (.reg .mm1)) 0 && loadSym w566.S6.mem 5 8 8 == .lit 8 && loadSym w566.S6.mem 5 0 8 == .lit
    0 && loadSym w566.S6.mem 0 488 8 == .vlane (.un .low .W128 (.reg .mm1)) 1 && loadSym w566.S6.mem 0 480 8 == .vlane
    (.un .low .W128 (.reg .mm1)) 0 && loadSym w566.S6.mem 0 32 8 == .load 4 1048 8 && writesWithin w566.S6 [(0, 32,
    40), (0, 112, 160), (0, 168, 184), (0, 384, 400), (0, 408, 424), (0, 480, 496), (0, 560, 624), (5, 0, 88)]) = true
    := by
  decide +kernel

theorem w566_ok6_4 : (w566.S6.regions == [2464, 1, 8, 8, 1056, 88, 32, 48]) = true := by
  decide +kernel

theorem w566_ok7_0 : (keeps w566.S7 [.rbx, .r8, .r9, .r10, .r13] && w566.S7.reg .rax == some (.lit 8) && w566.S7.reg
    .rcx == some (.load 6 24 8) && w566.S7.reg .rdx == some (.load 6 16 8) && w566.S7.reg .rsi == some (.lit 5) &&
    w566.S7.reg .rdi == some (.ptr 0 528) && w566.S7.reg .rsp == some (.ptr 0 8) && w566.S7.reg .r11 == some (.load 3
    0 8) && w566.S7.reg .r12 == some (.load 2 0 8) && w566.S7.reg .r14 == some (.bin .shl .W64 (.reg .r14) (.lit 4))
    && w566.S7.reg .r15 == some (.load 0 80 8) && loadSym w566.S7.mem 0 8 8 == .retAddr) = true := by
  decide +kernel

theorem w566_ok7_1 : (loadSym w566.S7.mem 0 72 8 == .load 3 0 8 && loadSym w566.S7.mem 0 48 8 == .reg .r10 && loadSym
    w566.S7.mem 0 96 8 == .load 6 24 8 && loadSym w566.S7.mem 0 64 8 == .load 6 16 8 && loadSym w566.S7.mem 0 568 8 ==
    .lit 0 && loadSym w566.S7.mem 0 560 8 == .lit 8 && loadSym w566.S7.mem 0 552 8 == .vlane (.un .low .W128 (.reg
    .mm1)) 1 && loadSym w566.S7.mem 0 544 8 == .vlane (.un .low .W128 (.reg .mm1)) 0 && loadSym w566.S7.mem 0 536 8 ==
    .lit 8 && loadSym w566.S7.mem 0 584 8 == .vlane (.un .low .W128 (.reg .mm1)) 1 && loadSym w566.S7.mem 0 576 8 ==
    .vlane (.un .low .W128 (.reg .mm1)) 0 && loadSym w566.S7.mem 0 528 8 == .lit 0) = true := by
  decide +kernel

theorem w566_ok7_2 : (loadSym w566.S7.mem 0 32 8 == .load 4 1048 8 && writesWithin w566.S7 [(0, 8, 16), (0, 32, 40),
    (0, 48, 56), (0, 64, 80), (0, 96, 104), (0, 528, 592)] && w566.S7.regions == [2464, 1, 8, 8, 1056, 88, 32, 48]) =
    true := by
  decide +kernel

theorem w609_ok0 : (keeps w609.S0 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12] && w609.S0.reg .rcx == some (.load 1
    8 8) && w609.S0.reg .rdx == some (.load 1 0 8) && w609.S0.reg .rsi == some (.lit 13) && w609.S0.reg .rdi == some
    (.ptr 0 528) && w609.S0.reg .rsp == some (.ptr 0 8) && w609.S0.reg .r13 == some (.load 1 0 8) && w609.S0.reg .r14
    == some (.load 1 8 8) && w609.S0.reg .r15 == some (.ptr 0 528) && loadSym w609.S0.mem 0 8 8 == .retAddr &&
    writesWithin w609.S0 [(0, 8, 16)] && w609.S0.regions == [2464, 16]) = true := by
  decide +kernel

theorem w617_ok0 : (keeps w617.S0 [.rax, .rbx, .rbp, .r9, .r10, .r11, .r12, .r13, .r14] && w617.S0.reg .rcx == some
    (.reg .r13) && w617.S0.reg .rdx == some (.lit 12) && w617.S0.reg .rsi == some (.lit 5) && w617.S0.reg .rdi == some
    (.ptr 0 528) && w617.S0.reg .rsp == some (.ptr 0 8) && w617.S0.reg .r8 == some (.reg .r14) && w617.S0.reg .r15 ==
    some (.ptr 0 528) && loadSym w617.S0.mem 0 8 8 == .retAddr && writesWithin w617.S0 [(0, 8, 16)] && w617.S0.regions
    == [2464]) = true := by
  decide +kernel

theorem w623_ok0 : (keeps w623.S0 [.rax, .rbx, .rbp, .r9, .r10, .r11, .r12, .r13, .r14] && w623.S0.reg .rcx == some
    (.load 0 64 8) && w623.S0.reg .rdx == some (.lit 13) && w623.S0.reg .rsi == some (.lit 5) && w623.S0.reg .rdi ==
    some (.ptr 0 528) && w623.S0.reg .rsp == some (.ptr 0 8) && w623.S0.reg .r8 == some (.load 0 96 8) && w623.S0.reg
    .r15 == some (.ptr 0 528) && loadSym w623.S0.mem 0 8 8 == .retAddr && writesWithin w623.S0 [(0, 8, 16)] &&
    w623.S0.regions == [2464]) = true := by
  decide +kernel

theorem w629_ok0_0 : (keeps w629.S0 [.rbp, .r13] && w629.S0.reg .rax == some (.load 0 32 8) && w629.S0.reg .rbx ==
    some (.bin .add .W64 (.lit 88) (.reg .rbx)) && w629.S0.reg .rcx == some (.load 0 568 8) && w629.S0.reg .rdx ==
    some (.load 0 536 8) && w629.S0.reg .rsi == some (.load 0 528 8) && w629.S0.reg .rdi == some (.load 0 40 8) &&
    w629.S0.reg .rsp == some (.ptr 0 16) && w629.S0.reg .r8 == some (.load 0 56 8) && w629.S0.reg .r9 == some (.load 0
    88 8) && w629.S0.reg .r10 == some (.bin .add .W64 (.load 0 48 8) (.lit 1)) && w629.S0.reg .r11 == some (.load 0 72
    8)) = true := by
  decide +kernel

theorem w629_ok0_1 : (w629.S0.reg .r12 == some (.bin .add .W64 (.load 0 160 8) (.bin .shl .W64 (.reg .r12) (.lit 4)))
    && w629.S0.reg .r14 == some (.reg .rbp) && w629.S0.reg .r15 == some (.ptr 0 528) && loadSym w629.S0.mem 1 80 8 ==
    .load 0 32 8 && loadSym w629.S0.mem 1 72 8 == .load 0 72 8 && loadSym w629.S0.mem 1 64 8 == .bin .add .W64 (.load
    0 160 8) (.bin .shl .W64 (.reg .r12) (.lit 4)) && loadSym w629.S0.mem 1 56 8 == .load 0 584 8 && loadSym
    w629.S0.mem 1 48 8 == .load 0 576 8 && loadSym w629.S0.mem 1 40 8 == .load 0 568 8 && loadSym w629.S0.mem 1 32 8
    == .load 0 560 8 && loadSym w629.S0.mem 1 24 8 == .load 0 552 8 && loadSym w629.S0.mem 1 16 8 == .load 0 544 8) =
    true := by
  decide +kernel

theorem w629_ok0_2 : (loadSym w629.S0.mem 1 8 8 == .load 0 536 8 && loadSym w629.S0.mem 1 0 8 == .load 0 528 8 &&
    loadSym w629.S0.mem 0 488 8 == .load 0 584 8 && loadSym w629.S0.mem 0 480 8 == .load 0 576 8 && loadSym
    w629.S0.mem 0 120 8 == .load 0 552 8 && loadSym w629.S0.mem 0 112 8 == .load 0 544 8 && writesWithin w629.S0 [(0,
    112, 128), (0, 480, 496), (1, 0, 88)] && w629.S0.regions == [2464, 88, 48]) = true := by
  decide +kernel

theorem w629_ok1_0 : (keeps w629.S1 [.rbp, .r13] && w629.S1.reg .rax == some (.ite (.not (.cmp .ult .W64 (.load 0 88
    8) (.load 0 104 8))) (.bin .sub .W64 (.load 0 88 8) (.load 0 104 8)) (.lit 0)) && w629.S1.reg .rbx == some (.bin
    .add .W64 (.lit 88) (.reg .rbx)) && w629.S1.reg .rcx == some (.load 0 104 8) && w629.S1.reg .rdx == some (.load 0
    536 8) && w629.S1.reg .rsi == some (.load 0 528 8) && w629.S1.reg .rdi == some (.load 0 40 8) && w629.S1.reg .rsp
    == some (.ptr 0 16) && w629.S1.reg .r8 == some (.load 0 56 8) && w629.S1.reg .r9 == some (.bin .sub .W64 (.load 0
    88 8) (.load 0 104 8)) && w629.S1.reg .r10 == some (.bin .add .W64 (.load 0 48 8) (.lit 1)) && w629.S1.reg .r11 ==
    some (.load 0 72 8)) = true := by
  decide +kernel

theorem w629_ok1_1 : (w629.S1.reg .r12 == some (.bin .add .W64 (.load 0 160 8) (.bin .shl .W64 (.reg .r12) (.lit 4)))
    && w629.S1.reg .r14 == some (.reg .rbp) && w629.S1.reg .r15 == some (.ptr 0 528) && loadSym w629.S1.mem 1 80 8 ==
    .load 0 32 8 && loadSym w629.S1.mem 1 72 8 == .load 0 72 8 && loadSym w629.S1.mem 1 64 8 == .bin .add .W64 (.load
    0 160 8) (.bin .shl .W64 (.reg .r12) (.lit 4)) && loadSym w629.S1.mem 1 56 8 == .load 0 584 8 && loadSym
    w629.S1.mem 1 48 8 == .load 0 576 8 && loadSym w629.S1.mem 1 40 8 == .load 0 568 8 && loadSym w629.S1.mem 1 32 8
    == .load 0 560 8 && loadSym w629.S1.mem 1 24 8 == .load 0 552 8 && loadSym w629.S1.mem 1 16 8 == .load 0 544 8) =
    true := by
  decide +kernel

theorem w629_ok1_2 : (loadSym w629.S1.mem 1 8 8 == .load 0 536 8 && loadSym w629.S1.mem 1 0 8 == .load 0 528 8 &&
    loadSym w629.S1.mem 0 488 8 == .load 0 584 8 && loadSym w629.S1.mem 0 480 8 == .load 0 576 8 && loadSym
    w629.S1.mem 0 120 8 == .load 0 552 8 && loadSym w629.S1.mem 0 112 8 == .load 0 544 8 && writesWithin w629.S1 [(0,
    112, 128), (0, 480, 496), (1, 0, 88)] && w629.S1.regions == [2464, 88, 48]) = true := by
  decide +kernel

theorem w629_ok2_0 : (keeps w629.S2 [.rbp, .r13] && w629.S2.reg .rax == some (.ptr 0 1240) && w629.S2.reg .rbx == some
    (.bin .add .W64 (.lit 88) (.reg .rbx)) && w629.S2.reg .rcx == some (.lit 48) && w629.S2.reg .rdx == some (.load 0
    536 8) && w629.S2.reg .rsi == some (.load 0 528 8) && w629.S2.reg .rdi == some (.load 0 40 8) && w629.S2.reg .rsp
    == some (.ptr 0 16) && w629.S2.reg .r8 == some (.load 0 56 8) && w629.S2.reg .r9 == some (.bin .sub .W64 (.load 0
    88 8) (.load 0 104 8)) && w629.S2.reg .r10 == some (.bin .add .W64 (.load 0 48 8) (.lit 1)) && w629.S2.reg .r11 ==
    some (.load 0 72 8)) = true := by
  decide +kernel

theorem w629_ok2_1 : (w629.S2.reg .r12 == some (.bin .add .W64 (.load 0 160 8) (.bin .shl .W64 (.reg .r12) (.lit 4)))
    && w629.S2.reg .r14 == some (.load 0 1232 8) && w629.S2.reg .r15 == some (.ptr 0 528) && loadSym w629.S2.mem 0 416
    8 == .load 0 1232 8 && loadSym w629.S2.mem 0 168 8 == .lit 0 && loadSym w629.S2.mem 0 176 8 == .lit 48 && loadSym
    w629.S2.mem 0 408 8 == .bin .add .W64 (.lit 8) (.load 0 1224 8) && loadSym w629.S2.mem 0 392 8 == .load 0 1224 8
    && loadSym w629.S2.mem 0 600 8 == .load 2 40 8 && loadSym w629.S2.mem 0 592 8 == .load 2 32 8 && loadSym
    w629.S2.mem 0 584 8 == .load 2 24 8 && loadSym w629.S2.mem 0 576 8 == .load 2 16 8) = true := by
  decide +kernel

theorem w629_ok2_2 : (loadSym w629.S2.mem 0 568 8 == .load 2 8 8 && loadSym w629.S2.mem 0 560 8 == .load 2 0 8 &&
    loadSym w629.S2.mem 0 616 8 == .lit 0 && loadSym w629.S2.mem 0 608 8 == .lit 0 && loadSym w629.S2.mem 0 152 8 ==
    .load 2 40 8 && loadSym w629.S2.mem 0 144 8 == .load 2 32 8 && loadSym w629.S2.mem 0 136 8 == .load 2 24 8 &&
    loadSym w629.S2.mem 0 128 8 == .load 2 16 8 && loadSym w629.S2.mem 0 120 8 == .load 2 8 8 && loadSym w629.S2.mem 0
    112 8 == .load 2 0 8 && loadSym w629.S2.mem 0 384 8 == .load 0 312 8 && loadSym w629.S2.mem 1 80 8 == .load 0 32
    8) = true := by
  decide +kernel

theorem w629_ok2_3 : (loadSym w629.S2.mem 1 72 8 == .load 0 72 8 && loadSym w629.S2.mem 1 64 8 == .bin .add .W64
    (.load 0 160 8) (.bin .shl .W64 (.reg .r12) (.lit 4)) && loadSym w629.S2.mem 1 56 8 == .load 0 584 8 && loadSym
    w629.S2.mem 1 48 8 == .load 0 576 8 && loadSym w629.S2.mem 1 40 8 == .load 0 568 8 && loadSym w629.S2.mem 1 32 8
    == .load 0 560 8 && loadSym w629.S2.mem 1 24 8 == .load 0 552 8 && loadSym w629.S2.mem 1 16 8 == .load 0 544 8 &&
    loadSym w629.S2.mem 1 8 8 == .load 0 536 8 && loadSym w629.S2.mem 1 0 8 == .load 0 528 8 && loadSym w629.S2.mem 0
    488 8 == .load 0 584 8 && loadSym w629.S2.mem 0 480 8 == .load 0 576 8) = true := by
  decide +kernel

theorem w629_ok2_4 : (writesWithin w629.S2 [(0, 112, 160), (0, 168, 184), (0, 384, 400), (0, 408, 424), (0, 480, 496),
    (0, 560, 624), (1, 0, 88)] && w629.S2.regions == [2464, 88, 48]) = true := by
  decide +kernel

end

end X86.Pilot.Prove2WalksE
