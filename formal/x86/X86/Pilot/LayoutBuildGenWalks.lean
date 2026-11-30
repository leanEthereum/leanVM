module

public import X86.Spec.Kit
public import X86.Code.F.Layout_build
public import X86.Code.F.New_call_10
public import X86.Code.F.New_call_11
public import X86.Code.F.New_call_16
public import X86.Code.F.New_call_19
public import X86.Code.F.New_call_21
public import X86.Code.F.New_call_40
public import X86.Code.F.New_call_7
public import X86.Code.F.New_call_8
public import X86.Code.F.New_call_9
public meta import X86.Code.F.Layout_build
public meta import X86.Sym

/-!
# The walks of `Layout_build`, generated

Written by `scripts/walkgen.py Layout_build`: a draft for a pilot's walks module. Walk `wI` starts at directive `I`;
the cuts are the loop heads, the divisions, the frame's restores and joins. Region 0 is the stack: 760 bytes up to the
return address's end, RSP at its offset in each walk. Further regions are the aliases each walk's accesses need.
-/

namespace X86.Pilot.LayoutBuildGenWalks

open X86.Sym X86.Code.F.Layout_build

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry; regions 1 at `.reg .rdx`, 2 at `.reg .rsi`. -/
def S0 : SState := ((init [760, 248, 24] [(.rsp, .ptr 0 752)]).withAlias (.reg .rdx) 1 0).withAlias (.reg .rsi) 2 0
/-- Walk `w28` from directive 28, `movq %rbx, %rdi`. -/
def S28 : SState := init [760] [(.rsp, .ptr 0 8)]
/-- Walk `w43` from directive 43, `movq %rbx, 384(%rsp)`; regions 1 at `.reg .r13`. -/
def S43 : SState := (init [760, 112] [(.rsp, .ptr 0 8)]).withAlias (.reg .r13) 1 0
/-- Walk `w60` from directive 60, `movq %rax, %rbp`. -/
def S60 : SState := init [760] [(.rsp, .ptr 0 8)]
/-- Walk `w77` from directive 77, `movq 88(%r13), %r14`; regions 1 at `.reg .r13`. -/
def S77 : SState := (init [760, 96] [(.rsp, .ptr 0 8)]).withAlias (.reg .r13) 1 0
/-- Walk `w93` from directive 93, `movq %rax, %r10`. -/
def S93 : SState := init [760] [(.rsp, .ptr 0 8)]
/-- Walk `w106` from directive 106, `.LLayout_build_15:`; regions 1 at `.reg .rax` -8. -/
def S106 : SState := (init [760, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .rax) 1 8
/-- Walk `w124` from directive 124, `.LLayout_build_19:`; regions 1 at `.reg .r13`. -/
def S124 : SState := (init [760, 160] [(.rsp, .ptr 0 8)]).withAlias (.reg .r13) 1 0
/-- Walk `w130` from directive 130, `.LLayout_build_21:`; regions 1 at `.bin .add .W64 (.reg .rbx) (.reg .r9)`, 2
at `.reg .r13`, 3 at `.bin .add .W64 (.reg .r10) (.reg .r9)`. -/
def S130 : SState := (((init [760, 8, 160, 16] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg .rbx) (.reg .r9)) 1
    0).withAlias (.reg .r13) 2 0).withAlias (.bin .add .W64 (.reg .r10) (.reg .r9)) 3 0
/-- Walk `w159` from directive 159, `movq 56(%rsp), %r9`; regions 1 at `.load 0 64 8`, 2 at `.load 0 72 8`. -/
def S159 : SState := ((init [760, 80, 200] [(.rbx, .ptr 0 608), (.rsp, .ptr 0 8)]).withAlias (.load 0 64 8) 1
    0).withAlias (.load 0 72 8) 2 0
/-- Walk `w173` from directive 173, `.LLayout_build_27:`; regions 1 at `.reg .rdi` -8, 2 at `.reg .r9`, 3 at
`.load 0 72 8`. -/
def S173 : SState := (((init [760, 16, 80, 200] [(.rbx, .ptr 0 608), (.rsp, .ptr 0 8)]).withAlias (.reg .rdi) 1
    8).withAlias (.reg .r9) 2 0).withAlias (.load 0 72 8) 3 0
/-- Walk `w200` from directive 200, `.LLayout_build_33:`; regions 1 at `.bin .add .W64 (.reg .r9) (.bin .shl .W64
(.bin .add .W64 (.lit 66) (.ite (.not (.cmp .ult .W64 (.reg .rsi) (.lit 15))) (.bin .add .W64 (.reg .rsi)
(.lit 50)) (.reg .rsi))) (.lit 4))`, 2 at `.reg .r8`. -/
def S200 : SState := ((init [760, 16, 200] [(.rbx, .ptr 0 608), (.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg
    .r9) (.bin .shl .W64 (.bin .add .W64 (.lit 66) (.ite (.not (.cmp .ult .W64 (.reg .rsi) (.lit 15))) (.bin .add .W64
    (.reg .rsi) (.lit 50)) (.reg .rsi))) (.lit 4))) 1 0).withAlias (.reg .r8) 2 0
/-- Walk `w241` from directive 241, `movq %rax, %rcx`. -/
def S241 : SState := init [760] [(.rsp, .ptr 0 8)]
/-- Walk `w262` from directive 262, `testq %r14, %r14`. -/
def S262 : SState := init [760] [(.rsp, .ptr 0 8)]
/-- Walk `w267` from directive 267, `movq %r15, 184(%rsp)`. -/
def S267 : SState := init [760] [(.rsp, .ptr 0 8)]
/-- Walk `w281` from directive 281, `.LLayout_build_44:`. -/
def S281 : SState := init [760] [(.rsp, .ptr 0 8)]
/-- Walk `w293` from directive 293, `vmovups 376(%rsp), %xmm0`. -/
def S293 : SState := init [760] [(.rsp, .ptr 0 8)]
/-- Walk `w314` from directive 314, `.LLayout_build_45:`; regions 1 at `.bin .add .W64 (.ptr 0 8) (.reg .rax)`, 2
at `.bin .add .W64 (.bin .mul .W64 (.reg .rax) (.lit 8)) (.label
".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.8")`, 3 at `.bin .add .W64 (.bin .mul .W64 (.reg .rax) (.lit 8))
(.label ".Lanon.3825c34f5a8ce124acc549245dc313b3.9")`, 4 at `.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg
.rax) (.lit 8))`. -/
def S314 : SState := ((((init [760, 153, 8, 8, 113] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.ptr 0 8) (.reg
    .rax)) 1 0).withAlias (.bin .add .W64 (.bin .mul .W64 (.reg .rax) (.lit 8)) (.label
    ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.8" )) 2 0).withAlias (.bin .add .W64 (.bin .mul .W64 (.reg .rax) (.lit
    8)) (.label ".Lanon.3825c34f5a8ce124acc549245dc313b3.9" )) 3 0).withAlias (.bin .add .W64 (.reg .r13) (.bin .mul
    .W64 (.reg .rax) (.lit 8))) 4 0
/-- Walk `w347` from directive 347, `movq 656(%rsp), %rcx`. -/
def S347 : SState := init [760] [(.rsp, .ptr 0 8)]
/-- Walk `w353` from directive 353, `.LLayout_build_92:`; regions 1 at `.bin .add .W64 (.reg .rcx) (.bin .mul .W64
(.bin .add .W64 (.un (.zext .W8) .W32 (.reg .r14)) (.bin .mul .W64 (.un (.zext .W8) .W32 (.reg .r14)) (.lit
2))) (.lit 8))`, 2 at `.bin .add .W64 (.un (.zext .W8) .W32 (.reg .r14)) (.label
".Lswitch.table._RNvNtNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu6layout5build")`. -/
def S353 : SState := ((init [760, 24, 1] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg .rcx) (.bin .mul .W64
    (.bin .add .W64 (.un (.zext .W8) .W32 (.reg .r14)) (.bin .mul .W64 (.un (.zext .W8) .W32 (.reg .r14)) (.lit 2)))
    (.lit 8))) 1 0).withAlias (.bin .add .W64 (.un (.zext .W8) .W32 (.reg .r14)) (.label
    ".Lswitch.table._RNvNtNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu6layout5build" )) 2 0
/-- Walk `w360` from directive 360, `movq %rax, 264(%rsp,%rsi,8)`; regions 1 at `.bin .add .W64 (.ptr 0 8) (.bin
.mul .W64 (.reg .rsi) (.lit 8))`, 2 at `.bin .add .W64 (.ptr 0 8) (.bin .mul .W64 (.reg .rbx) (.lit 8))`, 3 at
`.bin .add .W64 (.ptr 0 8) (.reg .rsi)`. -/
def S360 : SState := (((init [760, 272, 440, 106] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.ptr 0 8) (.bin .mul
    .W64 (.reg .rsi) (.lit 8))) 1 0).withAlias (.bin .add .W64 (.ptr 0 8) (.bin .mul .W64 (.reg .rbx) (.lit 8))) 2
    0).withAlias (.bin .add .W64 (.ptr 0 8) (.reg .rsi)) 3 0
/-- Walk `w393` from directive 393, `testq %rax, %rax`. -/
def S393 : SState := init [760] [(.rsp, .ptr 0 8)]
/-- Walk `w402` from directive 402, `.LLayout_build_97:`; regions 1 at `.reg .r12` -16. -/
def S402 : SState := (init [760, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .r12) 1 16
/-- Walk `w419` from directive 419, `testq %rax, %rax`; regions 1 at `.reg .r12` -16. -/
def S419 : SState := (init [760, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .r12) 1 16
/-- Walk `w449` from directive 449, `.LLayout_build_104:`; regions 1 at `.reg .r14`, 2 at `.reg .rdx`. -/
def S449 : SState := ((init [760, 16, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .r14) 1 0).withAlias (.reg .rdx) 2 0
/-- Walk `w472` from directive 472, `.LLayout_build_111:`; regions 1 at `.reg .r14`, 2 at `.bin .add .W64 (.load 1
8 8) (.bin .shl .W64 (.load 1 16 8) (.lit 4))`. -/
def S472 : SState := ((init [760, 24, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .r14) 1 0).withAlias (.bin .add .W64
    (.load 1 8 8) (.bin .shl .W64 (.load 1 16 8) (.lit 4))) 2 0
/-- Walk `w482` from directive 482, `.LLayout_build_113:`; regions 1 at `.reg .r14`, 2 at `.bin .add .W64 (.load 1
8 8) (.bin .shl .W64 (.reg .r15) (.lit 4))`. -/
def S482 : SState := ((init [760, 24, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .r14) 1 0).withAlias (.bin .add .W64
    (.load 1 8 8) (.bin .shl .W64 (.reg .r15) (.lit 4))) 2 0
/-- Walk `w529` from directive 529, `movq %r12, %rbx`. -/
def S529 : SState := init [760] [(.rsp, .ptr 0 8)]
/-- Walk `w533` from directive 533, `.LLayout_build_116:`; regions 1 at `.reg .rbx` -8. -/
def S533 : SState := (init [760, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .rbx) 1 8
/-- Walk `w538` from directive 538, `movq 16(%rsp), %rax`. -/
def S538 : SState := init [760] [(.rsp, .ptr 0 8)]
/-- Walk `w546` from directive 546, `cmpq $0, 392(%rsp)`. -/
def S546 : SState := init [760] [(.rsp, .ptr 0 8)]
/-- Walk `w550` from directive 550, `.LLayout_build_121:`. -/
def S550 : SState := init [760] [(.rsp, .ptr 0 8)]
/-- Walk `w562` from directive 562, `.LLayout_build_50:`. -/
def S562 : SState := init [760] [(.rsp, .ptr 0 8)]
/-- Walk `w568` from directive 568, `.LLayout_build_51:`; regions 1 at `.bin .add .W64 (.ptr 0 8) (.reg .rax)`. -/
def S568 : SState := (init [760, 440] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.ptr 0 8) (.reg .rax)) 1 0
/-- Walk `w575` from directive 575, `.LLayout_build_62:`; regions 1 at `.bin .add .W64 (.ptr 0 8) (.reg .rsi)`. -/
def S575 : SState := (init [760, 440] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.ptr 0 8) (.reg .rsi)) 1 0
/-- Walk `w588` from directive 588, `.LLayout_build_55:`; regions 1 at `.bin .add .W64 (.ptr 0 8) (.bin .mul .W64
(.reg .rax) (.lit 8))`. -/
def S588 : SState := (init [760, 440] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.ptr 0 8) (.bin .mul .W64 (.reg
    .rax) (.lit 8))) 1 0
/-- Walk `w612` from directive 612, `.LLayout_build_58:`; regions 1 at `.reg .rax`, 2 at `.bin .add .W64 (.ptr 0
8) (.reg .rsi)`, 3 at `.load 2 264 8`, 4 at `.reg .rdx`, 5 at `.load 3 0 8`, 6 at `.reg .rcx`. -/
def S612 : SState := ((((((init [760, 16, 272, 8, 16, 16, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .rax) 1 0).withAlias
    (.bin .add .W64 (.ptr 0 8) (.reg .rsi)) 2 0).withAlias (.load 2 264 8) 3 0).withAlias (.reg .rdx) 4 0).withAlias
    (.load 3 0 8) 5 0).withAlias (.reg .rcx) 6 0
/-- Walk `w629` from directive 629, `.LLayout_build_65:`; regions 1 at `.bin .add .W64 (.ptr 0 8) (.bin .mul .W64
(.reg .r9) (.lit 8))`. -/
def S629 : SState := (init [760, 248] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.ptr 0 8) (.bin .mul .W64 (.reg
    .r9) (.lit 8))) 1 0
/-- Walk `w649` from directive 649, `.LLayout_build_67:`; regions 1 at `.bin .add .W64 (.ptr 0 8) (.reg .rsi)`, 2
at `.bin .add .W64 (.ptr 0 8) (.bin .mul .W64 (.reg .rsi) (.lit 2))`. -/
def S649 : SState := ((init [760, 416, 152] [(.r14, .ptr 0 376), (.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.ptr 0
    8) (.reg .rsi)) 1 0).withAlias (.bin .add .W64 (.ptr 0 8) (.bin .mul .W64 (.reg .rsi) (.lit 2))) 2 0
/-- Walk `w658` from directive 658, `cmpq $1, %rdx`; regions 1 at `.bin .add .W64 (.ptr 0 8) (.bin .mul .W64 (.reg
.rsi) (.lit 4))`. -/
def S658 : SState := (init [760, 296] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.ptr 0 8) (.bin .mul .W64 (.reg
    .rsi) (.lit 4))) 1 0
/-- Walk `w676` from directive 676, `.LLayout_build_70:`; regions 1 at `.bin .add .W64 (.ptr 0 8) (.reg .rcx)`. -/
def S676 : SState := (init [760, 440] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.ptr 0 8) (.reg .rcx)) 1 0
/-- Walk `w708` from directive 708, `movq 56(%rsp), %r15`; regions 1 at `.load 0 64 8`. -/
def S708 : SState := (init [760, 64] [(.r13, .ptr 0 440), (.rbx, .ptr 0 272), (.rsp, .ptr 0 8)]).withAlias (.load 0 64
    8) 1 0
/-- Walk `w722` from directive 722, `movq 32(%rsp), %rdx`; regions 1 at `.reg .r15`. -/
def S722 : SState := (init [760, 80] [(.r13, .ptr 0 440), (.rbx, .ptr 0 272), (.rsp, .ptr 0 8)]).withAlias (.reg .r15)
    1 0
/-- Walk `w761` from directive 761, `testq %rax, %rax`. -/
def S761 : SState := init [760] [(.rsp, .ptr 0 8)]
/-- Walk `w781` from directive 781, `movq %rbx, 152(%rsp)`. -/
def S781 : SState := init [760] [(.r14, .ptr 0 272), (.rsp, .ptr 0 8)]
/-- Walk `w794` from directive 794, `movq 144(%rsp), %rbx`; regions 1 at `.load 0 584 8`. -/
def S794 : SState := (init [760, 48] [(.r14, .ptr 0 272), (.rsp, .ptr 0 8)]).withAlias (.load 0 584 8) 1 0
/-- Walk `w799` from directive 799, `.LLayout_build_79:`; regions 1 at `.reg .r12` -8, 2 at `.load 0 584 8`. -/
def S799 : SState := ((init [760, 16, 48] [(.rsp, .ptr 0 8)]).withAlias (.reg .r12) 1 8).withAlias (.load 0 584 8) 2 0
/-- Walk `w804` from directive 804, `.LLayout_build_81:`; regions 1 at `.load 0 584 8`. -/
def S804 : SState := (init [760, 48] [(.rsp, .ptr 0 8)]).withAlias (.load 0 584 8) 1 0
/-- Walk `w813` from directive 813, `.LLayout_build_84:`; regions 1 at `.load 0 584 8`. -/
def S813 : SState := (init [760, 48] [(.rsp, .ptr 0 8)]).withAlias (.load 0 584 8) 1 0
/-- Walk `w818` from directive 818, `.LLayout_build_86:`; regions 1 at `.load 0 584 8`. -/
def S818 : SState := (init [760, 48] [(.rsp, .ptr 0 8)]).withAlias (.load 0 584 8) 1 0
/-- Walk `w823` from directive 823, `.LLayout_build_88:`; regions 1 at `.load 0 584 8`. -/
def S823 : SState := (init [760, 48] [(.rsp, .ptr 0 8)]).withAlias (.load 0 584 8) 1 0
/-- Walk `w839` from directive 839, `movq %r15, 256(%rbx)`; regions 1 at `.reg .rbx`. -/
def S839 : SState := (init [760, 288] [(.rsp, .ptr 0 8)]).withAlias (.reg .rbx) 1 0
/-- Walk `w848` from directive 848, `.LLayout_build_90:`. -/
def S848 : SState := init [760] [(.rsp, .ptr 0 8)]

sym_walk w0 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 0 S0
sym_walk w28 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 28 S28
sym_walk w43 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 43 S43
sym_walk w60 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 60 S60
sym_walk w77 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 77 S77
sym_walk w93 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 93 S93
sym_walk w106 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 106 S106
sym_walk w124 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 124 S124
sym_walk w130 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 130 S130
sym_walk w159 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 159 S159
sym_walk w173 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 173 S173
sym_walk w200 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 200 S200
sym_walk w241 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 241 S241
sym_walk w262 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 262 S262
sym_walk w267 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 267 S267
sym_walk w281 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 281 S281
sym_walk w293 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 293 S293
sym_walk w314 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 314 S314
sym_walk w347 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 347 S347
sym_walk w353 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 353 S353
sym_walk w360 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 360 S360
sym_walk w393 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 393 S393
sym_walk w402 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 402 S402
sym_walk w419 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 419 S419
sym_walk w449 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 449 S449
sym_walk w472 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 472 S472
sym_walk w482 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 482 S482
sym_walk w529 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 529 S529
sym_walk w533 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 533 S533
sym_walk w538 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 538 S538
sym_walk w546 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 546 S546
sym_walk w550 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 550 S550
sym_walk w562 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 562 S562
sym_walk w568 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 568 S568
sym_walk w575 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 575 S575
sym_walk w588 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 588 S588
sym_walk w612 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 612 S612
sym_walk w629 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 629 S629
sym_walk w649 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 649 S649
sym_walk w658 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 658 S658
sym_walk w676 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 676 S676
sym_walk w708 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 708 S708
sym_walk w722 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 722 S722
sym_walk w761 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 761 S761
sym_walk w781 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 781 S781
sym_walk w794 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 794 S794
sym_walk w799 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 799 S799
sym_walk w804 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 804 S804
sym_walk w813 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 813 S813
sym_walk w818 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 818 S818
sym_walk w823 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 823 S823
sym_walk w839 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 839 S839
sym_walk w848 := run code jumps [106, 124, 130, 173, 200, 314, 353, 359, 402, 449, 472, 533, 568, 575, 588, 612, 629,
    649, 657, 676, 799] 848 S848

theorem w0_ok : (keeps w0.S0 [.rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w0.S0.reg .rax == some (.lit 4294967297) && w0.S0.reg .rdx == some (.load 1 240 8) &&
    w0.S0.reg .rsp == some (.ptr 0 8) && w0.S0.reg .r14 == some (.reg .rdx) &&
    loadSym w0.S0.mem 0 704 8 == .reg .rbx && loadSym w0.S0.mem 0 712 8 == .reg .r12 &&
    loadSym w0.S0.mem 0 720 8 == .reg .r13 && loadSym w0.S0.mem 0 728 8 == .reg .r14 &&
    loadSym w0.S0.mem 0 736 8 == .reg .r15 && loadSym w0.S0.mem 0 744 8 == .reg .rbp &&
    writesWithin w0.S0 [(0, 704, 752)] && w0.S0.regions == [760, 248, 24] &&
    keeps w0.S1 [.rcx, .r8, .r9, .r10, .r11, .r12] && w0.S1.reg .rax == some (.lit 8) &&
    w0.S1.reg .rdx == some (.ptr 0 272) &&
w0.S1.reg .rsi == some (.un .trunc .W32 (.label
      X86.Code.F.New_call_40.sym
      )) && w0.S1.reg .rdi == some (.lit 0) && w0.S1.reg .rbp == some (.lit 9223372036854775800) &&
    w0.S1.reg .rsp == some (.ptr 0 0) && w0.S1.reg .r13 == some (.reg .rcx) && w0.S1.reg .r14 == some (.reg .rdx) &&
    w0.S1.reg .r15 == some (.reg .rdi) && loadSym w0.S1.mem 0 0 8 == .retAddr &&
    loadSym w0.S1.mem 0 272 8 == .lit 8 && loadSym w0.S1.mem 0 384 8 == .lit 8 &&
    loadSym w0.S1.mem 0 376 8 == .lit 0 && loadSym w0.S1.mem 0 24 8 == .reg .rsi &&
    loadSym w0.S1.mem 0 600 8 == .load 1 24 8 && loadSym w0.S1.mem 0 704 8 == .reg .rbx &&
    loadSym w0.S1.mem 0 712 8 == .reg .r12 && loadSym w0.S1.mem 0 720 8 == .reg .r13 &&
    loadSym w0.S1.mem 0 728 8 == .reg .r14 && loadSym w0.S1.mem 0 736 8 == .reg .r15 &&
    loadSym w0.S1.mem 0 744 8 == .reg .rbp &&
    writesWithin w0.S1 [(0, 0, 8), (0, 24, 32), (0, 272, 280), (0, 376, 392), (0, 600, 608), (0, 704, 752)] &&
    w0.S1.regions == [760, 248, 24] && keeps w0.S2 [.rcx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12] &&
    w0.S2.reg .rax == some (.load 1 24 8) && w0.S2.reg .rdx == some (.load 1 240 8) &&
    w0.S2.reg .rsp == some (.ptr 0 0) && w0.S2.reg .r13 == some (.reg .rcx) && w0.S2.reg .r14 == some (.reg .rdx) &&
    w0.S2.reg .r15 == some (.reg .rdi) && loadSym w0.S2.mem 0 0 8 == .retAddr &&
    loadSym w0.S2.mem 0 24 8 == .reg .rsi && loadSym w0.S2.mem 0 600 8 == .load 1 24 8 &&
    loadSym w0.S2.mem 0 704 8 == .reg .rbx && loadSym w0.S2.mem 0 712 8 == .reg .r12 &&
    loadSym w0.S2.mem 0 720 8 == .reg .r13 && loadSym w0.S2.mem 0 728 8 == .reg .r14 &&
    loadSym w0.S2.mem 0 736 8 == .reg .r15 && loadSym w0.S2.mem 0 744 8 == .reg .rbp &&
    writesWithin w0.S2 [(0, 0, 8), (0, 24, 32), (0, 600, 608), (0, 704, 752)] &&
    w0.S2.regions == [760, 248, 24]) = true := by
  decide +kernel

theorem w28_ok : (keeps w28.S0 [.rax, .rbx, .rcx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w28.S0.reg .rdx == some (.ptr 0 272) &&
w28.S0.reg .rsi == some (.un .trunc .W32 (.label
      X86.Code.F.New_call_40.sym
      )) && w28.S0.reg .rdi == some (.reg .rbx) && w28.S0.reg .rbp == some (.lit 9223372036854775800) &&
    w28.S0.reg .rsp == some (.ptr 0 0) && loadSym w28.S0.mem 0 0 8 == .retAddr &&
    loadSym w28.S0.mem 0 272 8 == .reg .rax && loadSym w28.S0.mem 0 384 8 == .reg .rax &&
    loadSym w28.S0.mem 0 376 8 == .reg .rbx && writesWithin w28.S0 [(0, 0, 8), (0, 272, 280), (0, 376, 392)] &&
    w28.S0.regions == [760] && csOk w28.S1 && keeps w28.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w28.S1.reg .rdi == some (.reg .rbx) && w28.S1.reg .rsp == some (.ptr 0 8) && w28.S1.mem == [] &&
    w28.S1.regions == [760]) = true := by
  decide +kernel

theorem w43_ok : (keeps w43.S0 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w43.S0.reg .rsp == some (.ptr 0 8) && loadSym w43.S0.mem 0 440 8 == .lit 0 &&
    loadSym w43.S0.mem 0 392 8 == .reg .rbx && writesWithin w43.S0 [(0, 392, 400), (0, 440, 448)] &&
    w43.S0.regions == [760, 112] && keeps w43.S1 [.rbx, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w43.S1.reg .rax == some (.ptr 0 440) && w43.S1.reg .rdx == some (.ptr 0 272) &&
w43.S1.reg .rsi == some (.un .trunc .W32 (.label
      X86.Code.F.New_call_21.sym
      )) && w43.S1.reg .rbp == some (.lit 8) && w43.S1.reg .rsp == some (.ptr 0 0) &&
    loadSym w43.S1.mem 0 0 8 == .retAddr && loadSym w43.S1.mem 0 280 8 == .lit 8 &&
    loadSym w43.S1.mem 0 272 8 == .ptr 0 440 && loadSym w43.S1.mem 0 72 8 == .reg .r14 &&
    loadSym w43.S1.mem 0 240 8 == .lit 0 && loadSym w43.S1.mem 0 440 8 == .lit 0 &&
    loadSym w43.S1.mem 0 392 8 == .reg .rbx &&
    writesWithin w43.S1 [(0, 0, 8), (0, 72, 80), (0, 240, 248), (0, 272, 288), (0, 392, 400), (0, 440, 448)] &&
    w43.S1.regions == [760, 112] && keeps w43.S2 [.rbx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w43.S2.reg .rsi == some (.lit 8) && w43.S2.reg .rsp == some (.ptr 0 0) && loadSym w43.S2.mem 0 0 8 == .retAddr &&
    loadSym w43.S2.mem 0 440 8 == .lit 0 && loadSym w43.S2.mem 0 392 8 == .reg .rbx &&
    writesWithin w43.S2 [(0, 0, 8), (0, 392, 400), (0, 440, 448)] && w43.S2.regions == [760, 112]) = true := by
  decide +kernel

theorem w60_ok : (keeps w60.S0 [.rbx, .rcx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w60.S0.reg .rax == some (.ptr 0 440) && w60.S0.reg .rdx == some (.ptr 0 272) &&
w60.S0.reg .rsi == some (.un .trunc .W32 (.label
      X86.Code.F.New_call_21.sym
      )) && w60.S0.reg .rdi == some (.reg .r12) && w60.S0.reg .rbp == some (.reg .rax) &&
    w60.S0.reg .rsp == some (.ptr 0 0) && loadSym w60.S0.mem 0 0 8 == .retAddr &&
    loadSym w60.S0.mem 0 280 8 == .reg .rax && loadSym w60.S0.mem 0 272 8 == .ptr 0 440 &&
    loadSym w60.S0.mem 0 72 8 == .reg .r14 && loadSym w60.S0.mem 0 240 8 == .reg .r12 &&
    writesWithin w60.S0 [(0, 0, 8), (0, 72, 80), (0, 240, 248), (0, 272, 288)] && w60.S0.regions == [760] &&
    keeps w60.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w60.S1.reg .rbp == some (.reg .rax) && w60.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym w60.S1.mem 0 240 8 == .reg .r12 && writesWithin w60.S1 [(0, 240, 248)] &&
    w60.S1.regions == [760]) = true := by
  decide +kernel

theorem w77_ok : (keeps w77.S0 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
w77.S0.reg .rax == some (.bin .merge .W8 (.bin .shr .W64 (.load 1 88 8) (.lit 60)) (.ite (.not (.cmp .eq .W64 (.bin
      .shr .W64 (.load 1 88 8) (.lit 60)) (.lit 0))) (.lit 1) (.lit 0))) &&
    w77.S0.reg .rdi == some (.bin .shl .W64 (.load 1 88 8) (.lit 4)) && w77.S0.reg .rsp == some (.ptr 0 8) &&
    w77.S0.reg .r14 == some (.load 1 88 8) && w77.S0.mem == [] && w77.S0.regions == [760, 96] &&
    keeps w77.S1 [.rbp, .r8, .r9, .r12, .r13, .r15] && w77.S1.reg .rax == some (.lit 30) &&
    w77.S1.reg .rbx == some (.load 1 80 8) && w77.S1.reg .rcx == some (.lit 1) &&
    w77.S1.reg .rdx == some (.reg .r12) && w77.S1.reg .rsi == some (.reg .rbp) &&
    w77.S1.reg .rdi == some (.bin .shl .W64 (.load 1 88 8) (.lit 4)) && w77.S1.reg .rsp == some (.ptr 0 8) &&
    w77.S1.reg .r10 == some (.lit 8) && w77.S1.reg .r11 == some (.lit 0) && w77.S1.reg .r14 == some (.load 1 88 8) &&
    loadSym w77.S1.mem 0 216 8 == .bin .add .W64 (.lit 56) (.load 0 72 8) && loadSym w77.S1.mem 0 32 8 == .lit 0 &&
    writesWithin w77.S1 [(0, 32, 40), (0, 216, 224)] && w77.S1.regions == [760, 96] &&
    keeps w77.S2 [.rdx, .rsi, .rbp, .r8, .r9, .r12, .r13, .r15] && w77.S2.reg .rax == some (.lit 16) &&
    w77.S2.reg .rbx == some (.load 1 80 8) && w77.S2.reg .rcx == some (.load 1 88 8) &&
    w77.S2.reg .rdi == some (.bin .shl .W64 (.load 1 88 8) (.lit 4)) && w77.S2.reg .rsp == some (.ptr 0 8) &&
    w77.S2.reg .r10 == some (.lit 8) && w77.S2.reg .r11 == some (.lit 0) && w77.S2.reg .r14 == some (.load 1 88 8) &&
    w77.S2.mem == [] && w77.S2.regions == [760, 96] &&
    keeps w77.S3 [.rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
w77.S3.reg .rax == some (.bin .merge .W8 (.bin .shr .W64 (.load 1 88 8) (.lit 60)) (.ite (.not (.cmp .eq .W64 (.bin
      .shr .W64 (.load 1 88 8) (.lit 60)) (.lit 0))) (.lit 1) (.lit 0))) && w77.S3.reg .rbx == some (.load 1 80 8) &&
    w77.S3.reg .rsi == some (.lit 8) && w77.S3.reg .rdi == some (.bin .shl .W64 (.load 1 88 8) (.lit 4)) &&
    w77.S3.reg .rsp == some (.ptr 0 0) && w77.S3.reg .r14 == some (.load 1 88 8) &&
    loadSym w77.S3.mem 0 0 8 == .retAddr && writesWithin w77.S3 [(0, 0, 8)] &&
    w77.S3.regions == [760, 96]) = true := by
  decide +kernel

theorem w93_ok : (csOk w93.S0 && keeps w93.S0 [.rdi, .r8, .r9] && w93.S0.reg .rax == some (.lit 30) &&
    w93.S0.reg .rcx == some (.lit 1) && w93.S0.reg .rdx == some (.reg .r12) && w93.S0.reg .rsi == some (.reg .rbp) &&
    w93.S0.reg .rsp == some (.ptr 0 8) && w93.S0.reg .r10 == some (.reg .rax) &&
    w93.S0.reg .r11 == some (.reg .r14) && loadSym w93.S0.mem 0 216 8 == .bin .add .W64 (.lit 56) (.load 0 72 8) &&
    loadSym w93.S0.mem 0 32 8 == .lit 0 && writesWithin w93.S0 [(0, 32, 40), (0, 216, 224)] &&
    w93.S0.regions == [760] && csOk w93.S1 && keeps w93.S1 [.rdx, .rsi, .rdi, .r8, .r9] &&
    w93.S1.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 8)) && w93.S1.reg .rcx == some (.reg .r14) &&
    w93.S1.reg .rsp == some (.ptr 0 8) && w93.S1.reg .r10 == some (.reg .rax) &&
    w93.S1.reg .r11 == some (.reg .r14) && w93.S1.mem == [] && w93.S1.regions == [760] && csOk w93.S2 &&
    keeps w93.S2 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9] && w93.S2.reg .rsp == some (.ptr 0 8) &&
    w93.S2.reg .r10 == some (.reg .rax) && w93.S2.reg .r11 == some (.reg .r14) && w93.S2.mem == [] &&
    w93.S2.regions == [760]) = true := by
  decide +kernel

theorem w106_ok : (csOk w106.S0 && keeps w106.S0 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w106.S0.reg .rax == some (.bin .add .W64 (.lit 16) (.reg .rax)) &&
    w106.S0.reg .rcx == some (.bin .sub .W64 (.reg .rcx) (.lit 1)) && w106.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym w106.S0.mem 1 8 8 == .lit 0 && loadSym w106.S0.mem 1 0 8 == .lit 8 &&
    writesWithin w106.S0 [(1, 0, 16)] && w106.S0.regions == [760, 16] && csOk w106.S1 &&
    keeps w106.S1 [.rdi, .r8, .r9, .r10, .r11] && w106.S1.reg .rax == some (.lit 30) &&
    w106.S1.reg .rcx == some (.lit 1) && w106.S1.reg .rdx == some (.reg .r12) &&
    w106.S1.reg .rsi == some (.reg .rbp) && w106.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym w106.S1.mem 0 216 8 == .bin .add .W64 (.lit 56) (.load 0 72 8) &&
    loadSym w106.S1.mem 0 32 8 == .reg .r14 && loadSym w106.S1.mem 1 8 8 == .lit 0 &&
    loadSym w106.S1.mem 1 0 8 == .lit 8 && writesWithin w106.S1 [(0, 32, 40), (0, 216, 224), (1, 0, 16)] &&
    w106.S1.regions == [760, 16]) = true := by
  decide +kernel

theorem w124_ok : (csOk w124.S0 && keeps w124.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w124.S0.reg .rax == some (.bin .sub .W64 (.reg .rax) (.lit 1)) && w124.S0.reg .rsp == some (.ptr 0 8) &&
    w124.S0.mem == [] && w124.S0.regions == [760, 160] &&
    keeps w124.S1 [.rcx, .rdx, .r8, .r9, .r10, .r11, .r13, .r14, .r15] && w124.S1.reg .rax == some (.lit 25) &&
    w124.S1.reg .rbx == some (.ptr 0 608) &&
    w124.S1.reg .rsi == some (.bin .shl .W64 (.lit 25) (.bin .and .W32 (.load 1 152 8) (.lit 63))) &&
    w124.S1.reg .rdi == some (.ptr 0 608) &&
    w124.S1.reg .rbp == some (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.load 1 152 8) (.lit 63))) &&
    w124.S1.reg .rsp == some (.ptr 0 0) && w124.S1.reg .r12 == some (.bin .and .W32 (.load 1 152 8) (.lit 63)) &&
    loadSym w124.S1.mem 0 0 8 == .retAddr && loadSym w124.S1.mem 0 64 8 == .reg .r10 &&
    loadSym w124.S1.mem 0 584 8 == .reg .r15 && loadSym w124.S1.mem 0 576 8 == .reg .r12 &&
    loadSym w124.S1.mem 0 568 8 == .reg .rbp && loadSym w124.S1.mem 0 560 8 == .reg .r11 &&
    writesWithin w124.S1 [(0, 0, 8), (0, 64, 72), (0, 560, 592)] && w124.S1.regions == [760, 160] && csOk w124.S2 &&
    keeps w124.S2 [.rax, .rcx, .rdx, .rsi, .r10, .r11] &&
    w124.S2.reg .rdi == some (.bin .shl .W64 (.reg .rcx) (.reg .rax)) && w124.S2.reg .rsp == some (.ptr 0 8) &&
    w124.S2.reg .r8 == some (.reg .r14) && w124.S2.reg .r9 == some (.lit 0) && w124.S2.mem == [] &&
    w124.S2.regions == [760, 160]) = true := by
  decide +kernel

theorem w130_ok : (csOk w130.S0 && keeps w130.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r10, .r11] &&
    w130.S0.reg .rsp == some (.ptr 0 8) && w130.S0.reg .r8 == some (.bin .sub .W64 (.reg .r8) (.lit 1)) &&
    w130.S0.reg .r9 == some (.bin .add .W64 (.lit 16) (.reg .r9)) && w130.S0.mem == [] &&
    w130.S0.regions == [760, 8, 160, 16] && csOk w130.S1 && keeps w130.S1 [.rcx, .rdx, .rsi, .rdi, .r10, .r11] &&
    w130.S1.reg .rax == some (.bin .sub .W64 (.reg .rax) (.lit 1)) && w130.S1.reg .rsp == some (.ptr 0 8) &&
    w130.S1.reg .r8 == some (.bin .sub .W64 (.reg .r8) (.lit 1)) &&
    w130.S1.reg .r9 == some (.bin .add .W64 (.lit 16) (.reg .r9)) && w130.S1.mem == [] &&
    w130.S1.regions == [760, 8, 160, 16] && keeps w130.S2 [.rcx, .rdx, .r10, .r11, .r13, .r14, .r15] &&
    w130.S2.reg .rax == some (.lit 25) && w130.S2.reg .rbx == some (.ptr 0 608) &&
    w130.S2.reg .rsi == some (.bin .shl .W64 (.lit 25) (.bin .and .W32 (.load 2 152 8) (.lit 63))) &&
    w130.S2.reg .rdi == some (.ptr 0 608) &&
    w130.S2.reg .rbp == some (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.load 2 152 8) (.lit 63))) &&
    w130.S2.reg .rsp == some (.ptr 0 0) && w130.S2.reg .r8 == some (.bin .sub .W64 (.reg .r8) (.lit 1)) &&
    w130.S2.reg .r9 == some (.bin .add .W64 (.lit 16) (.reg .r9)) &&
    w130.S2.reg .r12 == some (.bin .and .W32 (.load 2 152 8) (.lit 63)) && loadSym w130.S2.mem 0 0 8 == .retAddr &&
    loadSym w130.S2.mem 0 64 8 == .reg .r10 && loadSym w130.S2.mem 0 584 8 == .reg .r15 &&
    loadSym w130.S2.mem 0 576 8 == .reg .r12 && loadSym w130.S2.mem 0 568 8 == .reg .rbp &&
    loadSym w130.S2.mem 0 560 8 == .reg .r11 && writesWithin w130.S2 [(0, 0, 8), (0, 64, 72), (0, 560, 592)] &&
    w130.S2.regions == [760, 8, 160, 16] && csOk w130.S3 &&
    keeps w130.S3 [.rax, .rcx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w130.S3.reg .rdx == some (.bin .sub .W64 (.reg .rdx) (.reg .rdi)) && w130.S3.reg .rsp == some (.ptr 0 8) &&
    w130.S3.mem == [] && w130.S3.regions == [760, 8, 160, 16] && csOk w130.S4 &&
    keeps w130.S4 [.rax, .rcx, .rdi, .r10, .r11] &&
    w130.S4.reg .rdx == some (.bin .sub .W64 (.reg .rdx) (.reg .rdi)) &&
    w130.S4.reg .rsi == some (.bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.reg .rdi) (.lit 8))) &&
    w130.S4.reg .rsp == some (.ptr 0 8) && w130.S4.reg .r8 == some (.bin .sub .W64 (.reg .r8) (.lit 1)) &&
    w130.S4.reg .r9 == some (.bin .add .W64 (.lit 16) (.reg .r9)) && loadSym w130.S4.mem 3 8 8 == .reg .rdi &&
    loadSym w130.S4.mem 3 0 8 == .reg .rsi && writesWithin w130.S4 [(3, 0, 16)] &&
    w130.S4.regions == [760, 8, 160, 16] && csOk w130.S5 && keeps w130.S5 [.rcx, .rdi, .r10, .r11] &&
    w130.S5.reg .rax == some (.bin .sub .W64 (.reg .rax) (.lit 1)) &&
    w130.S5.reg .rdx == some (.bin .sub .W64 (.reg .rdx) (.reg .rdi)) &&
    w130.S5.reg .rsi == some (.bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.reg .rdi) (.lit 8))) &&
    w130.S5.reg .rsp == some (.ptr 0 8) && w130.S5.reg .r8 == some (.bin .sub .W64 (.reg .r8) (.lit 1)) &&
    w130.S5.reg .r9 == some (.bin .add .W64 (.lit 16) (.reg .r9)) && loadSym w130.S5.mem 3 8 8 == .reg .rdi &&
    loadSym w130.S5.mem 3 0 8 == .reg .rsi && writesWithin w130.S5 [(3, 0, 16)] &&
    w130.S5.regions == [760, 8, 160, 16] && keeps w130.S6 [.rcx, .r10, .r11, .r13, .r14, .r15] &&
    w130.S6.reg .rax == some (.lit 25) && w130.S6.reg .rbx == some (.ptr 0 608) &&
    w130.S6.reg .rdx == some (.bin .sub .W64 (.reg .rdx) (.reg .rdi)) &&
    w130.S6.reg .rsi == some (.bin .shl .W64 (.lit 25) (.bin .and .W32 (.load 2 152 8) (.lit 63))) &&
    w130.S6.reg .rdi == some (.ptr 0 608) &&
    w130.S6.reg .rbp == some (.bin .shl .W64 (.lit 1) (.bin .and .W32 (.load 2 152 8) (.lit 63))) &&
    w130.S6.reg .rsp == some (.ptr 0 0) && w130.S6.reg .r8 == some (.bin .sub .W64 (.reg .r8) (.lit 1)) &&
    w130.S6.reg .r9 == some (.bin .add .W64 (.lit 16) (.reg .r9)) &&
    w130.S6.reg .r12 == some (.bin .and .W32 (.load 2 152 8) (.lit 63)) && loadSym w130.S6.mem 0 0 8 == .retAddr &&
    loadSym w130.S6.mem 0 64 8 == .reg .r10 && loadSym w130.S6.mem 0 584 8 == .reg .r15 &&
    loadSym w130.S6.mem 0 576 8 == .reg .r12 && loadSym w130.S6.mem 0 568 8 == .reg .rbp &&
    loadSym w130.S6.mem 0 560 8 == .reg .r11 && loadSym w130.S6.mem 3 8 8 == .reg .rdi &&
    loadSym w130.S6.mem 3 0 8 == .reg .rsi &&
    writesWithin w130.S6 [(0, 0, 8), (0, 64, 72), (0, 560, 592), (3, 0, 16)] &&
    w130.S6.regions == [760, 8, 160, 16]) = true := by
  decide +kernel

theorem w159_ok : (keeps w159.S0 [.rdx, .rsi, .rdi, .rbp, .r8, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w159.S0.reg .rax == some (.un .neg .W64 (.reg .rbp)) && w159.S0.reg .rbx == some (.ptr 0 608) &&
    w159.S0.reg .rcx == some (.bin .and .W64 (.load 0 624 8) (.un .neg .W64 (.reg .rbp))) &&
    w159.S0.reg .rsp == some (.ptr 0 8) && w159.S0.reg .r9 == some (.load 0 64 8) && w159.S0.mem == [] &&
    w159.S0.regions == [760, 80, 200] && keeps w159.S1 [.rsi, .rdi, .rbp, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w159.S1.reg .rax == some (.un .neg .W64 (.reg .rbp)) && w159.S1.reg .rbx == some (.ptr 0 608) &&
    w159.S1.reg .rcx == some (.bin .sub .W64 (.load 1 72 8) (.bin .shl .W64 (.lit 50) (.reg .r12))) &&
    w159.S1.reg .rdx == some (.bin .shl .W64 (.lit 50) (.reg .r12)) && w159.S1.reg .rsp == some (.ptr 0 8) &&
    w159.S1.reg .r8 == some (.load 0 72 8) && w159.S1.reg .r9 == some (.load 0 64 8) && w159.S1.mem == [] &&
    w159.S1.regions == [760, 80, 200] && keeps w159.S2 [.rbp, .r10, .r11, .r13] &&
    w159.S2.reg .rax == some (.load 0 72 8) && w159.S2.reg .rbx == some (.load 2 192 8) &&
    w159.S2.reg .rcx == some (.lit 8) && w159.S2.reg .rdx == some (.ptr 0 272) &&
w159.S2.reg .rsi == some (.un .trunc .W32 (.label
      X86.Code.F.New_call_19.sym
      )) && w159.S2.reg .rsp == some (.ptr 0 0) && w159.S2.reg .r8 == some (.load 0 72 8) &&
    w159.S2.reg .r9 == some (.load 0 64 8) && w159.S2.reg .r12 == some (.load 0 24 8) &&
    loadSym w159.S2.mem 0 0 8 == .retAddr && loadSym w159.S2.mem 0 304 8 == .lit 8 &&
    loadSym w159.S2.mem 0 96 8 == .lit 8 && loadSym w159.S2.mem 0 296 8 == .load 0 72 8 &&
    loadSym w159.S2.mem 0 288 8 == .load 0 24 8 && loadSym w159.S2.mem 0 272 8 == .load 2 184 8 &&
    loadSym w159.S2.mem 0 200 8 == .lit 0 && loadSym w159.S2.mem 0 48 8 == .lit 8 &&
    loadSym w159.S2.mem 1 72 8 == .bin .shl .W64 (.lit 50) (.reg .r12) &&
    writesWithin w159.S2 [(0, 0, 8), (0, 48, 56), (0, 96, 104), (0, 200, 208), (0, 272, 312), (1, 72, 80)] &&
    w159.S2.regions == [760, 80, 200] && keeps w159.S3 [.rbp, .r10, .r11, .r13] &&
    w159.S3.reg .rax == some (.lit 8) && w159.S3.reg .rbx == some (.load 2 192 8) &&
    w159.S3.reg .rcx == some (.lit 1337388945343942519) && w159.S3.reg .rdx == some (.load 2 192 8) &&
    w159.S3.reg .rsi == some (.lit 8) && w159.S3.reg .rsp == some (.ptr 0 0) &&
    w159.S3.reg .r8 == some (.load 0 72 8) && w159.S3.reg .r9 == some (.load 0 64 8) &&
    w159.S3.reg .r12 == some (.load 2 184 8) && loadSym w159.S3.mem 0 0 8 == .retAddr &&
    loadSym w159.S3.mem 0 48 8 == .lit 8 && loadSym w159.S3.mem 1 72 8 == .bin .shl .W64 (.lit 50) (.reg .r12) &&
    writesWithin w159.S3 [(0, 0, 8), (0, 48, 56), (1, 72, 80)] && w159.S3.regions == [760, 80, 200] &&
    keeps w159.S4 [.rdi, .rbp, .r10, .r11, .r13, .r14, .r15] &&
    w159.S4.reg .rax == some (.bin .mulhi .W64 (.lit 1908283869694091547) (.load 2 192 8)) &&
    w159.S4.reg .rbx == some (.load 2 192 8) && w159.S4.reg .rcx == some (.lit 1337388945343942519) &&
    w159.S4.reg .rdx == some (.load 2 192 8) && w159.S4.reg .rsi == some (.load 1 64 8) &&
    w159.S4.reg .rsp == some (.ptr 0 8) && w159.S4.reg .r8 == some (.load 0 72 8) &&
    w159.S4.reg .r9 == some (.load 0 64 8) && w159.S4.reg .r12 == some (.load 2 184 8) &&
    loadSym w159.S4.mem 1 72 8 == .bin .shl .W64 (.lit 50) (.reg .r12) && writesWithin w159.S4 [(1, 72, 80)] &&
    w159.S4.regions == [760, 80, 200] && keeps w159.S5 [.rdi, .rbp, .r10, .r11, .r12, .r13, .r14, .r15] &&
w159.S5.reg .rax == some (.bin .add .W64 (.load 1 64 8) (.bin .mul .W64 (.bin .shl .W64 (.lit 50) (.reg .r12)) (.lit
      8))) && w159.S5.reg .rbx == some (.ptr 0 608) &&
w159.S5.reg .rcx == some (.bin .and .W64 (.bin .sub .W64 (.load 1 72 8) (.bin .shl .W64 (.lit 50) (.reg .r12))) (.un
      .neg .W64 (.reg .rbp))) && w159.S5.reg .rdx == some (.bin .mul .W64 (.reg .rbp) (.lit 8)) &&
    w159.S5.reg .rsi == some (.lit 0) && w159.S5.reg .rsp == some (.ptr 0 8) &&
    w159.S5.reg .r8 == some (.load 0 72 8) && w159.S5.reg .r9 == some (.load 0 64 8) &&
    loadSym w159.S5.mem 1 72 8 == .bin .shl .W64 (.lit 50) (.reg .r12) && writesWithin w159.S5 [(1, 72, 80)] &&
    w159.S5.regions == [760, 80, 200] && keeps w159.S6 [.rbp, .r10, .r11, .r12, .r13, .r15] &&
    w159.S6.reg .rax == some (.un .neg .W64 (.reg .rbp)) && w159.S6.reg .rbx == some (.ptr 0 608) &&
    w159.S6.reg .rcx == some (.bin .and .W64 (.load 0 624 8) (.un .neg .W64 (.reg .rbp))) &&
    w159.S6.reg .rdx == some (.load 0 616 8) &&
w159.S6.reg .rsi == some (.ite (.not (.cmp .ult .W64 (.reg .r14) (.lit 106))) (.bin .add .W64 (.bin .sub .W64 (.reg
      .r14) (.lit 106)) (.lit 1)) (.bin .add .W64 (.lit 0) (.lit 1))) &&
    w159.S6.reg .rdi == some (.bin .add .W64 (.load 0 64 8) (.lit 1704)) && w159.S6.reg .rsp == some (.ptr 0 8) &&
    w159.S6.reg .r8 == some (.bin .mul .W64 (.reg .rbp) (.lit 8)) && w159.S6.reg .r9 == some (.load 0 64 8) &&
    w159.S6.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.lit 106)) && w159.S6.mem == [] &&
    w159.S6.regions == [760, 80, 200]) = true := by
  decide +kernel

theorem w173_ok : (keeps w173.S0 [.rax, .rcx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w173.S0.reg .rbx == some (.ptr 0 608) && w173.S0.reg .rsi == some (.bin .sub .W64 (.reg .rsi) (.lit 1)) &&
    w173.S0.reg .rsp == some (.ptr 0 8) && w173.S0.mem == [] && w173.S0.regions == [760, 16, 80, 200] &&
    keeps w173.S1 [.rax, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w173.S1.reg .rbx == some (.ptr 0 608) && w173.S1.reg .rcx == some (.bin .sub .W64 (.reg .rcx) (.reg .rbp)) &&
    w173.S1.reg .rdx == some (.bin .add .W64 (.reg .r8) (.reg .rdx)) &&
    w173.S1.reg .rsi == some (.bin .sub .W64 (.reg .rsi) (.lit 1)) &&
    w173.S1.reg .rdi == some (.bin .add .W64 (.lit 16) (.reg .rdi)) && w173.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym w173.S1.mem 1 8 8 == .reg .rbp && loadSym w173.S1.mem 1 0 8 == .reg .rdx &&
    writesWithin w173.S1 [(1, 0, 16)] && w173.S1.regions == [760, 16, 80, 200] &&
    keeps w173.S2 [.rax, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w173.S2.reg .rbx == some (.ptr 0 608) && w173.S2.reg .rcx == some (.bin .sub .W64 (.reg .rcx) (.reg .rbp)) &&
    w173.S2.reg .rdx == some (.bin .add .W64 (.reg .r8) (.reg .rdx)) &&
    w173.S2.reg .rsi == some (.bin .sub .W64 (.reg .rsi) (.lit 1)) &&
    w173.S2.reg .rdi == some (.bin .add .W64 (.lit 16) (.reg .rdi)) && w173.S2.reg .rsp == some (.ptr 0 8) &&
    loadSym w173.S2.mem 1 8 8 == .reg .rbp && loadSym w173.S2.mem 1 0 8 == .reg .rdx &&
    writesWithin w173.S2 [(1, 0, 16)] && w173.S2.regions == [760, 16, 80, 200] &&
    keeps w173.S3 [.rax, .rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15] && w173.S3.reg .rbx == some (.ptr 0 608) &&
    w173.S3.reg .rcx == some (.bin .sub .W64 (.load 2 72 8) (.bin .shl .W64 (.lit 50) (.reg .r12))) &&
    w173.S3.reg .rdx == some (.bin .shl .W64 (.lit 50) (.reg .r12)) &&
    w173.S3.reg .rsi == some (.bin .sub .W64 (.reg .rsi) (.lit 1)) &&
    w173.S3.reg .rdi == some (.bin .add .W64 (.lit 16) (.reg .rdi)) && w173.S3.reg .rsp == some (.ptr 0 8) &&
    w173.S3.reg .r8 == some (.load 0 72 8) && loadSym w173.S3.mem 1 8 8 == .reg .rbp &&
    loadSym w173.S3.mem 1 0 8 == .reg .rdx && writesWithin w173.S3 [(1, 0, 16)] &&
    w173.S3.regions == [760, 16, 80, 200] && keeps w173.S4 [.rbp, .r9, .r10, .r11, .r13] &&
    w173.S4.reg .rax == some (.load 0 72 8) && w173.S4.reg .rbx == some (.load 3 192 8) &&
    w173.S4.reg .rcx == some (.lit 8) && w173.S4.reg .rdx == some (.ptr 0 272) &&
w173.S4.reg .rsi == some (.un .trunc .W32 (.label
      X86.Code.F.New_call_19.sym
      )) && w173.S4.reg .rsp == some (.ptr 0 0) && w173.S4.reg .r8 == some (.load 0 72 8) &&
    w173.S4.reg .r12 == some (.load 0 24 8) && loadSym w173.S4.mem 0 0 8 == .retAddr &&
    loadSym w173.S4.mem 0 304 8 == .lit 8 && loadSym w173.S4.mem 0 96 8 == .lit 8 &&
    loadSym w173.S4.mem 0 296 8 == .load 0 72 8 && loadSym w173.S4.mem 0 288 8 == .load 0 24 8 &&
    loadSym w173.S4.mem 0 272 8 == .load 3 184 8 && loadSym w173.S4.mem 0 200 8 == .lit 0 &&
    loadSym w173.S4.mem 0 48 8 == .lit 8 && loadSym w173.S4.mem 2 72 8 == .bin .shl .W64 (.lit 50) (.reg .r12) &&
    loadSym w173.S4.mem 1 8 8 == .reg .rbp && loadSym w173.S4.mem 1 0 8 == .reg .rdx &&
writesWithin w173.S4 [(0, 0, 8), (0, 48, 56), (0, 96, 104), (0, 200, 208), (0, 272, 312), (1, 0, 16), (2, 72, 80)] &&
    w173.S4.regions == [760, 16, 80, 200] && keeps w173.S5 [.rbp, .r9, .r10, .r11, .r13] &&
    w173.S5.reg .rax == some (.lit 8) && w173.S5.reg .rbx == some (.load 3 192 8) &&
    w173.S5.reg .rcx == some (.lit 1337388945343942519) && w173.S5.reg .rdx == some (.load 3 192 8) &&
    w173.S5.reg .rsi == some (.lit 8) && w173.S5.reg .rsp == some (.ptr 0 0) &&
    w173.S5.reg .r8 == some (.load 0 72 8) && w173.S5.reg .r12 == some (.load 3 184 8) &&
    loadSym w173.S5.mem 0 0 8 == .retAddr && loadSym w173.S5.mem 0 48 8 == .lit 8 &&
    loadSym w173.S5.mem 2 72 8 == .bin .shl .W64 (.lit 50) (.reg .r12) && loadSym w173.S5.mem 1 8 8 == .reg .rbp &&
    loadSym w173.S5.mem 1 0 8 == .reg .rdx &&
    writesWithin w173.S5 [(0, 0, 8), (0, 48, 56), (1, 0, 16), (2, 72, 80)] &&
    w173.S5.regions == [760, 16, 80, 200] && keeps w173.S6 [.rbp, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w173.S6.reg .rax == some (.bin .mulhi .W64 (.lit 1908283869694091547) (.load 3 192 8)) &&
    w173.S6.reg .rbx == some (.load 3 192 8) && w173.S6.reg .rcx == some (.lit 1337388945343942519) &&
    w173.S6.reg .rdx == some (.load 3 192 8) && w173.S6.reg .rsi == some (.load 2 64 8) &&
    w173.S6.reg .rdi == some (.bin .add .W64 (.lit 16) (.reg .rdi)) && w173.S6.reg .rsp == some (.ptr 0 8) &&
    w173.S6.reg .r8 == some (.load 0 72 8) && w173.S6.reg .r12 == some (.load 3 184 8) &&
    loadSym w173.S6.mem 2 72 8 == .bin .shl .W64 (.lit 50) (.reg .r12) && loadSym w173.S6.mem 1 8 8 == .reg .rbp &&
    loadSym w173.S6.mem 1 0 8 == .reg .rdx && writesWithin w173.S6 [(1, 0, 16), (2, 72, 80)] &&
    w173.S6.regions == [760, 16, 80, 200] && keeps w173.S7 [.rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
w173.S7.reg .rax == some (.bin .add .W64 (.load 2 64 8) (.bin .mul .W64 (.bin .shl .W64 (.lit 50) (.reg .r12)) (.lit
      8))) && w173.S7.reg .rbx == some (.ptr 0 608) &&
w173.S7.reg .rcx == some (.bin .and .W64 (.bin .sub .W64 (.load 2 72 8) (.bin .shl .W64 (.lit 50) (.reg .r12))) (.reg
      .rax)) && w173.S7.reg .rdx == some (.bin .mul .W64 (.reg .rbp) (.lit 8)) &&
    w173.S7.reg .rsi == some (.lit 0) && w173.S7.reg .rdi == some (.bin .add .W64 (.lit 16) (.reg .rdi)) &&
    w173.S7.reg .rsp == some (.ptr 0 8) && w173.S7.reg .r8 == some (.load 0 72 8) &&
    loadSym w173.S7.mem 2 72 8 == .bin .shl .W64 (.lit 50) (.reg .r12) && loadSym w173.S7.mem 1 8 8 == .reg .rbp &&
    loadSym w173.S7.mem 1 0 8 == .reg .rdx && writesWithin w173.S7 [(1, 0, 16), (2, 72, 80)] &&
    w173.S7.regions == [760, 16, 80, 200]) = true := by
  decide +kernel

theorem w200_ok : (keeps w200.S0 [.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w200.S0.reg .rbx == some (.ptr 0 608) &&
w200.S0.reg .rsi == some (.bin .add .W64 (.lit 66) (.ite (.not (.cmp .ult .W64 (.reg .rsi) (.lit 15))) (.bin .add .W64
      (.reg .rsi) (.lit 50)) (.reg .rsi))) && w200.S0.reg .rdi == some (.bin .add .W64 (.reg .rsi) (.lit 50)) &&
    w200.S0.reg .rsp == some (.ptr 0 8) && w200.S0.mem == [] && w200.S0.regions == [760, 16, 200] &&
    keeps w200.S1 [.rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w200.S1.reg .rax == some (.bin .add .W64 (.reg .rdx) (.reg .rax)) && w200.S1.reg .rbx == some (.ptr 0 608) &&
    w200.S1.reg .rcx == some (.bin .sub .W64 (.reg .rcx) (.reg .rbp)) &&
    w200.S1.reg .rsi == some (.bin .add .W64 (.reg .rsi) (.lit 1)) &&
    w200.S1.reg .rdi == some (.bin .add .W64 (.reg .rsi) (.lit 1)) && w200.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym w200.S1.mem 1 8 8 == .reg .rbp && loadSym w200.S1.mem 1 0 8 == .reg .rax &&
    writesWithin w200.S1 [(1, 0, 16)] && w200.S1.regions == [760, 16, 200] &&
    keeps w200.S2 [.rbp, .r8, .r9, .r10, .r11, .r13] && w200.S2.reg .rax == some (.load 0 72 8) &&
    w200.S2.reg .rbx == some (.load 2 192 8) && w200.S2.reg .rcx == some (.lit 8) &&
    w200.S2.reg .rdx == some (.ptr 0 272) &&
w200.S2.reg .rsi == some (.un .trunc .W32 (.label
      X86.Code.F.New_call_19.sym
      )) && w200.S2.reg .rsp == some (.ptr 0 0) && w200.S2.reg .r12 == some (.load 0 24 8) &&
    loadSym w200.S2.mem 0 0 8 == .retAddr && loadSym w200.S2.mem 0 304 8 == .lit 8 &&
    loadSym w200.S2.mem 0 96 8 == .lit 8 && loadSym w200.S2.mem 0 296 8 == .load 0 72 8 &&
    loadSym w200.S2.mem 0 288 8 == .load 0 24 8 && loadSym w200.S2.mem 0 272 8 == .load 2 184 8 &&
    loadSym w200.S2.mem 0 200 8 == .lit 0 && loadSym w200.S2.mem 0 48 8 == .lit 8 &&
    loadSym w200.S2.mem 1 8 8 == .reg .rbp && loadSym w200.S2.mem 1 0 8 == .reg .rax &&
    writesWithin w200.S2 [(0, 0, 8), (0, 48, 56), (0, 96, 104), (0, 200, 208), (0, 272, 312), (1, 0, 16)] &&
    w200.S2.regions == [760, 16, 200] && keeps w200.S3 [.rbp, .r8, .r9, .r10, .r11, .r13] &&
    w200.S3.reg .rax == some (.lit 8) && w200.S3.reg .rbx == some (.load 2 192 8) &&
    w200.S3.reg .rcx == some (.lit 1337388945343942519) && w200.S3.reg .rdx == some (.load 2 192 8) &&
    w200.S3.reg .rsi == some (.lit 8) && w200.S3.reg .rsp == some (.ptr 0 0) &&
    w200.S3.reg .r12 == some (.load 2 184 8) && loadSym w200.S3.mem 0 0 8 == .retAddr &&
    loadSym w200.S3.mem 0 48 8 == .lit 8 && loadSym w200.S3.mem 1 8 8 == .reg .rbp &&
    loadSym w200.S3.mem 1 0 8 == .reg .rax && writesWithin w200.S3 [(0, 0, 8), (0, 48, 56), (1, 0, 16)] &&
    w200.S3.regions == [760, 16, 200] && keeps w200.S4 [.rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w200.S4.reg .rax == some (.bin .mulhi .W64 (.lit 1908283869694091547) (.load 2 192 8)) &&
    w200.S4.reg .rbx == some (.load 2 192 8) && w200.S4.reg .rcx == some (.lit 1337388945343942519) &&
    w200.S4.reg .rdx == some (.load 2 192 8) && w200.S4.reg .rsi == some (.bin .add .W64 (.reg .rsi) (.lit 1)) &&
    w200.S4.reg .rdi == some (.bin .add .W64 (.reg .rsi) (.lit 1)) && w200.S4.reg .rsp == some (.ptr 0 8) &&
    w200.S4.reg .r12 == some (.load 2 184 8) && loadSym w200.S4.mem 1 8 8 == .reg .rbp &&
    loadSym w200.S4.mem 1 0 8 == .reg .rax && writesWithin w200.S4 [(1, 0, 16)] &&
    w200.S4.regions == [760, 16, 200]) = true := by
  decide +kernel

theorem w241_ok : (csOk w241.S0 && keeps w241.S0 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w241.S0.reg .rcx == some (.reg .rax) && w241.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym w241.S0.mem 0 200 8 == .reg .r15 && writesWithin w241.S0 [(0, 200, 208)] && w241.S0.regions == [760] &&
    keeps w241.S1 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] && w241.S1.reg .rax == some (.load 0 72 8) &&
    w241.S1.reg .rcx == some (.reg .rax) && w241.S1.reg .rdx == some (.ptr 0 272) &&
w241.S1.reg .rsi == some (.un .trunc .W32 (.label
      X86.Code.F.New_call_19.sym
      )) && w241.S1.reg .rdi == some (.reg .r15) && w241.S1.reg .rsp == some (.ptr 0 0) &&
    w241.S1.reg .r12 == some (.load 0 24 8) && loadSym w241.S1.mem 0 0 8 == .retAddr &&
    loadSym w241.S1.mem 0 304 8 == .reg .rax && loadSym w241.S1.mem 0 96 8 == .reg .rax &&
    loadSym w241.S1.mem 0 296 8 == .load 0 72 8 && loadSym w241.S1.mem 0 288 8 == .load 0 24 8 &&
    loadSym w241.S1.mem 0 280 8 == .reg .r15 && loadSym w241.S1.mem 0 272 8 == .reg .r12 &&
    loadSym w241.S1.mem 0 200 8 == .reg .r15 &&
    writesWithin w241.S1 [(0, 0, 8), (0, 96, 104), (0, 200, 208), (0, 272, 312)] &&
    w241.S1.regions == [760]) = true := by
  decide +kernel

theorem w262_ok : (keeps w262.S0 [.rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w262.S0.reg .rax == some (.load 0 48 8) && w262.S0.reg .rbx == some (.lit 5514788471040) &&
    w262.S0.reg .rdx == some (.ptr 0 272) &&
w262.S0.reg .rsi == some (.un .trunc .W32 (.label
      X86.Code.F.New_call_9.sym
      )) && w262.S0.reg .rdi == some (.bin .shr .W64 (.bin .add .W64 (.reg .r15) (.lit 63)) (.lit 6)) &&
    w262.S0.reg .rsp == some (.ptr 0 0) && loadSym w262.S0.mem 0 0 8 == .retAddr &&
    loadSym w262.S0.mem 0 296 8 == .bin .shr .W64 (.bin .add .W64 (.reg .r15) (.lit 63)) (.lit 6) &&
    loadSym w262.S0.mem 0 288 8 == .reg .r15 && loadSym w262.S0.mem 0 280 8 == .lit 64 &&
    loadSym w262.S0.mem 0 272 8 == .load 0 48 8 && loadSym w262.S0.mem 0 192 8 == .lit 0 &&
    writesWithin w262.S0 [(0, 0, 8), (0, 192, 200), (0, 272, 304)] && w262.S0.regions == [760] && csOk w262.S1 &&
    keeps w262.S1 [.rax, .rcx, .r8, .r9, .r10, .r11] && w262.S1.reg .rdx == some (.reg .r14) &&
    w262.S1.reg .rsi == some (.load 0 96 8) && w262.S1.reg .rdi == some (.load 0 48 8) &&
    w262.S1.reg .rsp == some (.ptr 0 0) && loadSym w262.S1.mem 0 0 8 == .retAddr &&
    loadSym w262.S1.mem 0 192 8 == .lit 0 && writesWithin w262.S1 [(0, 0, 8), (0, 192, 200)] &&
    w262.S1.regions == [760] && csOk w262.S2 && keeps w262.S2 [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11] &&
    w262.S2.reg .rsi == some (.lit 8) && w262.S2.reg .rdi == some (.reg .r14) &&
    w262.S2.reg .rsp == some (.ptr 0 0) && loadSym w262.S2.mem 0 0 8 == .retAddr &&
    writesWithin w262.S2 [(0, 0, 8)] && w262.S2.regions == [760]) = true := by
  decide +kernel

theorem w267_ok : (csOk w267.S0 && keeps w267.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w267.S0.reg .rsp == some (.ptr 0 8) && loadSym w267.S0.mem 0 48 8 == .reg .rax &&
    loadSym w267.S0.mem 0 192 8 == .reg .r15 && writesWithin w267.S0 [(0, 48, 56), (0, 192, 200)] &&
    w267.S0.regions == [760] && keeps w267.S1 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w267.S1.reg .rbx == some (.lit 5514788471040) && w267.S1.reg .rdx == some (.ptr 0 272) &&
w267.S1.reg .rsi == some (.un .trunc .W32 (.label
      X86.Code.F.New_call_9.sym
      )) && w267.S1.reg .rdi == some (.bin .shr .W64 (.bin .add .W64 (.reg .r15) (.lit 63)) (.lit 6)) &&
    w267.S1.reg .rsp == some (.ptr 0 0) && loadSym w267.S1.mem 0 0 8 == .retAddr &&
    loadSym w267.S1.mem 0 296 8 == .bin .shr .W64 (.bin .add .W64 (.reg .r15) (.lit 63)) (.lit 6) &&
    loadSym w267.S1.mem 0 288 8 == .reg .r15 && loadSym w267.S1.mem 0 280 8 == .lit 64 &&
    loadSym w267.S1.mem 0 272 8 == .reg .rax && loadSym w267.S1.mem 0 48 8 == .reg .rax &&
    loadSym w267.S1.mem 0 192 8 == .reg .r15 &&
    writesWithin w267.S1 [(0, 0, 8), (0, 48, 56), (0, 192, 200), (0, 272, 304)] && w267.S1.regions == [760] &&
    csOk w267.S2 && keeps w267.S2 [.rax, .rcx, .r8, .r9, .r10, .r11] && w267.S2.reg .rdx == some (.reg .r14) &&
    w267.S2.reg .rsi == some (.load 0 96 8) && w267.S2.reg .rdi == some (.reg .rax) &&
    w267.S2.reg .rsp == some (.ptr 0 0) && loadSym w267.S2.mem 0 0 8 == .retAddr &&
    loadSym w267.S2.mem 0 48 8 == .reg .rax && loadSym w267.S2.mem 0 192 8 == .reg .r15 &&
    writesWithin w267.S2 [(0, 0, 8), (0, 48, 56), (0, 192, 200)] && w267.S2.regions == [760]) = true := by
  decide +kernel

theorem w281_ok : (keeps w281.S0 [.rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w281.S0.reg .rax == some (.load 0 48 8) && w281.S0.reg .rbx == some (.lit 5514788471040) &&
    w281.S0.reg .rdx == some (.ptr 0 272) &&
w281.S0.reg .rsi == some (.un .trunc .W32 (.label
      X86.Code.F.New_call_9.sym
      )) && w281.S0.reg .rdi == some (.bin .shr .W64 (.bin .add .W64 (.reg .r15) (.lit 63)) (.lit 6)) &&
    w281.S0.reg .rsp == some (.ptr 0 0) && loadSym w281.S0.mem 0 0 8 == .retAddr &&
    loadSym w281.S0.mem 0 296 8 == .bin .shr .W64 (.bin .add .W64 (.reg .r15) (.lit 63)) (.lit 6) &&
    loadSym w281.S0.mem 0 288 8 == .reg .r15 && loadSym w281.S0.mem 0 280 8 == .lit 64 &&
    loadSym w281.S0.mem 0 272 8 == .load 0 48 8 && writesWithin w281.S0 [(0, 0, 8), (0, 272, 304)] &&
    w281.S0.regions == [760]) = true := by
  decide +kernel

theorem w293_ok : (keeps w293.S0 [.rdx, .rsi, .rbp, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w293.S0.reg .rax == some (.lit 0) && w293.S0.reg .rbx == some (.bin .shr .W64 (.reg .rbx) (.lit 32)) &&
    w293.S0.reg .rcx == some (.ptr 0 664) && w293.S0.reg .rdi == some (.lit 1) &&
    w293.S0.reg .rsp == some (.ptr 0 8) && w293.S0.reg .r8 == some (.lit 15) && w293.S0.reg .r9 == some (.lit 40) &&
    loadSym w293.S0.mem 0 40 8 == .reg .r15 && loadSym w293.S0.mem 0 208 8 == .reg .r13 &&
    loadSym w293.S0.mem 0 592 8 == .bin .shr .W64 (.reg .rbx) (.lit 32) && loadSym w293.S0.mem 0 168 8 == .lit 0 &&
    loadSym w293.S0.mem 0 164 2 == .lit 1284 && loadSym w293.S0.mem 0 160 4 == .un .trunc .W32 (.reg .rbx) &&
    loadSym w293.S0.mem 0 140 4 == .un .trunc .W32 (.reg .rbx) && loadSym w293.S0.mem 0 152 8 == .lit 6 &&
    loadSym w293.S0.mem 0 696 8 == .reg .r12 && loadSym w293.S0.mem 0 688 8 == .load 0 392 8 &&
    loadSym w293.S0.mem 0 680 8 == .load 0 384 8 && loadSym w293.S0.mem 0 672 8 == .load 0 72 8 &&
    loadSym w293.S0.mem 0 664 8 == .load 0 216 8 &&
writesWithin w293.S0 [(0, 40, 48), (0, 140, 144), (0, 152, 166), (0, 168, 176), (0, 208, 216), (0, 592, 600), (0, 664,
      704)] && w293.S0.regions == [760]) = true := by
  decide +kernel

theorem w314_ok : (csOk w314.S0 && keeps w314.S0 [.rax, .rdi, .r8, .r9, .r11] &&
    w314.S0.reg .rcx == some (.bin .merge .W8 (.reg .rcx) (.un .trunc .W8 (.load 1 152 1))) &&
    w314.S0.reg .rdx == some (.bin .add .W64 (.load 2 0 8) (.load 3 0 8)) &&
    w314.S0.reg .rsi == some (.load 0 64 8) && w314.S0.reg .rsp == some (.ptr 0 8) &&
    w314.S0.reg .r10 == some (.load 2 0 8) && loadSym w314.S0.mem 0 80 8 == .load 3 0 8 &&
    loadSym w314.S0.mem 0 168 8 == .bin .add .W64 (.reg .rax) (.lit 1) &&
    loadSym w314.S0.mem 0 552 8 == .bin .add .W64 (.reg .rax) (.lit 1) &&
    loadSym w314.S0.mem 0 144 8 == .bin .add .W64 (.reg .rax) (.lit 1) &&
    writesWithin w314.S0 [(0, 80, 88), (0, 144, 152), (0, 168, 176), (0, 552, 560)] &&
    w314.S0.regions == [760, 153, 8, 8, 113] && csOk w314.S1 && keeps w314.S1 [.rax, .rdi, .r8, .r9, .r11] &&
    w314.S1.reg .rcx == some (.bin .merge .W8 (.reg .rcx) (.un .trunc .W8 (.load 1 152 1))) &&
    w314.S1.reg .rdx == some (.bin .add .W64 (.load 2 0 8) (.load 3 0 8)) &&
    w314.S1.reg .rsi == some (.load 0 64 8) && w314.S1.reg .rsp == some (.ptr 0 8) &&
    w314.S1.reg .r10 == some (.load 2 0 8) && loadSym w314.S1.mem 0 80 8 == .load 3 0 8 &&
    loadSym w314.S1.mem 0 168 8 == .bin .add .W64 (.reg .rax) (.lit 1) &&
    loadSym w314.S1.mem 0 552 8 == .bin .add .W64 (.reg .rax) (.lit 1) &&
    loadSym w314.S1.mem 0 144 8 == .bin .add .W64 (.reg .rax) (.lit 1) &&
    writesWithin w314.S1 [(0, 80, 88), (0, 144, 152), (0, 168, 176), (0, 552, 560)] &&
    w314.S1.regions == [760, 153, 8, 8, 113] && keeps w314.S2 [.r8, .r9, .r11, .r13, .r15] &&
w314.S2.reg .rax == some (.bin .shl .W64 (.reg .rdi) (.bin .merge .W8 (.reg .rax) (.un .trunc .W8 (.load 4 112 1))))
      &&
    w314.S2.reg .rbx == some (.un (.zext .W8) .W32 (.bin .merge .W8 (.reg .rcx) (.un .trunc .W8 (.load 1 152 1)))) &&
    w314.S2.reg .rcx == some (.bin .merge .W8 (.reg .rcx) (.un .trunc .W8 (.load 1 152 1))) &&
    w314.S2.reg .rdx == some (.bin .add .W64 (.load 2 0 8) (.load 3 0 8)) &&
    w314.S2.reg .rsi == some (.un (.zext .W8) .W32 (.bin .merge .W8 (.reg .rcx) (.un .trunc .W8 (.load 1 152 1)))) &&
    w314.S2.reg .rdi == some (.ptr 0 400) &&
w314.S2.reg .rbp == some (.ite (.cmp .eq .W8 (.un (.zext .W8) .W32 (.bin .merge .W8 (.reg .rcx) (.un .trunc .W8 (.load
      1 152 1)))) (.lit 5)) (.reg .r8) (.lit 0)) && w314.S2.reg .rsp == some (.ptr 0 0) &&
    w314.S2.reg .r10 == some (.bin .add .W64 (.load 0 64 8) (.bin .shl .W64 (.load 2 0 8) (.lit 4))) &&
w314.S2.reg .r12 == some (.ite (.cmp .eq .W8 (.un (.zext .W8) .W32 (.bin .merge .W8 (.reg .rcx) (.un .trunc .W8 (.load
      1 152 1)))) (.lit 5)) (.reg .r9) (.lit 0)) && w314.S2.reg .r14 == some (.lit 0) &&
    loadSym w314.S2.mem 0 0 8 == .retAddr &&
loadSym w314.S2.mem 0 256 8 == .ite (.cmp .eq .W8 (.un (.zext .W8) .W32 (.bin .merge .W8 (.reg .rcx) (.un .trunc .W8
      (.load 1 152 1)))) (.lit 5)) (.reg .r9) (.lit 0) &&
loadSym w314.S2.mem 0 248 8 == .ite (.cmp .eq .W8 (.un (.zext .W8) .W32 (.bin .merge .W8 (.reg .rcx) (.un .trunc .W8
      (.load 1 152 1)))) (.lit 5)) (.reg .r8) (.lit 0) &&
loadSym w314.S2.mem 0 128 1 == .un (.bytes 0 1) .W64 (.un .trunc .W8 (.un (.zext .W8) .W32 (.bin .merge .W8 (.reg
      .rcx) (.un .trunc .W8 (.load 1 152 1))))) &&
    loadSym w314.S2.mem 0 56 8 == .bin .add .W64 (.load 0 64 8) (.bin .shl .W64 (.load 2 0 8) (.lit 4)) &&
loadSym w314.S2.mem 0 104 8 == .bin .shl .W64 (.reg .rdi) (.bin .merge .W8 (.reg .rax) (.un .trunc .W8 (.load 4 112
      1))) && loadSym w314.S2.mem 0 80 8 == .load 3 0 8 &&
    loadSym w314.S2.mem 0 168 8 == .bin .add .W64 (.reg .rax) (.lit 1) &&
    loadSym w314.S2.mem 0 552 8 == .bin .add .W64 (.reg .rax) (.lit 1) &&
    loadSym w314.S2.mem 0 144 8 == .bin .add .W64 (.reg .rax) (.lit 1) &&
writesWithin w314.S2 [(0, 0, 8), (0, 56, 64), (0, 80, 88), (0, 104, 112), (0, 128, 129), (0, 144, 152), (0, 168, 176),
      (0, 248, 264), (0, 552, 560)] && w314.S2.regions == [760, 153, 8, 8, 113]) = true := by
  decide +kernel

theorem w347_ok : (csOk w347.S0 && keeps w347.S0 [.rdx, .rdi, .r8, .r9, .r10, .r11] &&
    w347.S0.reg .rax == some (.load 0 140 4) && w347.S0.reg .rcx == some (.load 0 664 8) &&
    w347.S0.reg .rsi == some (.lit 0) && w347.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym w347.S0.mem 0 112 4 == .load 0 140 4 &&
    loadSym w347.S0.mem 0 116 2 == .un (.bytes 0 2) .W64 (.un .trunc .W16 (.load 0 592 8)) &&
    writesWithin w347.S0 [(0, 112, 118)] && w347.S0.regions == [760]) = true := by
  decide +kernel

theorem w353_ok : (csOk w353.S0 && keeps w353.S0 [.rcx, .rsi, .r8, .r9, .r10, .r11] &&
    w353.S0.reg .rax == some (.load 1 16 8) && w353.S0.reg .rdx == some (.lit 0) &&
    w353.S0.reg .rdi == some (.un (.zext .W8) .W32 (.load 2 0 1)) && w353.S0.reg .rsp == some (.ptr 0 8) &&
    w353.S0.mem == [] && w353.S0.regions == [760, 24, 1]) = true := by
  decide +kernel

theorem w360_ok : (csOk w360.S0 && keeps w360.S0 [.rcx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w360.S0.reg .rax == some (.load 2 432 8) && w360.S0.reg .rdx == some (.load 0 104 8) &&
    w360.S0.reg .rsp == some (.ptr 0 8) && loadSym w360.S0.mem 0 112 8 == .load 2 432 8 &&
    loadSym w360.S0.mem 0 464 8 == .load 0 296 8 && loadSym w360.S0.mem 0 456 8 == .load 0 288 8 &&
    loadSym w360.S0.mem 0 448 8 == .load 0 280 8 && loadSym w360.S0.mem 0 440 8 == .load 0 272 8 &&
    loadSym w360.S0.mem 0 480 8 == .load 0 312 8 && loadSym w360.S0.mem 0 472 8 == .load 0 304 8 &&
    loadSym w360.S0.mem 1 264 8 == .reg .rax && writesWithin w360.S0 [(0, 112, 120), (0, 440, 488), (1, 264, 272)] &&
    w360.S0.regions == [760, 272, 440, 106] &&
    keeps w360.S1 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
w360.S1.reg .rax == some (.bin .sub .W64 (.load 0 80 8) (.ite (.not (.cmp .ult .W64 (.reg .r12) (.reg .rbp))) (.bin
      .sub .W64 (.reg .r12) (.reg .rbp)) (.lit 0))) &&
    w360.S1.reg .rcx == some (.bin .sub .W64 (.load 0 80 8) (.reg .rbp)) &&
    w360.S1.reg .rdx == some (.load 0 104 8) && w360.S1.reg .rsp == some (.ptr 0 8) &&
    w360.S1.reg .r12 == some (.bin .sub .W64 (.reg .r12) (.reg .rbp)) &&
w360.S1.reg .r14 == some (.ite (.not (.cmp .ult .W64 (.reg .r12) (.reg .rbp))) (.bin .sub .W64 (.reg .r12) (.reg
      .rbp)) (.lit 0)) &&
loadSym w360.S1.mem 0 440 8 == .bin .sub .W64 (.load 0 80 8) (.ite (.not (.cmp .ult .W64 (.reg .r12) (.reg .rbp)))
      (.bin .sub .W64 (.reg .r12) (.reg .rbp)) (.lit 0)) && loadSym w360.S1.mem 0 112 8 == .load 2 432 8 &&
    loadSym w360.S1.mem 0 464 8 == .load 0 296 8 && loadSym w360.S1.mem 0 456 8 == .load 0 288 8 &&
    loadSym w360.S1.mem 0 448 8 == .load 0 280 8 && loadSym w360.S1.mem 0 480 8 == .load 0 312 8 &&
    loadSym w360.S1.mem 0 472 8 == .load 0 304 8 && loadSym w360.S1.mem 1 264 8 == .reg .rax &&
    writesWithin w360.S1 [(0, 112, 120), (0, 440, 488), (1, 264, 272)] && w360.S1.regions == [760, 272, 440, 106] &&
    keeps w360.S2 [.rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
w360.S2.reg .rax == some (.bin .mul .W64 (.bin .shr .W64 (.bin .add .W64 (.load 0 104 8) (.lit 4095)) (.lit 12)) (.lit
      8)) && w360.S2.reg .rbx == some (.bin .shr .W64 (.bin .add .W64 (.load 0 104 8) (.lit 4095)) (.lit 12)) &&
    w360.S2.reg .rcx == some (.bin .sub .W64 (.load 0 80 8) (.reg .rbp)) &&
    w360.S2.reg .rdx == some (.load 0 104 8) && w360.S2.reg .rsi == some (.lit 8) &&
    w360.S2.reg .rsp == some (.ptr 0 0) && w360.S2.reg .r12 == some (.bin .sub .W64 (.reg .r12) (.reg .rbp)) &&
w360.S2.reg .r14 == some (.ite (.not (.cmp .ult .W64 (.reg .r12) (.reg .rbp))) (.bin .sub .W64 (.reg .r12) (.reg
      .rbp)) (.lit 0)) && loadSym w360.S2.mem 0 0 8 == .retAddr &&
    loadSym w360.S2.mem 0 88 8 == .bin .sub .W64 (.load 0 80 8) (.reg .rbp) &&
loadSym w360.S2.mem 0 440 8 == .bin .sub .W64 (.load 0 80 8) (.ite (.not (.cmp .ult .W64 (.reg .r12) (.reg .rbp)))
      (.bin .sub .W64 (.reg .r12) (.reg .rbp)) (.lit 0)) && loadSym w360.S2.mem 0 112 8 == .load 2 432 8 &&
    loadSym w360.S2.mem 0 464 8 == .load 0 296 8 && loadSym w360.S2.mem 0 456 8 == .load 0 288 8 &&
    loadSym w360.S2.mem 0 448 8 == .load 0 280 8 && loadSym w360.S2.mem 0 480 8 == .load 0 312 8 &&
    loadSym w360.S2.mem 0 472 8 == .load 0 304 8 && loadSym w360.S2.mem 1 264 8 == .reg .rax &&
    writesWithin w360.S2 [(0, 0, 8), (0, 88, 96), (0, 112, 120), (0, 440, 488), (1, 264, 272)] &&
    w360.S2.regions == [760, 272, 440, 106] &&
    keeps w360.S3 [.rax, .rbx, .rcx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w360.S3.reg .rsi == some (.bin .add .W64 (.reg .rsi) (.lit 1)) && w360.S3.reg .rsp == some (.ptr 0 8) &&
    w360.S3.reg .r14 == some (.bin .merge .W8 (.reg .r14) (.un .trunc .W8 (.load 3 105 1))) &&
    loadSym w360.S3.mem 1 264 8 == .reg .rax && writesWithin w360.S3 [(1, 264, 272)] &&
    w360.S3.regions == [760, 272, 440, 106]) = true := by
  decide +kernel

theorem w393_ok : (csOk w393.S0 && keeps w393.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w393.S0.reg .rsp == some (.ptr 0 8) && w393.S0.mem == [] && w393.S0.regions == [760] &&
    keeps w393.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w393.S1.reg .rax == some (.lit 1) &&
    w393.S1.reg .rbp == some (.bin .add .W64 (.load 0 56 8) (.bin .shl .W32 (.reg .rbp) (.lit 4))) &&
    w393.S1.reg .rsp == some (.ptr 0 8) && w393.S1.reg .r12 == some (.bin .add .W64 (.reg .rax) (.lit 16)) &&
    w393.S1.reg .r15 == some (.lit 0) && loadSym w393.S1.mem 0 224 8 == .reg .rax &&
    loadSym w393.S1.mem 0 232 8 == .bin .add .W64 (.load 0 56 8) (.bin .shl .W32 (.reg .rbp) (.lit 4)) &&
    writesWithin w393.S1 [(0, 224, 240)] && w393.S1.regions == [760]) = true := by
  decide +kernel

theorem w402_ok : (keeps w402.S0 [.rbx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
w402.S0.reg .rax == some (.bin .merge .W8 (.lit 1152921504606846975) (.ite (.and (.not (.cmp .ult .W64 (.load 0 440 8)
      (.lit 1152921504606846975))) (.not (.cmp .eq .W64 (.load 0 440 8) (.lit 1152921504606846975)))) (.lit 1) (.lit
      0))) && w402.S0.reg .rdi == some (.bin .shl .W64 (.load 0 440 8) (.lit 4)) &&
    w402.S0.reg .rbp == some (.load 0 440 8) && w402.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym w402.S0.mem 0 24 8 == .reg .rax && writesWithin w402.S0 [(0, 24, 32)] && w402.S0.regions == [760, 24] &&
    keeps w402.S1 [.rbx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w402.S1.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 1)) &&
    w402.S1.reg .rdi == some (.bin .shl .W64 (.load 0 440 8) (.lit 4)) && w402.S1.reg .rbp == some (.lit 0) &&
    w402.S1.reg .rsp == some (.ptr 0 8) && w402.S1.reg .r12 == some (.bin .add .W64 (.lit 24) (.reg .r12)) &&
    w402.S1.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) && loadSym w402.S1.mem 1 16 8 == .lit 0 &&
    loadSym w402.S1.mem 1 8 8 == .lit 8 && loadSym w402.S1.mem 1 0 8 == .lit 0 &&
    loadSym w402.S1.mem 0 24 8 == .reg .rax && writesWithin w402.S1 [(0, 24, 32), (1, 0, 24)] &&
    w402.S1.regions == [760, 24] && keeps w402.S2 [.rbx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w402.S2.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 1)) &&
    w402.S2.reg .rdi == some (.bin .shl .W64 (.load 0 440 8) (.lit 4)) && w402.S2.reg .rbp == some (.lit 0) &&
    w402.S2.reg .rsp == some (.ptr 0 8) && w402.S2.reg .r12 == some (.bin .add .W64 (.lit 24) (.reg .r12)) &&
    w402.S2.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) &&
    loadSym w402.S2.mem 0 544 8 == .bin .add .W64 (.reg .r15) (.lit 1) && loadSym w402.S2.mem 1 16 8 == .lit 0 &&
    loadSym w402.S2.mem 1 8 8 == .lit 8 && loadSym w402.S2.mem 1 0 8 == .lit 0 &&
    loadSym w402.S2.mem 0 24 8 == .reg .rax && writesWithin w402.S2 [(0, 24, 32), (0, 544, 552), (1, 0, 24)] &&
    w402.S2.regions == [760, 24] && keeps w402.S3 [.rsi, .r8, .r9, .r10, .r11, .r13] &&
    w402.S3.reg .rax == some (.bin .add .W64 (.load 0 56 8) (.bin .shl .W64 (.load 0 80 8) (.lit 4))) &&
    w402.S3.reg .rbx == some (.load 0 104 8) && w402.S3.reg .rcx == some (.load 0 232 8) &&
    w402.S3.reg .rdx == some (.load 0 56 8) && w402.S3.reg .rdi == some (.bin .shl .W64 (.load 0 440 8) (.lit 4)) &&
    w402.S3.reg .rbp == some (.lit 0) && w402.S3.reg .rsp == some (.ptr 0 8) &&
    w402.S3.reg .r12 == some (.load 0 224 8) &&
    w402.S3.reg .r14 == some (.bin .add .W64 (.load 0 232 8) (.bin .shl .W64 (.reg .r14) (.lit 4))) &&
    w402.S3.reg .r15 == some (.load 0 40 8) &&
    loadSym w402.S3.mem 0 80 8 == .bin .add .W64 (.load 0 56 8) (.bin .shl .W64 (.load 0 80 8) (.lit 4)) &&
    loadSym w402.S3.mem 0 544 8 == .bin .add .W64 (.reg .r15) (.lit 1) && loadSym w402.S3.mem 1 16 8 == .lit 0 &&
    loadSym w402.S3.mem 1 8 8 == .lit 8 && loadSym w402.S3.mem 1 0 8 == .lit 0 &&
    loadSym w402.S3.mem 0 24 8 == .reg .rax &&
    writesWithin w402.S3 [(0, 24, 32), (0, 80, 88), (0, 544, 552), (1, 0, 24)] && w402.S3.regions == [760, 24] &&
    keeps w402.S4 [.rbx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
w402.S4.reg .rax == some (.bin .merge .W8 (.lit 1152921504606846975) (.ite (.and (.not (.cmp .ult .W64 (.load 0 440 8)
      (.lit 1152921504606846975))) (.not (.cmp .eq .W64 (.load 0 440 8) (.lit 1152921504606846975)))) (.lit 1) (.lit
      0))) && w402.S4.reg .rsi == some (.lit 8) &&
    w402.S4.reg .rdi == some (.bin .shl .W64 (.load 0 440 8) (.lit 4)) && w402.S4.reg .rbp == some (.load 0 440 8) &&
    w402.S4.reg .rsp == some (.ptr 0 0) && loadSym w402.S4.mem 0 0 8 == .retAddr &&
    loadSym w402.S4.mem 0 24 8 == .reg .rax && writesWithin w402.S4 [(0, 0, 8), (0, 24, 32)] &&
    w402.S4.regions == [760, 24]) = true := by
  decide +kernel

theorem w419_ok : (csOk w419.S0 && keeps w419.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w419.S0.reg .rsp == some (.ptr 0 8) && w419.S0.mem == [] && w419.S0.regions == [760, 24] &&
    keeps w419.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w419.S1.reg .rax == some (.bin .add .W64 (.load 0 24 8) (.lit 1)) && w419.S1.reg .rsp == some (.ptr 0 8) &&
    w419.S1.reg .r12 == some (.bin .add .W64 (.lit 24) (.reg .r12)) &&
    w419.S1.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) && loadSym w419.S1.mem 1 16 8 == .lit 0 &&
    loadSym w419.S1.mem 1 8 8 == .reg .rax && loadSym w419.S1.mem 1 0 8 == .reg .rbp &&
    writesWithin w419.S1 [(1, 0, 24)] && w419.S1.regions == [760, 24] &&
    keeps w419.S2 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w419.S2.reg .rax == some (.bin .add .W64 (.load 0 24 8) (.lit 1)) && w419.S2.reg .rsp == some (.ptr 0 8) &&
    w419.S2.reg .r12 == some (.bin .add .W64 (.lit 24) (.reg .r12)) &&
    w419.S2.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) &&
    loadSym w419.S2.mem 0 544 8 == .bin .add .W64 (.reg .r15) (.lit 1) && loadSym w419.S2.mem 1 16 8 == .lit 0 &&
    loadSym w419.S2.mem 1 8 8 == .reg .rax && loadSym w419.S2.mem 1 0 8 == .reg .rbp &&
    writesWithin w419.S2 [(0, 544, 552), (1, 0, 24)] && w419.S2.regions == [760, 24] &&
    keeps w419.S3 [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w419.S3.reg .rax == some (.bin .add .W64 (.load 0 56 8) (.bin .shl .W64 (.load 0 80 8) (.lit 4))) &&
    w419.S3.reg .rbx == some (.load 0 104 8) && w419.S3.reg .rcx == some (.load 0 232 8) &&
    w419.S3.reg .rdx == some (.load 0 56 8) && w419.S3.reg .rsp == some (.ptr 0 8) &&
    w419.S3.reg .r12 == some (.load 0 224 8) &&
    w419.S3.reg .r14 == some (.bin .add .W64 (.load 0 232 8) (.bin .shl .W64 (.reg .r14) (.lit 4))) &&
    w419.S3.reg .r15 == some (.load 0 40 8) &&
    loadSym w419.S3.mem 0 80 8 == .bin .add .W64 (.load 0 56 8) (.bin .shl .W64 (.load 0 80 8) (.lit 4)) &&
    loadSym w419.S3.mem 0 544 8 == .bin .add .W64 (.reg .r15) (.lit 1) && loadSym w419.S3.mem 1 16 8 == .lit 0 &&
    loadSym w419.S3.mem 1 8 8 == .reg .rax && loadSym w419.S3.mem 1 0 8 == .reg .rbp &&
    writesWithin w419.S3 [(0, 80, 88), (0, 544, 552), (1, 0, 24)] && w419.S3.regions == [760, 24]) = true := by
  decide +kernel

theorem w449_ok : (csOk w449.S0 && keeps w449.S0 [.rcx, .r8, .r9, .r10, .r11] &&
    w449.S0.reg .rax == some (.ptr 0 400) && w449.S0.reg .rdx == some (.ptr 0 272) &&
w449.S0.reg .rsi == some (.un .trunc .W32 (.label
      X86.Code.F.New_call_10.sym
      )) && w449.S0.reg .rdi == some (.load 0 544 8) && w449.S0.reg .rsp == some (.ptr 0 0) &&
    loadSym w449.S0.mem 0 0 8 == .retAddr && loadSym w449.S0.mem 0 368 8 == .load 0 544 8 &&
    loadSym w449.S0.mem 0 360 8 == .load 0 544 8 && loadSym w449.S0.mem 0 352 8 == .lit 1 &&
    loadSym w449.S0.mem 0 344 8 == .reg .r12 && loadSym w449.S0.mem 0 336 8 == .ptr 0 400 &&
    loadSym w449.S0.mem 0 328 8 == .ptr 0 256 && loadSym w449.S0.mem 0 320 8 == .ptr 0 248 &&
    loadSym w449.S0.mem 0 312 8 == .reg .r15 && loadSym w449.S0.mem 0 304 8 == .load 0 48 8 &&
    loadSym w449.S0.mem 0 296 8 == .ptr 0 128 && loadSym w449.S0.mem 0 288 8 == .ptr 0 664 &&
    loadSym w449.S0.mem 0 280 8 == .ptr 0 112 && loadSym w449.S0.mem 0 272 8 == .ptr 0 440 &&
    writesWithin w449.S0 [(0, 0, 8), (0, 272, 376)] && w449.S0.regions == [760, 16, 16] && csOk w449.S1 &&
    keeps w449.S1 [.rcx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w449.S1.reg .rax == some (.load 0 24 8) &&
    w449.S1.reg .rdx == some (.reg .r14) && w449.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym w449.S1.mem 0 88 8 == .lit 0 && loadSym w449.S1.mem 0 56 8 == .bin .add .W64 (.reg .r14) (.lit 16) &&
    writesWithin w449.S1 [(0, 56, 64), (0, 88, 96)] && w449.S1.regions == [760, 16, 16] &&
    keeps w449.S2 [.rbx, .rcx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w449.S2.reg .rax == some (.load 0 24 8) && w449.S2.reg .rdx == some (.reg .r14) &&
    w449.S2.reg .rbp == some (.load 1 0 8) && w449.S2.reg .rsp == some (.ptr 0 8) &&
    w449.S2.reg .r12 == some (.load 0 24 8) && w449.S2.reg .r14 == some (.reg .r12) &&
    loadSym w449.S2.mem 0 88 8 == .lit 0 && loadSym w449.S2.mem 0 56 8 == .bin .add .W64 (.reg .r14) (.lit 16) &&
    writesWithin w449.S2 [(0, 56, 64), (0, 88, 96)] && w449.S2.regions == [760, 16, 16] && csOk w449.S3 &&
    keeps w449.S3 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w449.S3.reg .rax == some (.load 0 24 8) &&
    w449.S3.reg .rsp == some (.ptr 0 8) && loadSym w449.S3.mem 0 56 8 == .reg .r14 &&
    loadSym w449.S3.mem 0 88 8 == .bin .add .W64 (.reg .rdx) (.lit 16) &&
    writesWithin w449.S3 [(0, 56, 64), (0, 88, 96)] && w449.S3.regions == [760, 16, 16] &&
    keeps w449.S4 [.rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w449.S4.reg .rax == some (.load 0 24 8) && w449.S4.reg .rbp == some (.load 2 0 8) &&
    w449.S4.reg .rsp == some (.ptr 0 8) && w449.S4.reg .r12 == some (.load 0 24 8) &&
    w449.S4.reg .r14 == some (.reg .r12) && loadSym w449.S4.mem 0 56 8 == .reg .r14 &&
    loadSym w449.S4.mem 0 88 8 == .bin .add .W64 (.reg .rdx) (.lit 16) &&
    writesWithin w449.S4 [(0, 56, 64), (0, 88, 96)] && w449.S4.regions == [760, 16, 16]) = true := by
  decide +kernel

theorem w472_ok : (keeps w472.S0 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w472.S0.reg .rax == some (.load 1 8 8) &&
    w472.S0.reg .rbx == some (.bin .add .W64 (.lit 18446744073709547520) (.reg .rbx)) &&
    w472.S0.reg .rcx == some (.bin .shl .W64 (.load 1 16 8) (.lit 4)) &&
    w472.S0.reg .rbp == some (.bin .add .W64 (.lit 32768) (.reg .rbp)) && w472.S0.reg .rsp == some (.ptr 0 8) &&
    w472.S0.reg .r12 == some (.bin .sub .W64 (.reg .r12) (.lit 1)) &&
    w472.S0.reg .r13 == some (.ite (.cmp .ult .W64 (.reg .rbx) (.lit 4096)) (.reg .rbx) (.lit 4096)) &&
    w472.S0.reg .r14 == some (.bin .add .W64 (.lit 24) (.reg .r14)) &&
    w472.S0.reg .r15 == some (.bin .add .W64 (.load 1 16 8) (.lit 1)) &&
    loadSym w472.S0.mem 1 16 8 == .bin .add .W64 (.load 1 16 8) (.lit 1) &&
    loadSym w472.S0.mem 2 8 8 == .ite (.cmp .ult .W64 (.reg .rbx) (.lit 4096)) (.reg .rbx) (.lit 4096) &&
    loadSym w472.S0.mem 2 0 8 == .reg .rbp && writesWithin w472.S0 [(1, 16, 24), (2, 0, 16)] &&
    w472.S0.regions == [760, 24, 16] && keeps w472.S1 [.rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w472.S1.reg .rax == some (.load 1 8 8) && w472.S1.reg .rbx == some (.load 0 104 8) &&
    w472.S1.reg .rcx == some (.load 0 232 8) && w472.S1.reg .rdx == some (.load 0 88 8) &&
    w472.S1.reg .rbp == some (.bin .add .W64 (.lit 32768) (.reg .rbp)) && w472.S1.reg .rsp == some (.ptr 0 8) &&
    w472.S1.reg .r12 == some (.load 0 224 8) && w472.S1.reg .r13 == some (.load 0 208 8) &&
    w472.S1.reg .r14 == some (.load 0 56 8) && w472.S1.reg .r15 == some (.load 0 40 8) &&
    loadSym w472.S1.mem 1 16 8 == .bin .add .W64 (.load 1 16 8) (.lit 1) &&
    loadSym w472.S1.mem 2 8 8 == .ite (.cmp .ult .W64 (.reg .rbx) (.lit 4096)) (.reg .rbx) (.lit 4096) &&
    loadSym w472.S1.mem 2 0 8 == .reg .rbp && writesWithin w472.S1 [(1, 16, 24), (2, 0, 16)] &&
    w472.S1.regions == [760, 24, 16] &&
    keeps w472.S2 [.rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w472.S2.reg .rax == some (.lit 4096) && w472.S2.reg .rdi == some (.reg .r14) &&
    w472.S2.reg .rsp == some (.ptr 0 0) &&
    w472.S2.reg .r13 == some (.ite (.cmp .ult .W64 (.reg .rbx) (.lit 4096)) (.reg .rbx) (.lit 4096)) &&
    w472.S2.reg .r15 == some (.load 1 16 8) && loadSym w472.S2.mem 0 0 8 == .retAddr &&
    writesWithin w472.S2 [(0, 0, 8)] && w472.S2.regions == [760, 24, 16]) = true := by
  decide +kernel

theorem w482_ok : (keeps w482.S0 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13] &&
    w482.S0.reg .rax == some (.load 1 8 8) &&
    w482.S0.reg .rbx == some (.bin .add .W64 (.lit 18446744073709547520) (.reg .rbx)) &&
    w482.S0.reg .rcx == some (.bin .shl .W64 (.reg .r15) (.lit 4)) &&
    w482.S0.reg .rbp == some (.bin .add .W64 (.lit 32768) (.reg .rbp)) && w482.S0.reg .rsp == some (.ptr 0 8) &&
    w482.S0.reg .r12 == some (.bin .sub .W64 (.reg .r12) (.lit 1)) &&
    w482.S0.reg .r14 == some (.bin .add .W64 (.lit 24) (.reg .r14)) &&
    w482.S0.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) &&
    loadSym w482.S0.mem 1 16 8 == .bin .add .W64 (.reg .r15) (.lit 1) && loadSym w482.S0.mem 2 8 8 == .reg .r13 &&
    loadSym w482.S0.mem 2 0 8 == .reg .rbp && writesWithin w482.S0 [(1, 16, 24), (2, 0, 16)] &&
    w482.S0.regions == [760, 24, 16] && keeps w482.S1 [.rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w482.S1.reg .rax == some (.load 1 8 8) && w482.S1.reg .rbx == some (.load 0 104 8) &&
    w482.S1.reg .rcx == some (.load 0 232 8) && w482.S1.reg .rdx == some (.load 0 88 8) &&
    w482.S1.reg .rbp == some (.bin .add .W64 (.lit 32768) (.reg .rbp)) && w482.S1.reg .rsp == some (.ptr 0 8) &&
    w482.S1.reg .r12 == some (.load 0 224 8) && w482.S1.reg .r13 == some (.load 0 208 8) &&
    w482.S1.reg .r14 == some (.load 0 56 8) && w482.S1.reg .r15 == some (.load 0 40 8) &&
    loadSym w482.S1.mem 1 16 8 == .bin .add .W64 (.reg .r15) (.lit 1) && loadSym w482.S1.mem 2 8 8 == .reg .r13 &&
    loadSym w482.S1.mem 2 0 8 == .reg .rbp && writesWithin w482.S1 [(1, 16, 24), (2, 0, 16)] &&
    w482.S1.regions == [760, 24, 16]) = true := by
  decide +kernel

theorem w529_ok : (keeps w529.S0 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w529.S0.reg .rax == some (.load 0 24 8) && w529.S0.reg .rbx == some (.bin .add .W64 (.lit 8) (.reg .r12)) &&
    w529.S0.reg .rsp == some (.ptr 0 8) && w529.S0.reg .r14 == some (.lit 0) && w529.S0.mem == [] &&
    w529.S0.regions == [760]) = true := by
  decide +kernel

theorem w533_ok : (keeps w533.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w533.S0.reg .rbx == some (.bin .add .W64 (.lit 24) (.reg .rbx)) && w533.S0.reg .rsp == some (.ptr 0 8) &&
    w533.S0.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) && w533.S0.mem == [] &&
    w533.S0.regions == [760, 16] &&
    keeps w533.S1 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w533.S1.reg .rbx == some (.bin .add .W64 (.lit 24) (.reg .rbx)) && w533.S1.reg .rdi == some (.reg .r12) &&
    w533.S1.reg .rsp == some (.ptr 0 0) && w533.S1.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) &&
    loadSym w533.S1.mem 0 0 8 == .retAddr && writesWithin w533.S1 [(0, 0, 8)] && w533.S1.regions == [760, 16] &&
    csOk w533.S2 && keeps w533.S2 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w533.S2.reg .rdi == some (.load 1 8 8) && w533.S2.reg .rsp == some (.ptr 0 0) &&
    loadSym w533.S2.mem 0 0 8 == .retAddr && writesWithin w533.S2 [(0, 0, 8)] &&
    w533.S2.regions == [760, 16]) = true := by
  decide +kernel

theorem w538_ok : (keeps w538.S0 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w538.S0.reg .rax == some (.load 0 24 8) && w538.S0.reg .rbx == some (.bin .add .W64 (.lit 24) (.reg .rbx)) &&
    w538.S0.reg .rsp == some (.ptr 0 8) && w538.S0.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) &&
    w538.S0.mem == [] && w538.S0.regions == [760] &&
    keeps w538.S1 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w538.S1.reg .rax == some (.load 0 24 8) && w538.S1.reg .rbx == some (.bin .add .W64 (.lit 24) (.reg .rbx)) &&
    w538.S1.reg .rdi == some (.reg .r12) && w538.S1.reg .rsp == some (.ptr 0 0) &&
    w538.S1.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) && loadSym w538.S1.mem 0 0 8 == .retAddr &&
    writesWithin w538.S1 [(0, 0, 8)] && w538.S1.regions == [760]) = true := by
  decide +kernel

theorem w546_ok : (csOk w546.S0 && keeps w546.S0 [.rdx, .rsi, .r10, .r11] &&
    w546.S0.reg .rax == some (.load 0 552 8) && w546.S0.reg .rcx == some (.load 0 552 8) &&
    w546.S0.reg .rdi == some (.lit 1) && w546.S0.reg .rsp == some (.ptr 0 8) && w546.S0.reg .r8 == some (.lit 15) &&
    w546.S0.reg .r9 == some (.lit 40) && w546.S0.mem == [] && w546.S0.regions == [760] && csOk w546.S1 &&
    keeps w546.S1 [.rdx, .rsi, .r10, .r11] && w546.S1.reg .rax == some (.lit 0) &&
    w546.S1.reg .rcx == some (.lit 0) && w546.S1.reg .rdi == some (.lit 1) && w546.S1.reg .rsp == some (.ptr 0 8) &&
    w546.S1.reg .r8 == some (.lit 15) && w546.S1.reg .r9 == some (.lit 40) &&
    loadSym w546.S1.mem 0 456 8 == .lit 2 && loadSym w546.S1.mem 0 448 8 == .lit 1 &&
    loadSym w546.S1.mem 0 440 8 == .lit 0 && writesWithin w546.S1 [(0, 440, 464)] && w546.S1.regions == [760] &&
    csOk w546.S2 && keeps w546.S2 [.rdx, .rsi, .r10, .r11] && w546.S2.reg .rax == some (.load 0 552 8) &&
    w546.S2.reg .rcx == some (.load 0 552 8) && w546.S2.reg .rdi == some (.load 0 48 8) &&
    w546.S2.reg .rsp == some (.ptr 0 0) && w546.S2.reg .r8 == some (.lit 15) && w546.S2.reg .r9 == some (.lit 40) &&
    loadSym w546.S2.mem 0 0 8 == .retAddr && writesWithin w546.S2 [(0, 0, 8)] && w546.S2.regions == [760] &&
    csOk w546.S3 && keeps w546.S3 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w546.S3.reg .rdi == some (.load 0 408 8) && w546.S3.reg .rsp == some (.ptr 0 0) &&
    loadSym w546.S3.mem 0 0 8 == .retAddr && writesWithin w546.S3 [(0, 0, 8)] &&
    w546.S3.regions == [760]) = true := by
  decide +kernel

theorem w550_ok : (csOk w550.S0 && keeps w550.S0 [.rdx, .rsi, .r10, .r11] &&
    w550.S0.reg .rax == some (.load 0 552 8) && w550.S0.reg .rcx == some (.load 0 552 8) &&
    w550.S0.reg .rdi == some (.lit 1) && w550.S0.reg .rsp == some (.ptr 0 8) && w550.S0.reg .r8 == some (.lit 15) &&
    w550.S0.reg .r9 == some (.lit 40) && w550.S0.mem == [] && w550.S0.regions == [760] && csOk w550.S1 &&
    keeps w550.S1 [.rdx, .rsi, .r10, .r11] && w550.S1.reg .rax == some (.lit 0) &&
    w550.S1.reg .rcx == some (.lit 0) && w550.S1.reg .rdi == some (.lit 1) && w550.S1.reg .rsp == some (.ptr 0 8) &&
    w550.S1.reg .r8 == some (.lit 15) && w550.S1.reg .r9 == some (.lit 40) &&
    loadSym w550.S1.mem 0 456 8 == .lit 2 && loadSym w550.S1.mem 0 448 8 == .lit 1 &&
    loadSym w550.S1.mem 0 440 8 == .lit 0 && writesWithin w550.S1 [(0, 440, 464)] && w550.S1.regions == [760] &&
    csOk w550.S2 && keeps w550.S2 [.rdx, .rsi, .r10, .r11] && w550.S2.reg .rax == some (.load 0 552 8) &&
    w550.S2.reg .rcx == some (.load 0 552 8) && w550.S2.reg .rdi == some (.load 0 48 8) &&
    w550.S2.reg .rsp == some (.ptr 0 0) && w550.S2.reg .r8 == some (.lit 15) && w550.S2.reg .r9 == some (.lit 40) &&
    loadSym w550.S2.mem 0 0 8 == .retAddr && writesWithin w550.S2 [(0, 0, 8)] &&
    w550.S2.regions == [760]) = true := by
  decide +kernel

theorem w562_ok : (csOk w562.S0 && keeps w562.S0 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w562.S0.reg .rax == some (.lit 0) && w562.S0.reg .rcx == some (.lit 0) && w562.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym w562.S0.mem 0 456 8 == .lit 2 && loadSym w562.S0.mem 0 448 8 == .lit 1 &&
    loadSym w562.S0.mem 0 440 8 == .lit 0 && writesWithin w562.S0 [(0, 440, 464)] &&
    w562.S0.regions == [760]) = true := by
  decide +kernel

theorem w568_ok : (csOk w568.S0 && keeps w568.S0 [.rax, .rcx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w568.S0.reg .rdx == some (.load 1 432 8) && w568.S0.reg .rsp == some (.ptr 0 8) && w568.S0.mem == [] &&
    w568.S0.regions == [760, 440] && csOk w568.S1 && keeps w568.S1 [.rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w568.S1.reg .rax == some (.bin .add .W64 (.lit 8) (.reg .rax)) &&
    w568.S1.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) && w568.S1.reg .rdx == some (.load 1 432 8) &&
    w568.S1.reg .rsp == some (.ptr 0 8) && w568.S1.mem == [] && w568.S1.regions == [760, 440] && csOk w568.S2 &&
    keeps w568.S2 [.rsi, .rdi, .r8, .r9, .r10, .r11] && w568.S2.reg .rax == some (.lit 0) &&
    w568.S2.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) && w568.S2.reg .rdx == some (.load 0 64 8) &&
    w568.S2.reg .rsp == some (.ptr 0 8) && w568.S2.mem == [] && w568.S2.regions == [760, 440] && csOk w568.S3 &&
    keeps w568.S3 [.rax, .rcx, .rdi, .r8, .r9, .r10, .r11] && w568.S3.reg .rdx == some (.load 1 432 8) &&
    w568.S3.reg .rsi == some (.lit 0) && w568.S3.reg .rsp == some (.ptr 0 8) && w568.S3.mem == [] &&
    w568.S3.regions == [760, 440]) = true := by
  decide +kernel

theorem w575_ok : (csOk w575.S0 && keeps w575.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w575.S0.reg .rsp == some (.ptr 0 8) && w575.S0.mem == [] && w575.S0.regions == [760, 440] && csOk w575.S1 &&
    keeps w575.S1 [.rax, .rcx, .rdx, .rdi, .r8, .r9, .r10, .r11] &&
    w575.S1.reg .rsi == some (.bin .add .W64 (.lit 8) (.reg .rsi)) && w575.S1.reg .rsp == some (.ptr 0 8) &&
    w575.S1.mem == [] && w575.S1.regions == [760, 440] && csOk w575.S2 &&
    keeps w575.S2 [.rdx, .rdi, .r8, .r9, .r10, .r11] &&
    w575.S2.reg .rax == some (.bin .add .W64 (.lit 8) (.reg .rax)) &&
    w575.S2.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) &&
    w575.S2.reg .rsi == some (.bin .add .W64 (.lit 8) (.reg .rsi)) && w575.S2.reg .rsp == some (.ptr 0 8) &&
    w575.S2.mem == [] && w575.S2.regions == [760, 440] && csOk w575.S3 &&
    keeps w575.S3 [.rdi, .r8, .r9, .r10, .r11] && w575.S3.reg .rax == some (.lit 0) &&
    w575.S3.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) && w575.S3.reg .rdx == some (.load 0 64 8) &&
    w575.S3.reg .rsi == some (.bin .add .W64 (.lit 8) (.reg .rsi)) && w575.S3.reg .rsp == some (.ptr 0 8) &&
    w575.S3.mem == [] && w575.S3.regions == [760, 440]) = true := by
  decide +kernel

theorem w588_ok : (csOk w588.S0 && keeps w588.S0 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w588.S0.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 1)) &&
    w588.S0.reg .rcx == some (.bin .add .W64 (.reg .rdx) (.bin .shl .W64 (.load 1 432 8) (.lit 4))) &&
    w588.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym w588.S0.mem 1 264 8 == .bin .add .W64 (.reg .rdx) (.bin .shl .W64 (.load 1 432 8) (.lit 4)) &&
    writesWithin w588.S0 [(1, 264, 272)] && w588.S0.regions == [760, 440] && csOk w588.S1 &&
    keeps w588.S1 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w588.S1.reg .rax == some (.load 0 272 8) &&
    w588.S1.reg .rcx == some (.bin .add .W64 (.reg .rdx) (.bin .shl .W64 (.load 1 432 8) (.lit 4))) &&
    w588.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym w588.S1.mem 1 264 8 == .bin .add .W64 (.reg .rdx) (.bin .shl .W64 (.load 1 432 8) (.lit 4)) &&
    writesWithin w588.S1 [(1, 264, 272)] && w588.S1.regions == [760, 440] && csOk w588.S2 &&
    keeps w588.S2 [.r9, .r10, .r11] && w588.S2.reg .rax == some (.load 0 272 8) &&
    w588.S2.reg .rcx == some (.load 0 288 8) && w588.S2.reg .rdx == some (.load 0 280 8) &&
    w588.S2.reg .rsi == some (.lit 0) && w588.S2.reg .rdi == some (.ptr 0 640) &&
    w588.S2.reg .rsp == some (.ptr 0 8) && w588.S2.reg .r8 == some (.load 0 600 8) &&
    loadSym w588.S2.mem 0 288 8 == .ptr 0 648 && loadSym w588.S2.mem 0 280 8 == .ptr 0 640 &&
    loadSym w588.S2.mem 0 272 8 == .ptr 0 632 && loadSym w588.S2.mem 0 648 8 == .load 0 288 8 &&
    loadSym w588.S2.mem 0 640 8 == .load 0 280 8 && loadSym w588.S2.mem 0 632 8 == .load 0 272 8 &&
    loadSym w588.S2.mem 1 264 8 == .bin .add .W64 (.reg .rdx) (.bin .shl .W64 (.load 1 432 8) (.lit 4)) &&
    writesWithin w588.S2 [(0, 272, 296), (0, 632, 656), (1, 264, 272)] && w588.S2.regions == [760, 440]) = true := by
  decide +kernel

theorem w612_ok : (csOk w612.S0 && keeps w612.S0 [.r10, .r11] && w612.S0.reg .rax == some (.load 1 8 8) &&
    w612.S0.reg .rcx == some (.load 6 8 8) && w612.S0.reg .rdx == some (.load 4 8 8) &&
    w612.S0.reg .rsi == some (.load 1 0 8) && w612.S0.reg .rdi == some (.load 4 0 8) &&
    w612.S0.reg .rsp == some (.ptr 0 8) && w612.S0.reg .r8 == some (.load 6 0 8) &&
    w612.S0.reg .r9 == some (.lit 0) && w612.S0.mem == [] && w612.S0.regions == [760, 16, 272, 8, 16, 16, 16] &&
    csOk w612.S1 && keeps w612.S1 [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11] &&
    w612.S1.reg .rsi == some (.bin .add .W64 (.lit 8) (.reg .rsi)) && w612.S1.reg .rdi == some (.load 3 0 8) &&
    w612.S1.reg .rsp == some (.ptr 0 8) && w612.S1.mem == [] &&
    w612.S1.regions == [760, 16, 272, 8, 16, 16, 16]) = true := by
  decide +kernel

theorem w629_ok : (csOk w629.S0 && keeps w629.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r10, .r11] &&
    w629.S0.reg .rsp == some (.ptr 0 8) && w629.S0.reg .r9 == some (.bin .add .W64 (.reg .r9) (.lit 1)) &&
    loadSym w629.S0.mem 1 240 8 == .lit 4096 && writesWithin w629.S0 [(1, 240, 248)] &&
    w629.S0.regions == [760, 248] &&
    keeps w629.S1 [.rax, .rbx, .rcx, .rdx, .rdi, .rbp, .r8, .r10, .r11, .r12, .r13, .r15] &&
    w629.S1.reg .rsi == some (.lit 0) && w629.S1.reg .rsp == some (.ptr 0 8) &&
    w629.S1.reg .r9 == some (.load 0 264 8) && w629.S1.reg .r14 == some (.ptr 0 376) &&
    loadSym w629.S1.mem 0 184 8 == .reg .rcx && loadSym w629.S1.mem 0 176 8 == .reg .r8 &&
    loadSym w629.S1.mem 0 168 8 == .reg .rdx && loadSym w629.S1.mem 0 160 8 == .reg .rdi &&
    loadSym w629.S1.mem 0 152 8 == .reg .rax && loadSym w629.S1.mem 0 144 8 == .reg .rsi &&
    loadSym w629.S1.mem 0 432 8 == .load 0 264 8 && loadSym w629.S1.mem 0 424 8 == .load 0 256 8 &&
    loadSym w629.S1.mem 0 416 8 == .load 0 248 8 && loadSym w629.S1.mem 0 120 8 == .ptr 0 376 &&
    loadSym w629.S1.mem 0 112 8 == .load 0 72 8 && loadSym w629.S1.mem 1 240 8 == .lit 4096 &&
    writesWithin w629.S1 [(0, 112, 128), (0, 144, 192), (0, 416, 440), (1, 240, 248)] &&
    w629.S1.regions == [760, 248]) = true := by
  decide +kernel

theorem w649_ok : (keeps w649.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w649.S0.reg .rdi == some (.load 1 408 8) && w649.S0.reg .rsp == some (.ptr 0 8) &&
    w649.S0.reg .r14 == some (.ptr 0 376) && w649.S0.mem == [] && w649.S0.regions == [760, 416, 152] &&
    keeps w649.S1 [.rbx, .rsi, .rbp, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w649.S1.reg .rax == some (.load 2 144 8) && w649.S1.reg .rcx == some (.load 2 144 8) &&
    w649.S1.reg .rdx == some (.lit 0) && w649.S1.reg .rdi == some (.load 1 408 8) &&
    w649.S1.reg .rsp == some (.ptr 0 8) && w649.S1.reg .r8 == some (.load 2 136 8) &&
    w649.S1.reg .r14 == some (.ptr 0 376) && w649.S1.mem == [] && w649.S1.regions == [760, 416, 152]) = true := by
  decide +kernel

theorem w658_ok : (csOk w658.S0 && keeps w658.S0 [.rcx, .rdx, .rdi, .r8, .r9, .r10, .r11] &&
w658.S0.reg .rax == some (.bin .sub .W64 (.bin .sub .W64 (.reg .rax) (.lit 18446744073709551615)) (.ite (.cmp .ult
      .W64 (.reg .rdx) (.lit 1)) (.lit 1) (.lit 0))) &&
    w658.S0.reg .rsi == some (.bin .add .W64 (.lit 8) (.reg .rsi)) && w658.S0.reg .rsp == some (.ptr 0 8) &&
loadSym w658.S0.mem 1 288 8 == .bin .sub .W64 (.bin .sub .W64 (.reg .rax) (.lit 18446744073709551615)) (.ite (.cmp
      .ult .W64 (.reg .rdx) (.lit 1)) (.lit 1) (.lit 0)) && loadSym w658.S0.mem 1 280 8 == .reg .rcx &&
    loadSym w658.S0.mem 1 272 8 == .reg .rdi && loadSym w658.S0.mem 1 264 8 == .reg .r8 &&
    writesWithin w658.S0 [(1, 264, 296)] && w658.S0.regions == [760, 296] && csOk w658.S1 &&
    keeps w658.S1 [.rdx, .rdi, .r8, .r9, .r10, .r11] && w658.S1.reg .rax == some (.load 0 296 8) &&
    w658.S1.reg .rcx == some (.lit 56) && w658.S1.reg .rsi == some (.bin .add .W64 (.lit 8) (.reg .rsi)) &&
    w658.S1.reg .rsp == some (.ptr 0 8) && loadSym w658.S1.mem 0 464 8 == .load 0 296 8 &&
    loadSym w658.S1.mem 0 456 8 == .load 0 288 8 && loadSym w658.S1.mem 0 448 8 == .load 0 280 8 &&
    loadSym w658.S1.mem 0 440 8 == .load 0 272 8 && loadSym w658.S1.mem 0 496 8 == .load 0 328 8 &&
    loadSym w658.S1.mem 0 488 8 == .load 0 320 8 && loadSym w658.S1.mem 0 480 8 == .load 0 312 8 &&
    loadSym w658.S1.mem 0 472 8 == .load 0 304 8 && loadSym w658.S1.mem 0 528 8 == .load 0 360 8 &&
    loadSym w658.S1.mem 0 520 8 == .load 0 352 8 && loadSym w658.S1.mem 0 512 8 == .load 0 344 8 &&
    loadSym w658.S1.mem 0 504 8 == .load 0 336 8 &&
loadSym w658.S1.mem 1 288 8 == .bin .sub .W64 (.bin .sub .W64 (.reg .rax) (.lit 18446744073709551615)) (.ite (.cmp
      .ult .W64 (.reg .rdx) (.lit 1)) (.lit 1) (.lit 0)) && loadSym w658.S1.mem 1 280 8 == .reg .rcx &&
    loadSym w658.S1.mem 1 272 8 == .reg .rdi && loadSym w658.S1.mem 1 264 8 == .reg .r8 &&
    writesWithin w658.S1 [(0, 440, 536), (1, 264, 296)] && w658.S1.regions == [760, 296]) = true := by
  decide +kernel

theorem w676_ok : (csOk w676.S0 && keeps w676.S0 [.rsi, .rdi, .r8, .r9, .r10, .r11] &&
w676.S0.reg .rax == some (.ite (.and (.not (.cmp .ult .W64 (.reg .rax) (.load 1 432 8))) (.not (.cmp .eq .W64 (.reg
      .rax) (.load 1 432 8)))) (.reg .rax) (.load 1 432 8)) &&
    w676.S0.reg .rcx == some (.bin .add .W64 (.lit 32) (.reg .rcx)) && w676.S0.reg .rdx == some (.reg .rax) &&
    w676.S0.reg .rsp == some (.ptr 0 8) && w676.S0.mem == [] && w676.S0.regions == [760, 440] &&
    keeps w676.S1 [.rbp, .r8, .r9, .r10, .r11, .r14, .r15] && w676.S1.reg .rax == some (.ptr 0 128) &&
    w676.S1.reg .rbx == some (.ptr 0 272) && w676.S1.reg .rcx == some (.ptr 0 656) &&
    w676.S1.reg .rdx == some (.ptr 0 272) &&
w676.S1.reg .rsi == some (.un .trunc .W32 (.label
      X86.Code.F.New_call_16.sym
      )) && w676.S1.reg .rsp == some (.ptr 0 0) && w676.S1.reg .r12 == some (.lit 1) &&
    w676.S1.reg .r13 == some (.ptr 0 440) && loadSym w676.S1.mem 0 0 8 == .retAddr &&
    loadSym w676.S1.mem 0 304 8 == .lit 1 && loadSym w676.S1.mem 0 296 8 == .ptr 0 144 &&
    loadSym w676.S1.mem 0 288 8 == .ptr 0 128 && loadSym w676.S1.mem 0 280 8 == .ptr 0 656 &&
    loadSym w676.S1.mem 0 272 8 == .ptr 0 23 && loadSym w676.S1.mem 0 152 8 == .ptr 0 112 &&
    loadSym w676.S1.mem 0 144 8 == .ptr 0 440 &&
loadSym w676.S1.mem 0 656 8 == .ite (.and (.not (.cmp .ult .W64 (.reg .rax) (.load 1 432 8))) (.not (.cmp .eq .W64
      (.reg .rax) (.load 1 432 8)))) (.reg .rax) (.load 1 432 8) &&
    writesWithin w676.S1 [(0, 0, 8), (0, 128, 136), (0, 144, 160), (0, 272, 312), (0, 656, 664)] &&
    w676.S1.regions == [760, 440]) = true := by
  decide +kernel

theorem w708_ok : (keeps w708.S0 [.rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w708.S0.reg .rax == some (.load 1 48 8) && w708.S0.reg .rbx == some (.ptr 0 272) &&
    w708.S0.reg .rcx == some (.load 0 216 8) && w708.S0.reg .rdx == some (.ptr 0 272) &&
w708.S0.reg .rsi == some (.un .trunc .W32 (.label
      X86.Code.F.New_call_11.sym
      )) && w708.S0.reg .rdi == some (.load 1 56 8) && w708.S0.reg .rsp == some (.ptr 0 0) &&
    w708.S0.reg .r13 == some (.ptr 0 440) && w708.S0.reg .r15 == some (.load 0 64 8) &&
    loadSym w708.S0.mem 0 0 8 == .retAddr && loadSym w708.S0.mem 0 304 8 == .load 1 56 8 &&
    loadSym w708.S0.mem 0 296 8 == .load 1 56 8 && loadSym w708.S0.mem 0 288 8 == .reg .r12 &&
    loadSym w708.S0.mem 0 280 8 == .load 1 48 8 && loadSym w708.S0.mem 0 272 8 == .ptr 0 440 &&
    loadSym w708.S0.mem 0 448 8 == .load 0 216 8 && loadSym w708.S0.mem 0 440 8 == .reg .r14 &&
    writesWithin w708.S0 [(0, 0, 8), (0, 272, 312), (0, 440, 456)] && w708.S0.regions == [760, 64]) = true := by
  decide +kernel

theorem w722_ok : (keeps w722.S0 [.rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
w722.S0.reg .rax == some (.un .lzcnt .W64 (.bin .sub .W64 (.ite (.not (.cmp .ult .W64 (.load 0 40 8) (.lit 513)))
      (.load 0 40 8) (.lit 512)) (.lit 1))) && w722.S0.reg .rbx == some (.ptr 0 272) &&
w722.S0.reg .rcx == some (.un .trunc .W32 (.bin .add .W64 (.un .lzcnt .W64 (.bin .sub .W64 (.ite (.not (.cmp .ult .W64
      (.load 0 40 8) (.lit 513))) (.load 0 40 8) (.lit 512)) (.lit 1))) (.lit 18446744073709551609))) &&
    w722.S0.reg .rdx == some (.load 0 40 8) && w722.S0.reg .rsp == some (.ptr 0 8) &&
    w722.S0.reg .r13 == some (.ptr 0 440) && w722.S0.mem == [] && w722.S0.regions == [760, 80] &&
    keeps w722.S1 [.rsi, .rdi, .r8, .r9, .r10, .r11, .r14] &&
w722.S1.reg .rax == some (.un .lzcnt .W64 (.bin .sub .W64 (.ite (.not (.cmp .ult .W64 (.load 0 40 8) (.lit 513)))
      (.load 0 40 8) (.lit 512)) (.lit 1))) && w722.S1.reg .rbx == some (.ptr 0 272) &&
w722.S1.reg .rcx == some (.un .trunc .W32 (.bin .add .W64 (.un .lzcnt .W64 (.bin .sub .W64 (.ite (.not (.cmp .ult .W64
      (.load 0 40 8) (.lit 513))) (.load 0 40 8) (.lit 512)) (.lit 1))) (.lit 18446744073709551609))) &&
    w722.S1.reg .rdx == some (.load 0 40 8) && w722.S1.reg .rbp == some (.load 1 72 8) &&
    w722.S1.reg .rsp == some (.ptr 0 8) &&
w722.S1.reg .r12 == some (.bin .shl .W64 (.reg .r12) (.bin .sub .W64 (.lit 64) (.un .lzcnt .W64 (.bin .sub .W64 (.ite
      (.not (.cmp .ult .W64 (.load 0 40 8) (.lit 513))) (.load 0 40 8) (.lit 512)) (.lit 1))))) &&
    w722.S1.reg .r13 == some (.load 1 64 8) &&
w722.S1.reg .r15 == some (.bin .sub .W64 (.lit 64) (.un .lzcnt .W64 (.bin .sub .W64 (.ite (.not (.cmp .ult .W64 (.load
      0 40 8) (.lit 513))) (.load 0 40 8) (.lit 512)) (.lit 1)))) && loadSym w722.S1.mem 0 416 8 == .lit 2 &&
    loadSym w722.S1.mem 0 408 8 == .lit 12 &&
loadSym w722.S1.mem 0 400 8 == .bin .sub .W64 (.lit 64) (.un .lzcnt .W64 (.bin .sub .W64 (.ite (.not (.cmp .ult .W64
      (.load 0 40 8) (.lit 513))) (.load 0 40 8) (.lit 512)) (.lit 1))) && writesWithin w722.S1 [(0, 400, 424)] &&
    w722.S1.regions == [760, 80] && keeps w722.S2 [.rsi, .rdi, .r8, .r9, .r10, .r11, .r14] &&
w722.S2.reg .rax == some (.bin .shl .W64 (.lit 50) (.bin .sub .W64 (.lit 64) (.un .lzcnt .W64 (.bin .sub .W64 (.ite
      (.not (.cmp .ult .W64 (.load 0 40 8) (.lit 513))) (.load 0 40 8) (.lit 512)) (.lit 1))))) &&
    w722.S2.reg .rbx == some (.ptr 0 272) &&
w722.S2.reg .rcx == some (.un .trunc .W32 (.bin .add .W64 (.un .lzcnt .W64 (.bin .sub .W64 (.ite (.not (.cmp .ult .W64
      (.load 0 40 8) (.lit 513))) (.load 0 40 8) (.lit 512)) (.lit 1))) (.lit 18446744073709551609))) &&
    w722.S2.reg .rdx == some (.load 0 40 8) && w722.S2.reg .rbp == some (.load 1 72 8) &&
    w722.S2.reg .rsp == some (.ptr 0 8) &&
w722.S2.reg .r12 == some (.bin .shl .W64 (.reg .r12) (.bin .sub .W64 (.lit 64) (.un .lzcnt .W64 (.bin .sub .W64 (.ite
      (.not (.cmp .ult .W64 (.load 0 40 8) (.lit 513))) (.load 0 40 8) (.lit 512)) (.lit 1))))) &&
    w722.S2.reg .r13 == some (.load 1 64 8) &&
w722.S2.reg .r15 == some (.bin .sub .W64 (.lit 64) (.un .lzcnt .W64 (.bin .sub .W64 (.ite (.not (.cmp .ult .W64 (.load
      0 40 8) (.lit 513))) (.load 0 40 8) (.lit 512)) (.lit 1)))) && loadSym w722.S2.mem 0 416 8 == .lit 2 &&
    loadSym w722.S2.mem 0 408 8 == .lit 12 &&
loadSym w722.S2.mem 0 400 8 == .bin .sub .W64 (.lit 64) (.un .lzcnt .W64 (.bin .sub .W64 (.ite (.not (.cmp .ult .W64
      (.load 0 40 8) (.lit 513))) (.load 0 40 8) (.lit 512)) (.lit 1))) && writesWithin w722.S2 [(0, 400, 424)] &&
    w722.S2.regions == [760, 80] && keeps w722.S3 [.r8, .r9, .r10, .r11] && w722.S3.reg .rax == some (.lit 8) &&
    w722.S3.reg .rcx == some (.ptr 0 248) && w722.S3.reg .rdx == some (.ptr 0 272) &&
w722.S3.reg .rsi == some (.un .trunc .W32 (.label
      X86.Code.F.New_call_7.sym
      )) && w722.S3.reg .rbp == some (.load 1 72 8) && w722.S3.reg .rsp == some (.ptr 0 0) &&
w722.S3.reg .r12 == some (.bin .shl .W64 (.reg .r12) (.bin .sub .W64 (.lit 64) (.un .lzcnt .W64 (.bin .sub .W64 (.ite
      (.not (.cmp .ult .W64 (.load 0 40 8) (.lit 513))) (.load 0 40 8) (.lit 512)) (.lit 1))))) &&
    w722.S3.reg .r13 == some (.load 1 64 8) && w722.S3.reg .r14 == some (.ptr 0 272) &&
w722.S3.reg .r15 == some (.bin .sub .W64 (.lit 64) (.un .lzcnt .W64 (.bin .sub .W64 (.ite (.not (.cmp .ult .W64 (.load
      0 40 8) (.lit 513))) (.load 0 40 8) (.lit 512)) (.lit 1)))) && loadSym w722.S3.mem 0 0 8 == .retAddr &&
    loadSym w722.S3.mem 0 296 8 == .lit 8 && loadSym w722.S3.mem 0 288 8 == .ptr 0 248 &&
    loadSym w722.S3.mem 0 280 8 == .ptr 0 440 && loadSym w722.S3.mem 0 272 8 == .ptr 0 408 &&
    loadSym w722.S3.mem 0 152 8 == .lit 8 && loadSym w722.S3.mem 0 248 1 == .lit 0 &&
    loadSym w722.S3.mem 0 440 8 == .lit 0 && loadSym w722.S3.mem 0 456 8 == .load 0 40 8 &&
    loadSym w722.S3.mem 0 448 8 == .load 0 96 8 && loadSym w722.S3.mem 0 416 8 == .lit 2 &&
    loadSym w722.S3.mem 0 408 8 == .lit 12 &&
loadSym w722.S3.mem 0 400 8 == .bin .sub .W64 (.lit 64) (.un .lzcnt .W64 (.bin .sub .W64 (.ite (.not (.cmp .ult .W64
      (.load 0 40 8) (.lit 513))) (.load 0 40 8) (.lit 512)) (.lit 1))) &&
    writesWithin w722.S3 [(0, 0, 8), (0, 144, 160), (0, 248, 249), (0, 272, 304), (0, 400, 424), (0, 440, 464)] &&
    w722.S3.regions == [760, 80] && keeps w722.S4 [.rsi, .r8, .r9, .r10, .r11, .r14] &&
w722.S4.reg .rcx == some (.un .trunc .W32 (.bin .add .W64 (.un .lzcnt .W64 (.bin .sub .W64 (.ite (.not (.cmp .ult .W64
      (.load 0 40 8) (.lit 513))) (.load 0 40 8) (.lit 512)) (.lit 1))) (.lit 18446744073709551609))) &&
    w722.S4.reg .rdx == some (.load 0 40 8) && w722.S4.reg .rbp == some (.load 1 72 8) &&
    w722.S4.reg .rsp == some (.ptr 0 0) &&
w722.S4.reg .r12 == some (.bin .shl .W64 (.reg .r12) (.bin .sub .W64 (.lit 64) (.un .lzcnt .W64 (.bin .sub .W64 (.ite
      (.not (.cmp .ult .W64 (.load 0 40 8) (.lit 513))) (.load 0 40 8) (.lit 512)) (.lit 1))))) &&
    w722.S4.reg .r13 == some (.load 1 64 8) &&
w722.S4.reg .r15 == some (.bin .sub .W64 (.lit 64) (.un .lzcnt .W64 (.bin .sub .W64 (.ite (.not (.cmp .ult .W64 (.load
      0 40 8) (.lit 513))) (.load 0 40 8) (.lit 512)) (.lit 1)))) && loadSym w722.S4.mem 0 0 8 == .retAddr &&
    loadSym w722.S4.mem 0 248 1 == .lit 0 && loadSym w722.S4.mem 0 440 8 == .lit 0 &&
    loadSym w722.S4.mem 0 456 8 == .load 0 40 8 && loadSym w722.S4.mem 0 448 8 == .load 0 96 8 &&
    loadSym w722.S4.mem 0 416 8 == .lit 2 && loadSym w722.S4.mem 0 408 8 == .lit 12 &&
loadSym w722.S4.mem 0 400 8 == .bin .sub .W64 (.lit 64) (.un .lzcnt .W64 (.bin .sub .W64 (.ite (.not (.cmp .ult .W64
      (.load 0 40 8) (.lit 513))) (.load 0 40 8) (.lit 512)) (.lit 1))) &&
    writesWithin w722.S4 [(0, 0, 8), (0, 248, 249), (0, 400, 424), (0, 440, 464)] &&
    w722.S4.regions == [760, 80]) = true := by
  decide +kernel

theorem w761_ok : (csOk w761.S0 && keeps w761.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w761.S0.reg .rsp == some (.ptr 0 8) && w761.S0.mem == [] && w761.S0.regions == [760] &&
    keeps w761.S1 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w761.S1.reg .rcx == some (.ptr 0 248) && w761.S1.reg .rdx == some (.ptr 0 272) &&
w761.S1.reg .rsi == some (.un .trunc .W32 (.label
      X86.Code.F.New_call_7.sym
      )) && w761.S1.reg .rdi == some (.reg .rbx) && w761.S1.reg .rsp == some (.ptr 0 0) &&
    w761.S1.reg .r14 == some (.ptr 0 272) && loadSym w761.S1.mem 0 0 8 == .retAddr &&
    loadSym w761.S1.mem 0 296 8 == .reg .rax && loadSym w761.S1.mem 0 288 8 == .ptr 0 248 &&
    loadSym w761.S1.mem 0 280 8 == .ptr 0 440 && loadSym w761.S1.mem 0 272 8 == .ptr 0 408 &&
    loadSym w761.S1.mem 0 152 8 == .reg .rax && loadSym w761.S1.mem 0 144 8 == .reg .rbx &&
    writesWithin w761.S1 [(0, 0, 8), (0, 144, 160), (0, 272, 304)] && w761.S1.regions == [760]) = true := by
  decide +kernel

theorem w781_ok : (keeps w781.S0 [.rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w781.S0.reg .rax == some (.ptr 0 144) && w781.S0.reg .rdx == some (.ptr 0 272) &&
w781.S0.reg .rsi == some (.un .trunc .W32 (.label
      X86.Code.F.New_call_8.sym
      )) &&
w781.S0.reg .rdi == some (.bin .shr .W64 (.bin .sub .W64 (.bin .add .W64 (.reg .r12) (.reg .rbp)) (.lit 1)) (.reg
      .r15)) && w781.S0.reg .rsp == some (.ptr 0 0) && w781.S0.reg .r14 == some (.ptr 0 272) &&
    loadSym w781.S0.mem 0 0 8 == .retAddr &&
loadSym w781.S0.mem 0 304 8 == .bin .shr .W64 (.bin .sub .W64 (.bin .add .W64 (.reg .r12) (.reg .rbp)) (.lit 1)) (.reg
      .r15) && loadSym w781.S0.mem 0 296 8 == .reg .rbp && loadSym w781.S0.mem 0 288 8 == .reg .r12 &&
    loadSym w781.S0.mem 0 280 8 == .reg .r13 && loadSym w781.S0.mem 0 272 8 == .ptr 0 144 &&
    loadSym w781.S0.mem 0 160 8 == .reg .rbx && writesWithin w781.S0 [(0, 0, 8), (0, 160, 168), (0, 272, 312)] &&
    w781.S0.regions == [760]) = true := by
  decide +kernel

theorem w794_ok : (keeps w794.S0 [.rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w794.S0.reg .rax == some (.load 0 624 8) && w794.S0.reg .rbx == some (.load 0 584 8) &&
    w794.S0.reg .rdx == some (.lit 208) && w794.S0.reg .rsi == some (.load 0 208 8) &&
    w794.S0.reg .rdi == some (.bin .add .W64 (.load 0 584 8) (.lit 48)) && w794.S0.reg .rsp == some (.ptr 0 0) &&
    w794.S0.reg .r14 == some (.load 0 160 8) && loadSym w794.S0.mem 0 0 8 == .retAddr &&
    loadSym w794.S0.mem 1 40 8 == .load 0 624 8 && loadSym w794.S0.mem 1 32 8 == .load 0 616 8 &&
    loadSym w794.S0.mem 1 24 8 == .load 0 608 8 && loadSym w794.S0.mem 1 16 8 == .load 0 576 8 &&
    loadSym w794.S0.mem 1 8 8 == .load 0 568 8 && loadSym w794.S0.mem 1 0 8 == .load 0 240 8 &&
    writesWithin w794.S0 [(0, 0, 8), (1, 0, 48)] && w794.S0.regions == [760, 48] &&
    keeps w794.S1 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w794.S1.reg .rbx == some (.load 0 152 8) && w794.S1.reg .rdi == some (.load 0 64 8) &&
    w794.S1.reg .rsp == some (.ptr 0 0) && w794.S1.reg .r14 == some (.load 0 160 8) &&
    loadSym w794.S1.mem 0 0 8 == .retAddr && writesWithin w794.S1 [(0, 0, 8)] && w794.S1.regions == [760, 48] &&
    keeps w794.S2 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w794.S2.reg .rbx == some (.load 0 152 8) && w794.S2.reg .rdi == some (.load 0 96 8) &&
    w794.S2.reg .rsp == some (.ptr 0 0) && w794.S2.reg .r14 == some (.load 0 160 8) &&
    loadSym w794.S2.mem 0 0 8 == .retAddr && writesWithin w794.S2 [(0, 0, 8)] && w794.S2.regions == [760, 48] &&
    keeps w794.S3 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w794.S3.reg .rbx == some (.load 0 152 8) && w794.S3.reg .rdi == some (.load 0 152 8) &&
    w794.S3.reg .rsp == some (.ptr 0 0) && w794.S3.reg .r14 == some (.load 0 160 8) &&
    loadSym w794.S3.mem 0 0 8 == .retAddr && writesWithin w794.S3 [(0, 0, 8)] && w794.S3.regions == [760, 48] &&
    keeps w794.S4 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w794.S4.reg .rbx == some (.load 0 152 8) && w794.S4.reg .rsp == some (.ptr 0 8) &&
    w794.S4.reg .r12 == some (.bin .add .W64 (.load 0 152 8) (.lit 8)) && w794.S4.reg .r14 == some (.load 0 160 8) &&
    w794.S4.mem == [] && w794.S4.regions == [760, 48]) = true := by
  decide +kernel

theorem w799_ok : (keeps w799.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w799.S0.reg .rsp == some (.ptr 0 8) && w799.S0.reg .r12 == some (.bin .add .W64 (.lit 24) (.reg .r12)) &&
    w799.S0.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) && w799.S0.mem == [] &&
    w799.S0.regions == [760, 16, 48] && keeps w799.S1 [.rcx, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w799.S1.reg .rax == some (.load 0 624 8) && w799.S1.reg .rbx == some (.load 0 584 8) &&
    w799.S1.reg .rdx == some (.lit 208) && w799.S1.reg .rsi == some (.load 0 208 8) &&
    w799.S1.reg .rdi == some (.bin .add .W64 (.load 0 584 8) (.lit 48)) && w799.S1.reg .rsp == some (.ptr 0 0) &&
    w799.S1.reg .r12 == some (.bin .add .W64 (.lit 24) (.reg .r12)) &&
    w799.S1.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) && loadSym w799.S1.mem 0 0 8 == .retAddr &&
    loadSym w799.S1.mem 2 40 8 == .load 0 624 8 && loadSym w799.S1.mem 2 32 8 == .load 0 616 8 &&
    loadSym w799.S1.mem 2 24 8 == .load 0 608 8 && loadSym w799.S1.mem 2 16 8 == .load 0 576 8 &&
    loadSym w799.S1.mem 2 8 8 == .load 0 568 8 && loadSym w799.S1.mem 2 0 8 == .load 0 240 8 &&
    writesWithin w799.S1 [(0, 0, 8), (2, 0, 48)] && w799.S1.regions == [760, 16, 48] &&
    keeps w799.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w799.S2.reg .rdi == some (.load 0 64 8) && w799.S2.reg .rsp == some (.ptr 0 0) &&
    w799.S2.reg .r12 == some (.bin .add .W64 (.lit 24) (.reg .r12)) &&
    w799.S2.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) && loadSym w799.S2.mem 0 0 8 == .retAddr &&
    writesWithin w799.S2 [(0, 0, 8)] && w799.S2.regions == [760, 16, 48] &&
    keeps w799.S3 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w799.S3.reg .rdi == some (.load 0 96 8) && w799.S3.reg .rsp == some (.ptr 0 0) &&
    w799.S3.reg .r12 == some (.bin .add .W64 (.lit 24) (.reg .r12)) &&
    w799.S3.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) && loadSym w799.S3.mem 0 0 8 == .retAddr &&
    writesWithin w799.S3 [(0, 0, 8)] && w799.S3.regions == [760, 16, 48] &&
    keeps w799.S4 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w799.S4.reg .rdi == some (.reg .rbx) && w799.S4.reg .rsp == some (.ptr 0 0) &&
    w799.S4.reg .r12 == some (.bin .add .W64 (.lit 24) (.reg .r12)) &&
    w799.S4.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) && loadSym w799.S4.mem 0 0 8 == .retAddr &&
    writesWithin w799.S4 [(0, 0, 8)] && w799.S4.regions == [760, 16, 48] && csOk w799.S5 &&
    keeps w799.S5 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w799.S5.reg .rdi == some (.load 1 8 8) &&
    w799.S5.reg .rsp == some (.ptr 0 0) && loadSym w799.S5.mem 0 0 8 == .retAddr &&
    writesWithin w799.S5 [(0, 0, 8)] && w799.S5.regions == [760, 16, 48]) = true := by
  decide +kernel

theorem w804_ok : (keeps w804.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w804.S0.reg .rsp == some (.ptr 0 8) && w804.S0.reg .r12 == some (.bin .add .W64 (.lit 24) (.reg .r12)) &&
    w804.S0.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) && w804.S0.mem == [] &&
    w804.S0.regions == [760, 48] && keeps w804.S1 [.rcx, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w804.S1.reg .rax == some (.load 0 624 8) && w804.S1.reg .rbx == some (.load 0 584 8) &&
    w804.S1.reg .rdx == some (.lit 208) && w804.S1.reg .rsi == some (.load 0 208 8) &&
    w804.S1.reg .rdi == some (.bin .add .W64 (.load 0 584 8) (.lit 48)) && w804.S1.reg .rsp == some (.ptr 0 0) &&
    w804.S1.reg .r12 == some (.bin .add .W64 (.lit 24) (.reg .r12)) &&
    w804.S1.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) && loadSym w804.S1.mem 0 0 8 == .retAddr &&
    loadSym w804.S1.mem 1 40 8 == .load 0 624 8 && loadSym w804.S1.mem 1 32 8 == .load 0 616 8 &&
    loadSym w804.S1.mem 1 24 8 == .load 0 608 8 && loadSym w804.S1.mem 1 16 8 == .load 0 576 8 &&
    loadSym w804.S1.mem 1 8 8 == .load 0 568 8 && loadSym w804.S1.mem 1 0 8 == .load 0 240 8 &&
    writesWithin w804.S1 [(0, 0, 8), (1, 0, 48)] && w804.S1.regions == [760, 48] &&
    keeps w804.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w804.S2.reg .rdi == some (.load 0 64 8) && w804.S2.reg .rsp == some (.ptr 0 0) &&
    w804.S2.reg .r12 == some (.bin .add .W64 (.lit 24) (.reg .r12)) &&
    w804.S2.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) && loadSym w804.S2.mem 0 0 8 == .retAddr &&
    writesWithin w804.S2 [(0, 0, 8)] && w804.S2.regions == [760, 48] &&
    keeps w804.S3 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w804.S3.reg .rdi == some (.load 0 96 8) && w804.S3.reg .rsp == some (.ptr 0 0) &&
    w804.S3.reg .r12 == some (.bin .add .W64 (.lit 24) (.reg .r12)) &&
    w804.S3.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) && loadSym w804.S3.mem 0 0 8 == .retAddr &&
    writesWithin w804.S3 [(0, 0, 8)] && w804.S3.regions == [760, 48] &&
    keeps w804.S4 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w804.S4.reg .rdi == some (.reg .rbx) && w804.S4.reg .rsp == some (.ptr 0 0) &&
    w804.S4.reg .r12 == some (.bin .add .W64 (.lit 24) (.reg .r12)) &&
    w804.S4.reg .r14 == some (.bin .sub .W64 (.reg .r14) (.lit 1)) && loadSym w804.S4.mem 0 0 8 == .retAddr &&
    writesWithin w804.S4 [(0, 0, 8)] && w804.S4.regions == [760, 48]) = true := by
  decide +kernel

theorem w813_ok : (keeps w813.S0 [.rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w813.S0.reg .rax == some (.load 0 624 8) && w813.S0.reg .rbx == some (.load 0 584 8) &&
    w813.S0.reg .rdx == some (.lit 208) && w813.S0.reg .rsi == some (.load 0 208 8) &&
    w813.S0.reg .rdi == some (.bin .add .W64 (.load 0 584 8) (.lit 48)) && w813.S0.reg .rsp == some (.ptr 0 0) &&
    loadSym w813.S0.mem 0 0 8 == .retAddr && loadSym w813.S0.mem 1 40 8 == .load 0 624 8 &&
    loadSym w813.S0.mem 1 32 8 == .load 0 616 8 && loadSym w813.S0.mem 1 24 8 == .load 0 608 8 &&
    loadSym w813.S0.mem 1 16 8 == .load 0 576 8 && loadSym w813.S0.mem 1 8 8 == .load 0 568 8 &&
    loadSym w813.S0.mem 1 0 8 == .load 0 240 8 && writesWithin w813.S0 [(0, 0, 8), (1, 0, 48)] &&
    w813.S0.regions == [760, 48] && csOk w813.S1 && keeps w813.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w813.S1.reg .rdi == some (.load 0 64 8) && w813.S1.reg .rsp == some (.ptr 0 0) &&
    loadSym w813.S1.mem 0 0 8 == .retAddr && writesWithin w813.S1 [(0, 0, 8)] && w813.S1.regions == [760, 48] &&
    csOk w813.S2 && keeps w813.S2 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w813.S2.reg .rdi == some (.load 0 96 8) && w813.S2.reg .rsp == some (.ptr 0 0) &&
    loadSym w813.S2.mem 0 0 8 == .retAddr && writesWithin w813.S2 [(0, 0, 8)] &&
    w813.S2.regions == [760, 48]) = true := by
  decide +kernel

theorem w818_ok : (keeps w818.S0 [.rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w818.S0.reg .rax == some (.load 0 624 8) && w818.S0.reg .rbx == some (.load 0 584 8) &&
    w818.S0.reg .rdx == some (.lit 208) && w818.S0.reg .rsi == some (.load 0 208 8) &&
    w818.S0.reg .rdi == some (.bin .add .W64 (.load 0 584 8) (.lit 48)) && w818.S0.reg .rsp == some (.ptr 0 0) &&
    loadSym w818.S0.mem 0 0 8 == .retAddr && loadSym w818.S0.mem 1 40 8 == .load 0 624 8 &&
    loadSym w818.S0.mem 1 32 8 == .load 0 616 8 && loadSym w818.S0.mem 1 24 8 == .load 0 608 8 &&
    loadSym w818.S0.mem 1 16 8 == .load 0 576 8 && loadSym w818.S0.mem 1 8 8 == .load 0 568 8 &&
    loadSym w818.S0.mem 1 0 8 == .load 0 240 8 && writesWithin w818.S0 [(0, 0, 8), (1, 0, 48)] &&
    w818.S0.regions == [760, 48] && csOk w818.S1 && keeps w818.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w818.S1.reg .rdi == some (.load 0 64 8) && w818.S1.reg .rsp == some (.ptr 0 0) &&
    loadSym w818.S1.mem 0 0 8 == .retAddr && writesWithin w818.S1 [(0, 0, 8)] &&
    w818.S1.regions == [760, 48]) = true := by
  decide +kernel

theorem w823_ok : (keeps w823.S0 [.rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w823.S0.reg .rax == some (.load 0 624 8) && w823.S0.reg .rbx == some (.load 0 584 8) &&
    w823.S0.reg .rdx == some (.lit 208) && w823.S0.reg .rsi == some (.load 0 208 8) &&
    w823.S0.reg .rdi == some (.bin .add .W64 (.load 0 584 8) (.lit 48)) && w823.S0.reg .rsp == some (.ptr 0 0) &&
    loadSym w823.S0.mem 0 0 8 == .retAddr && loadSym w823.S0.mem 1 40 8 == .load 0 624 8 &&
    loadSym w823.S0.mem 1 32 8 == .load 0 616 8 && loadSym w823.S0.mem 1 24 8 == .load 0 608 8 &&
    loadSym w823.S0.mem 1 16 8 == .load 0 576 8 && loadSym w823.S0.mem 1 8 8 == .load 0 568 8 &&
    loadSym w823.S0.mem 1 0 8 == .load 0 240 8 && writesWithin w823.S0 [(0, 0, 8), (1, 0, 48)] &&
    w823.S0.regions == [760, 48]) = true := by
  decide +kernel

theorem w839_ok : (keeps w839.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w839.S0.reg .rax == some (.load 0 40 8) && w839.S0.reg .rbx == some (.load 0 704 8) &&
    w839.S0.reg .rbp == some (.load 0 744 8) && w839.S0.reg .rsp == some (.ptr 0 760) &&
    w839.S0.reg .r12 == some (.load 0 712 8) && w839.S0.reg .r13 == some (.load 0 720 8) &&
    w839.S0.reg .r14 == some (.load 0 728 8) && w839.S0.reg .r15 == some (.load 0 736 8) &&
    loadSym w839.S0.mem 1 280 8 == .load 0 40 8 && loadSym w839.S0.mem 1 272 8 == .lit 2 &&
    loadSym w839.S0.mem 1 264 8 == .lit 12 && loadSym w839.S0.mem 1 256 8 == .reg .r15 &&
    writesWithin w839.S0 [(1, 256, 288)] && w839.S0.regions == [760, 288] && csOk w839.S1 &&
    keeps w839.S1 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w839.S1.reg .rax == some (.load 0 40 8) &&
    w839.S1.reg .rdi == some (.load 0 384 8) && w839.S1.reg .rsp == some (.ptr 0 0) &&
    loadSym w839.S1.mem 0 0 8 == .retAddr && loadSym w839.S1.mem 1 280 8 == .load 0 40 8 &&
    loadSym w839.S1.mem 1 272 8 == .lit 2 && loadSym w839.S1.mem 1 264 8 == .lit 12 &&
    loadSym w839.S1.mem 1 256 8 == .reg .r15 && writesWithin w839.S1 [(0, 0, 8), (1, 256, 288)] &&
    w839.S1.regions == [760, 288]) = true := by
  decide +kernel

theorem w848_ok : (keeps w848.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w848.S0.reg .rbx == some (.load 0 704 8) && w848.S0.reg .rbp == some (.load 0 744 8) &&
    w848.S0.reg .rsp == some (.ptr 0 760) && w848.S0.reg .r12 == some (.load 0 712 8) &&
    w848.S0.reg .r13 == some (.load 0 720 8) && w848.S0.reg .r14 == some (.load 0 728 8) &&
    w848.S0.reg .r15 == some (.load 0 736 8) && w848.S0.mem == [] && w848.S0.regions == [760]) = true := by
  decide +kernel

end

end X86.Pilot.LayoutBuildGenWalks
