module

public import X86.Spec.Kit
public import X86.Code.F.Layout_build_449cb0cf
public import X86.Code.F.New_call_f142c997
public import X86.Code.F.New_call_10801be7
public import X86.Code.F.New_call_f0940e8a
public import X86.Code.F.New_call_8c44fde2
public import X86.Code.F.New_call_02b4ebba
public import X86.Code.F.New_call_390ccfe5
public import X86.Code.F.New_call_d2ffa4e2
public import X86.Code.F.New_call_32d0c18a
public import X86.Code.F.New_call_b9e235f4
public meta import X86.Code.F.Layout_build_449cb0cf
public meta import X86.Sym

/-!
# The walks of `Layout_build`, generated

Written by `scripts/walkgen.py Layout_build`: a draft for a pilot's walks module. Walk `wI` starts at directive `I`;
the cuts are the loop heads, the divisions, the frame's restores and joins. Region 0 is the stack: 760 bytes up to the
return address's end, RSP at its offset in each walk. Further regions are the aliases each walk's accesses need.
-/

namespace X86.Pilot.LayoutBuildGenWalks

open X86.Sym X86.Code.F.Layout_build_449cb0cf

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
/-- Walk `w106` from directive 106, `.LLayout_build_449cb0cf_15:`; regions 1 at `.reg .rax` -8. -/
def S106 : SState := (init [760, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .rax) 1 8
/-- Walk `w124` from directive 124, `.LLayout_build_449cb0cf_19:`; regions 1 at `.reg .r13`. -/
def S124 : SState := (init [760, 160] [(.rsp, .ptr 0 8)]).withAlias (.reg .r13) 1 0
/-- Walk `w130` from directive 130, `.LLayout_build_449cb0cf_21:`; regions 1 at `.bin .add .W64 (.reg .rbx) (.reg .r9)`, 2
at `.reg .r13`, 3 at `.bin .add .W64 (.reg .r10) (.reg .r9)`. -/
def S130 : SState := (((init [760, 8, 160, 16] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg .rbx) (.reg .r9)) 1
    0).withAlias (.reg .r13) 2 0).withAlias (.bin .add .W64 (.reg .r10) (.reg .r9)) 3 0
/-- Walk `w159` from directive 159, `movq 56(%rsp), %r9`; regions 1 at `.load 0 64 8`, 2 at `.load 0 72 8`. -/
def S159 : SState := ((init [760, 80, 200] [(.rbx, .ptr 0 608), (.rsp, .ptr 0 8)]).withAlias (.load 0 64 8) 1
    0).withAlias (.load 0 72 8) 2 0
/-- Walk `w173` from directive 173, `.LLayout_build_449cb0cf_27:`; regions 1 at `.reg .rdi` -8, 2 at `.reg .r9`, 3 at
`.load 0 72 8`. -/
def S173 : SState := (((init [760, 16, 80, 200] [(.rbx, .ptr 0 608), (.rsp, .ptr 0 8)]).withAlias (.reg .rdi) 1
    8).withAlias (.reg .r9) 2 0).withAlias (.load 0 72 8) 3 0
/-- Walk `w200` from directive 200, `.LLayout_build_449cb0cf_33:`; regions 1 at `.bin .add .W64 (.reg .r9) (.bin .shl .W64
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
/-- Walk `w281` from directive 281, `.LLayout_build_449cb0cf_44:`. -/
def S281 : SState := init [760] [(.rsp, .ptr 0 8)]
/-- Walk `w293` from directive 293, `vmovups 376(%rsp), %xmm0`. -/
def S293 : SState := init [760] [(.rsp, .ptr 0 8)]
/-- Walk `w314` from directive 314, `.LLayout_build_449cb0cf_45:`; regions 1 at `.bin .add .W64 (.ptr 0 8) (.reg .rax)`, 2
at `.bin .add .W64 (.bin .mul .W64 (.reg .rax) (.lit 8)) (.label
".Lanon.d6ef6121ece7")`, 3 at `.bin .add .W64 (.bin .mul .W64 (.reg .rax) (.lit 8))
(.label ".Lanon.c5805368d20d")`, 4 at `.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg
.rax) (.lit 8))`. -/
def S314 : SState := ((((init [760, 153, 8, 8, 113] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.ptr 0 8) (.reg
    .rax)) 1 0).withAlias (.bin .add .W64 (.bin .mul .W64 (.reg .rax) (.lit 8)) (.label
    ".Lanon.d6ef6121ece7" )) 2 0).withAlias (.bin .add .W64 (.bin .mul .W64 (.reg .rax) (.lit
    8)) (.label ".Lanon.c5805368d20d" )) 3 0).withAlias (.bin .add .W64 (.reg .r13) (.bin .mul
    .W64 (.reg .rax) (.lit 8))) 4 0
/-- Walk `w347` from directive 347, `movq 656(%rsp), %rcx`. -/
def S347 : SState := init [760] [(.rsp, .ptr 0 8)]
/-- Walk `w353` from directive 353, `.LLayout_build_449cb0cf_92:`; regions 1 at `.bin .add .W64 (.reg .rcx) (.bin .mul .W64
(.bin .add .W64 (.un (.zext .W8) .W32 (.reg .r14)) (.bin .mul .W64 (.un (.zext .W8) .W32 (.reg .r14)) (.lit
2))) (.lit 8))`, 2 at `.bin .add .W64 (.un (.zext .W8) .W32 (.reg .r14)) (.label
".Lswitch.ec8c8b4e1189")`. -/
def S353 : SState := ((init [760, 24, 1] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg .rcx) (.bin .mul .W64
    (.bin .add .W64 (.un (.zext .W8) .W32 (.reg .r14)) (.bin .mul .W64 (.un (.zext .W8) .W32 (.reg .r14)) (.lit 2)))
    (.lit 8))) 1 0).withAlias (.bin .add .W64 (.un (.zext .W8) .W32 (.reg .r14)) (.label
    ".Lswitch.ec8c8b4e1189" )) 2 0
/-- Walk `w360` from directive 360, `movq %rax, 264(%rsp,%rsi,8)`; regions 1 at `.bin .add .W64 (.ptr 0 8) (.bin
.mul .W64 (.reg .rsi) (.lit 8))`, 2 at `.bin .add .W64 (.ptr 0 8) (.bin .mul .W64 (.reg .rbx) (.lit 8))`, 3 at
`.bin .add .W64 (.ptr 0 8) (.reg .rsi)`. -/
def S360 : SState := (((init [760, 272, 440, 106] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.ptr 0 8) (.bin .mul
    .W64 (.reg .rsi) (.lit 8))) 1 0).withAlias (.bin .add .W64 (.ptr 0 8) (.bin .mul .W64 (.reg .rbx) (.lit 8))) 2
    0).withAlias (.bin .add .W64 (.ptr 0 8) (.reg .rsi)) 3 0
/-- Walk `w393` from directive 393, `testq %rax, %rax`. -/
def S393 : SState := init [760] [(.rsp, .ptr 0 8)]
/-- Walk `w402` from directive 402, `.LLayout_build_449cb0cf_97:`; regions 1 at `.reg .r12` -16. -/
def S402 : SState := (init [760, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .r12) 1 16
/-- Walk `w419` from directive 419, `testq %rax, %rax`; regions 1 at `.reg .r12` -16. -/
def S419 : SState := (init [760, 24] [(.rsp, .ptr 0 8)]).withAlias (.reg .r12) 1 16
/-- Walk `w449` from directive 449, `.LLayout_build_449cb0cf_104:`; regions 1 at `.reg .r14`, 2 at `.reg .rdx`. -/
def S449 : SState := ((init [760, 16, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .r14) 1 0).withAlias (.reg .rdx) 2 0
/-- Walk `w472` from directive 472, `.LLayout_build_449cb0cf_111:`; regions 1 at `.reg .r14`, 2 at `.bin .add .W64 (.load 1
8 8) (.bin .shl .W64 (.load 1 16 8) (.lit 4))`. -/
def S472 : SState := ((init [760, 24, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .r14) 1 0).withAlias (.bin .add .W64
    (.load 1 8 8) (.bin .shl .W64 (.load 1 16 8) (.lit 4))) 2 0
/-- Walk `w482` from directive 482, `.LLayout_build_449cb0cf_113:`; regions 1 at `.reg .r14`, 2 at `.bin .add .W64 (.load 1
8 8) (.bin .shl .W64 (.reg .r15) (.lit 4))`. -/
def S482 : SState := ((init [760, 24, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .r14) 1 0).withAlias (.bin .add .W64
    (.load 1 8 8) (.bin .shl .W64 (.reg .r15) (.lit 4))) 2 0
/-- Walk `w529` from directive 529, `movq %r12, %rbx`. -/
def S529 : SState := init [760] [(.rsp, .ptr 0 8)]
/-- Walk `w533` from directive 533, `.LLayout_build_449cb0cf_116:`; regions 1 at `.reg .rbx` -8. -/
def S533 : SState := (init [760, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .rbx) 1 8
/-- Walk `w538` from directive 538, `movq 16(%rsp), %rax`. -/
def S538 : SState := init [760] [(.rsp, .ptr 0 8)]
/-- Walk `w546` from directive 546, `cmpq $0, 392(%rsp)`. -/
def S546 : SState := init [760] [(.rsp, .ptr 0 8)]
/-- Walk `w550` from directive 550, `.LLayout_build_449cb0cf_121:`. -/
def S550 : SState := init [760] [(.rsp, .ptr 0 8)]
/-- Walk `w562` from directive 562, `.LLayout_build_449cb0cf_50:`. -/
def S562 : SState := init [760] [(.rsp, .ptr 0 8)]
/-- Walk `w568` from directive 568, `.LLayout_build_449cb0cf_51:`; regions 1 at `.bin .add .W64 (.ptr 0 8) (.reg .rax)`. -/
def S568 : SState := (init [760, 440] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.ptr 0 8) (.reg .rax)) 1 0
/-- Walk `w575` from directive 575, `.LLayout_build_449cb0cf_62:`; regions 1 at `.bin .add .W64 (.ptr 0 8) (.reg .rsi)`. -/
def S575 : SState := (init [760, 440] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.ptr 0 8) (.reg .rsi)) 1 0
/-- Walk `w588` from directive 588, `.LLayout_build_449cb0cf_55:`; regions 1 at `.bin .add .W64 (.ptr 0 8) (.bin .mul .W64
(.reg .rax) (.lit 8))`. -/
def S588 : SState := (init [760, 440] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.ptr 0 8) (.bin .mul .W64 (.reg
    .rax) (.lit 8))) 1 0
/-- Walk `w612` from directive 612, `.LLayout_build_449cb0cf_58:`; regions 1 at `.reg .rax`, 2 at `.bin .add .W64 (.ptr 0
8) (.reg .rsi)`, 3 at `.load 2 264 8`, 4 at `.reg .rdx`, 5 at `.load 3 0 8`, 6 at `.reg .rcx`. -/
def S612 : SState := ((((((init [760, 16, 272, 8, 16, 16, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .rax) 1 0).withAlias
    (.bin .add .W64 (.ptr 0 8) (.reg .rsi)) 2 0).withAlias (.load 2 264 8) 3 0).withAlias (.reg .rdx) 4 0).withAlias
    (.load 3 0 8) 5 0).withAlias (.reg .rcx) 6 0
/-- Walk `w629` from directive 629, `.LLayout_build_449cb0cf_65:`; regions 1 at `.bin .add .W64 (.ptr 0 8) (.bin .mul .W64
(.reg .r9) (.lit 8))`. -/
def S629 : SState := (init [760, 248] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.ptr 0 8) (.bin .mul .W64 (.reg
    .r9) (.lit 8))) 1 0
/-- Walk `w649` from directive 649, `.LLayout_build_449cb0cf_67:`; regions 1 at `.bin .add .W64 (.ptr 0 8) (.reg .rsi)`, 2
at `.bin .add .W64 (.ptr 0 8) (.bin .mul .W64 (.reg .rsi) (.lit 2))`. -/
def S649 : SState := ((init [760, 416, 152] [(.r14, .ptr 0 376), (.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.ptr 0
    8) (.reg .rsi)) 1 0).withAlias (.bin .add .W64 (.ptr 0 8) (.bin .mul .W64 (.reg .rsi) (.lit 2))) 2 0
/-- Walk `w658` from directive 658, `cmpq $1, %rdx`; regions 1 at `.bin .add .W64 (.ptr 0 8) (.bin .mul .W64 (.reg
.rsi) (.lit 4))`. -/
def S658 : SState := (init [760, 296] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.ptr 0 8) (.bin .mul .W64 (.reg
    .rsi) (.lit 4))) 1 0
/-- Walk `w676` from directive 676, `.LLayout_build_449cb0cf_70:`; regions 1 at `.bin .add .W64 (.ptr 0 8) (.reg .rcx)`. -/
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
/-- Walk `w799` from directive 799, `.LLayout_build_449cb0cf_79:`; regions 1 at `.reg .r12` -8, 2 at `.load 0 584 8`. -/
def S799 : SState := ((init [760, 16, 48] [(.rsp, .ptr 0 8)]).withAlias (.reg .r12) 1 8).withAlias (.load 0 584 8) 2 0
/-- Walk `w804` from directive 804, `.LLayout_build_449cb0cf_81:`; regions 1 at `.load 0 584 8`. -/
def S804 : SState := (init [760, 48] [(.rsp, .ptr 0 8)]).withAlias (.load 0 584 8) 1 0
/-- Walk `w813` from directive 813, `.LLayout_build_449cb0cf_84:`; regions 1 at `.load 0 584 8`. -/
def S813 : SState := (init [760, 48] [(.rsp, .ptr 0 8)]).withAlias (.load 0 584 8) 1 0
/-- Walk `w818` from directive 818, `.LLayout_build_449cb0cf_86:`; regions 1 at `.load 0 584 8`. -/
def S818 : SState := (init [760, 48] [(.rsp, .ptr 0 8)]).withAlias (.load 0 584 8) 1 0
/-- Walk `w823` from directive 823, `.LLayout_build_449cb0cf_88:`; regions 1 at `.load 0 584 8`. -/
def S823 : SState := (init [760, 48] [(.rsp, .ptr 0 8)]).withAlias (.load 0 584 8) 1 0
/-- Walk `w839` from directive 839, `movq %r15, 256(%rbx)`; regions 1 at `.reg .rbx`. -/
def S839 : SState := (init [760, 288] [(.rsp, .ptr 0 8)]).withAlias (.reg .rbx) 1 0
/-- Walk `w848` from directive 848, `.LLayout_build_449cb0cf_90:`. -/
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
end

end X86.Pilot.LayoutBuildGenWalks
