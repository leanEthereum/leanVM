module

public import X86.Spec.Kit
public import X86.Code.F.Node_aggregate_with
public meta import X86.Code.F.Node_aggregate_with
public meta import X86.Sym

/-!
# The walks of `Node_aggregate_with`, generated

Written by `scripts/walkgen.py Node_aggregate_with`, the stack region taken 16 bytes past the return address (the
stack argument `log_inv_rate` at `RSP + 8` of the entry) and checks of more than sixty conjuncts split (`wI_ok_2`,
...). Walk `wI` starts at directive `I`; the cuts are the loop heads and the joins. Region 0 is the stack: 1424 bytes,
the return address at 1400, RSP at its offset in each walk. Further regions are the aliases each walk's accesses
need.
-/

namespace X86.Pilot.NodeAggWalks

open X86.Sym X86.Code.F.Node_aggregate_with

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry; regions 1 at `.reg .rdi`, 2 at `.reg .rsi`, 3 at `.reg .r9`, 4 at `.reg
.r8`. -/
def S0 : SState := (((((init [1424, 32, 128, 16, 16] [(.rsp, .ptr 0 1400)]).withAlign 0 4).withAlias (.reg .rdi) 1
    0).withAlias (.reg .rsi) 2 0).withAlias (.reg .r9) 3 0).withAlias (.reg .r8) 4 0
/-- Walk `w33` from directive 33, `.LNode_aggregate_with_164:`; regions 1 at `.reg .r15`. -/
def S33 : SState := ((init [1424, 16] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r15) 1 0
/-- Walk `w38` from directive 38, `.LNode_aggregate_with_166:`. -/
def S38 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w56` from directive 56, `.LNode_aggregate_with_4:`; regions 1 at `.reg .rcx`, 2 at `.reg .r13`, 3 at
`.reg .r14`, 4 at `.reg .r15`. -/
def S56 : SState := (((((init [1424, 112, 16, 16, 16] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .rcx) 1
    0).withAlias (.reg .r13) 2 0).withAlias (.reg .r14) 3 0).withAlias (.reg .r15) 4 0
/-- Walk `w81` from directive 81, `.LNode_aggregate_with_9:`; regions 1 at `.bin .add .W64 (.reg .rdx) (.reg
.rax)`, 2 at `.bin .add .W64 (.reg .rdx) (.bin .shl .W64 (.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.reg
.r12) (.lit 4))) (.lit 5))`. -/
def S81 : SState := (((init [1424, 49, 81] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .rdx)
    (.reg .rax)) 1 0).withAlias (.bin .add .W64 (.reg .rdx) (.bin .shl .W64 (.bin .add .W64 (.reg .r12) (.bin .mul
    .W64 (.reg .r12) (.lit 4))) (.lit 5))) 2 0
/-- Walk `w127` from directive 127, `testq %rax, %rax`. -/
def S127 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w141` from directive 141, `.LNode_aggregate_with_16:`. -/
def S141 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 736)]).withAlign 0 4
/-- Walk `w146` from directive 146, `vmovups 704(%rsp), %ymm0`; regions 1 at `.bin .add .W64 (.reg .r13) (.reg
.rbx)`. -/
def S146 : SState := ((init [1424, 48] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 736)]).withAlign 0 4).withAlias (.bin .add
    .W64 (.reg .r13) (.reg .rbx)) 1 0
/-- Walk `w174` from directive 174, `.LNode_aggregate_with_20:`; regions 1 at `.reg .r15`. -/
def S174 : SState := ((init [1424, 24] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 736)]).withAlign 0 4).withAlias (.reg .r15) 1
    0
/-- Walk `w180` from directive 180, `.LNode_aggregate_with_22:`; regions 1 at `.bin .add .W64 (.reg .rcx) (.reg
.r8)`. -/
def S180 : SState := ((init [1424, 24] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 736)]).withAlign 0 4).withAlias (.bin .add
    .W64 (.reg .rcx) (.reg .r8)) 1 0
/-- Walk `w187` from directive 187, `.LNode_aggregate_with_24:`. -/
def S187 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 736)]).withAlign 0 4
/-- Walk `w193` from directive 193, `.LNode_aggregate_with_28:`; regions 1 at `.reg .r13`. -/
def S193 : SState := ((init [1424, 16] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 736)]).withAlign 0 4).withAlias (.reg .r13) 1
    0
/-- Walk `w198` from directive 198, `.LNode_aggregate_with_30:`; regions 1 at `.bin .add .W64 (.reg .r9) (.reg
.r11)` -64, 2 at `.reg .r13`. -/
def S198 : SState := (((init [1424, 65, 16] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 736)]).withAlign 0 4).withAlias (.bin
    .add .W64 (.reg .r9) (.reg .r11)) 1 64).withAlias (.reg .r13) 2 0
/-- Walk `w227` from directive 227, `cmpq $0, 304(%rsp)`; regions 1 at `.reg .r14`, 2 at `.reg .r15`. -/
def S227 : SState := (((init [1424, 16, 16] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 736)]).withAlign 0 4).withAlias (.reg
    .r14) 1 0).withAlias (.reg .r15) 2 0
/-- Walk `w231` from directive 231, `jmp .LNode_aggregate_with_162`; regions 1 at `.reg .r14`, 2 at `.reg .r15`. -/
def S231 : SState := (((init [1424, 16, 16] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 736)]).withAlign 0 4).withAlias (.reg
    .r14) 1 0).withAlias (.reg .r15) 2 0
/-- Walk `w252` from directive 252, `movq %rbx, %rdx`. -/
def S252 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 736)]).withAlign 0 4
/-- Walk `w273` from directive 273, `movq %rbx, %rdi`; regions 1 at `.load 0 80 8`. -/
def S273 : SState := ((init [1424, 24] [(.r14, .ptr 0 960), (.rsp, .ptr 0 32), (.rbp, .ptr 0 736)]).withAlign 0
    4).withAlias (.load 0 80 8) 1 0
/-- Walk `w287` from directive 287, `.LNode_aggregate_with_43:`; regions 1 at `.reg .r15` -32, 2 at `.reg .rdx`, 3
at `.reg .r8`. -/
def S287 : SState := ((((init [1424, 64, 64, 24] [(.r14, .ptr 0 960), (.rax, .ptr 0 768), (.rcx, .ptr 0 432), (.rsp,
    .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r15) 1 32).withAlias (.reg .rdx) 2 0).withAlias (.reg .r8) 3 0
/-- Walk `w332` from directive 332, `movq %r14, %rcx`. -/
def S332 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w349` from directive 349, `movq 8(%r14), %rdi`. -/
def S349 : SState := (init [1424] [(.r14, .ptr 0 960), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w362` from directive 362, `.LNode_aggregate_with_51:`; regions 1 at `.reg .r15` -32, 2 at `.reg .rdx`. -/
def S362 : SState := (((init [1424, 64, 64] [(.r14, .ptr 0 960), (.rax, .ptr 0 768), (.rcx, .ptr 0 432), (.rsp, .ptr 0
    32)]).withAlign 0 4).withAlias (.reg .r15) 1 32).withAlias (.reg .rdx) 2 0
/-- Walk `w398` from directive 398, `movq %rbp, %rax`; regions 1 at `.load 0 112 8`. -/
def S398 : SState := ((init [1424, 32] [(.r14, .ptr 0 416), (.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 112
    8) 1 0
/-- Walk `w432` from directive 432, `movq (%r14), %rax`; regions 1 at `.load 0 112 8`, 2 at `.load 0 216 8`. -/
def S432 : SState := (((init [1424, 32, 24] [(.r14, .ptr 0 416), (.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0
    112 8) 1 0).withAlias (.load 0 216 8) 2 0
/-- Walk `w487` from directive 487, `testq %rax, %rax`; regions 1 at `.load 0 216 8`. -/
def S487 : SState := ((init [1424, 24] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 216 8) 1 0
/-- Walk `w504` from directive 504, `.LNode_aggregate_with_59:`; regions 1 at `.load 0 112 8`. -/
def S504 : SState := ((init [1424, 32] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 112 8) 1 0
/-- Walk `w511` from directive 511, `.LNode_aggregate_with_61:`; regions 1 at `.load 0 112 8`. -/
def S511 : SState := ((init [1424, 32] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 112 8) 1 0
/-- Walk `w516` from directive 516, `.LNode_aggregate_with_63:`; regions 1 at `.load 0 112 8`. -/
def S516 : SState := ((init [1424, 32] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 112 8) 1 0
/-- Walk `w521` from directive 521, `.LNode_aggregate_with_64:`; regions 1 at `.load 0 112 8`. -/
def S521 : SState := ((init [1424, 32] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 112 8) 1 0
/-- Walk `w551` from directive 551, `testq %rax, %rax`. -/
def S551 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w564` from directive 564, `.LNode_aggregate_with_76:`; regions 1 at `.bin .add .W64 (.reg .rsi) (.bin
.mul .W64 (.reg .rbp) (.lit 2))`. -/
def S564 : SState := ((init [1424, 112] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .rsi)
    (.bin .mul .W64 (.reg .rbp) (.lit 2))) 1 0
/-- Walk `w574` from directive 574, `leaq 928(%rsp), %rdi`. -/
def S574 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w579` from directive 579, `movq 344(%rsp), %rdx`. -/
def S579 : SState := (init [1424] [(.rbx, .ptr 0 960), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w587` from directive 587, `decq 16(%rsp)`. -/
def S587 : SState := (init [1424] [(.r14, .ptr 0 416), (.rbx, .ptr 0 960), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w595` from directive 595, `movq 208(%rsp), %rbx`; regions 1 at `.bin .add .W64 (.load 0 232 8) (.bin
.shl .W64 (.load 0 240 8) (.lit 5))`, 2 at `.bin .add .W64 (.load 0 104 8) (.reg .rbp)`, 3 at `.bin .add .W64
(.load 0 296 8) (.reg .rbp)`. -/
def S595 : SState := ((((init [1424, 32, 40, 80] [(.r14, .ptr 0 416), (.rbx, .ptr 0 960), (.rsp, .ptr 0
    32)]).withAlign 0 4).withAlias (.bin .add .W64 (.load 0 232 8) (.bin .shl .W64 (.load 0 240 8) (.lit 5))) 1
    0).withAlias (.bin .add .W64 (.load 0 104 8) (.reg .rbp)) 2 0).withAlias (.bin .add .W64 (.load 0 296 8) (.reg
    .rbp)) 3 0
/-- Walk `w600` from directive 600, `.LNode_aggregate_with_79:`; regions 1 at `.bin .add .W64 (.load 0 232 8)
(.bin .shl .W64 (.reg .rbx) (.lit 5))`, 2 at `.bin .add .W64 (.load 0 104 8) (.reg .rbp)`, 3 at `.bin .add
.W64 (.load 0 296 8) (.reg .rbp)`. -/
def S600 : SState := ((((init [1424, 32, 40, 80] [(.r14, .ptr 0 416), (.rsp, .ptr 0 32)]).withAlign 0 4).withAlias
    (.bin .add .W64 (.load 0 232 8) (.bin .shl .W64 (.reg .rbx) (.lit 5))) 1 0).withAlias (.bin .add .W64 (.load 0 104
    8) (.reg .rbp)) 2 0).withAlias (.bin .add .W64 (.load 0 296 8) (.reg .rbp)) 3 0
/-- Walk `w615` from directive 615, `movq 264(%rsp), %rax`; regions 1 at `.bin .add .W64 (.load 0 296 8) (.reg
.rbp)`. -/
def S615 : SState := ((init [1424, 80] [(.r14, .ptr 0 416), (.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add
    .W64 (.load 0 296 8) (.reg .rbp)) 1 0
/-- Walk `w631` from directive 631, `.LNode_aggregate_with_83:`; regions 1 at `.bin .add .W64 (.load 0 296 8)
(.reg .rbp)`. -/
def S631 : SState := ((init [1424, 80] [(.rbx, .ptr 0 312), (.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add
    .W64 (.load 0 296 8) (.reg .rbp)) 1 0
/-- Walk `w647` from directive 647, `.LNode_aggregate_with_85:`. -/
def S647 : SState := (init [1424] [(.rbx, .ptr 0 312), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w653` from directive 653, `movq 296(%rsp), %rbx`; regions 1 at `.load 0 216 8`. -/
def S653 : SState := ((init [1424, 24] [(.rbx, .ptr 0 312), (.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 216
    8) 1 0
/-- Walk `w663` from directive 663, `.LNode_aggregate_with_87:`; regions 1 at `.load 0 216 8`. -/
def S663 : SState := ((init [1424, 24] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 216 8) 1 0
/-- Walk `w671` from directive 671, `.LNode_aggregate_with_89:`; regions 1 at `.load 0 216 8`. -/
def S671 : SState := ((init [1424, 24] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 216 8) 1 0
/-- Walk `w712` from directive 712, `movq 96(%rsp), %rsi`. -/
def S712 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w758` from directive 758, `movq %rbp, 920(%rsp)`. -/
def S758 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w764` from directive 764, `.LNode_aggregate_with_96:`; regions 1 at `.reg .rax`, 2 at `.load 0 112 8`. -/
def S764 : SState := (((init [1424, 80, 32] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .rax) 1 0).withAlias
    (.load 0 112 8) 2 0
/-- Walk `w780` from directive 780, `cmpq $0, 192(%rsp)`. -/
def S780 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w784` from directive 784, `jmp .LNode_aggregate_with_194`. -/
def S784 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w794` from directive 794, `testq %rax, %rax`. -/
def S794 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w799` from directive 799, `movq %rax, %rbx`. -/
def S799 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w802` from directive 802, `movq %rax, %r14`. -/
def S802 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w805` from directive 805, `movq %rax, %rbp`. -/
def S805 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w808` from directive 808, `movq %rax, 8(%rsp)`. -/
def S808 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w811` from directive 811, `movq %rax, 16(%rsp)`. -/
def S811 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w814` from directive 814, `movq %rax, 56(%rsp)`. -/
def S814 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w817` from directive 817, `movq %rax, 112(%rsp)`. -/
def S817 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w821` from directive 821, `movq %rbx, (%r13)`; regions 1 at `.reg .r13`. -/
def S821 : SState := ((init [1424, 128] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r13) 1 0
/-- Walk `w851` from directive 851, `movq 184(%rsp), %rax`. -/
def S851 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 160)]).withAlign 0 4
/-- Walk `w856` from directive 856, `leaq 928(%rsp), %rbx`. -/
def S856 : SState := (init [1424] [(.r13, .ptr 0 416), (.rsp, .ptr 0 32), (.rbp, .ptr 0 160)]).withAlign 0 4
/-- Walk `w860` from directive 860, `movl $.Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.5, %esi`. -/
def S860 : SState := (init [1424] [(.r13, .ptr 0 416), (.rbx, .ptr 0 960), (.rsp, .ptr 0 32), (.rbp, .ptr 0
    160)]).withAlign 0 4
/-- Walk `w865` from directive 865, `.LNode_aggregate_with_102:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.reg
.r15)`. -/
def S865 : SState := ((init [1424, 728] [(.r13, .ptr 0 416), (.rsp, .ptr 0 32), (.rbp, .ptr 0 160)]).withAlign 0
    4).withAlias (.bin .add .W64 (.ptr 0 32) (.reg .r15)) 1 0
/-- Walk `w871` from directive 871, `movl $.Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.17, %esi`. -/
def S871 : SState := (init [1424] [(.r13, .ptr 0 416), (.rsp, .ptr 0 32), (.rbp, .ptr 0 160)]).withAlign 0 4
/-- Walk `w876` from directive 876, `movq 720(%rsp,%r15), %r14`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.reg
.r15)`. -/
def S876 : SState := ((init [1424, 728] [(.r13, .ptr 0 416), (.rsp, .ptr 0 32), (.rbp, .ptr 0 160)]).withAlign 0
    4).withAlias (.bin .add .W64 (.ptr 0 32) (.reg .r15)) 1 0
/-- Walk `w881` from directive 881, `.LNode_aggregate_with_182:`. -/
def S881 : SState := (init [1424] [(.r13, .ptr 0 416), (.rsp, .ptr 0 32), (.rbp, .ptr 0 160)]).withAlign 0 4
/-- Walk `w885` from directive 885, `movl $.Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.22, %esi`. -/
def S885 : SState := (init [1424] [(.r13, .ptr 0 416), (.rsp, .ptr 0 32), (.rbp, .ptr 0 160)]).withAlign 0 4
/-- Walk `w890` from directive 890, `movq %rbx, %rsi`. -/
def S890 : SState := (init [1424] [(.r13, .ptr 0 416), (.rsp, .ptr 0 32), (.rbp, .ptr 0 160)]).withAlign 0 4
/-- Walk `w900` from directive 900, `.LNode_aggregate_with_106:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.reg
.r14)`. -/
def S900 : SState := ((init [1424, 752] [(.r13, .ptr 0 416), (.rsp, .ptr 0 32), (.rbp, .ptr 0 160)]).withAlign 0
    4).withAlias (.bin .add .W64 (.ptr 0 32) (.reg .r14)) 1 0
/-- Walk `w906` from directive 906, `.LNode_aggregate_with_108:`. -/
def S906 : SState := (init [1424] [(.r13, .ptr 0 416), (.rsp, .ptr 0 32), (.rbp, .ptr 0 160)]).withAlign 0 4
/-- Walk `w910` from directive 910, `movl $.Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.21, %esi`. -/
def S910 : SState := (init [1424] [(.r13, .ptr 0 416), (.rsp, .ptr 0 32), (.rbp, .ptr 0 160)]).withAlign 0 4
/-- Walk `w915` from directive 915, `movq %rbx, %rsi`. -/
def S915 : SState := (init [1424] [(.r13, .ptr 0 416), (.rsp, .ptr 0 32), (.rbp, .ptr 0 160)]).withAlign 0 4
/-- Walk `w946` from directive 946, `.LNode_aggregate_with_110:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.bin
.mul .W64 (.reg .r15) (.lit 8))`, 2 at `.load 1 416 8`, 3 at `.bin .add .W64 (.lit 800) (.bin .add .W64 (.ptr
0 32) (.reg .rbp))` -8, 4 at `.bin .add .W64 (.ptr 0 496) (.bin .shl .W64 (.reg .r15) (.lit 4))`, 5 at `.bin
.add .W64 (.ptr 0 32) (.reg .rbp)`. -/
def S946 : SState := ((((((init [1424, 424, 24, 16, 16, 792] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add
    .W64 (.ptr 0 32) (.bin .mul .W64 (.reg .r15) (.lit 8))) 1 0).withAlias (.load 1 416 8) 2 0).withAlias (.bin .add
    .W64 (.lit 800) (.bin .add .W64 (.ptr 0 32) (.reg .rbp))) 3 8).withAlias (.bin .add .W64 (.ptr 0 496) (.bin .shl
    .W64 (.reg .r15) (.lit 4))) 4 0).withAlias (.bin .add .W64 (.ptr 0 32) (.reg .rbp)) 5 0
/-- Walk `w967` from directive 967, `.LNode_aggregate_with_113:`. -/
def S967 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 160)]).withAlign 0 4
/-- Walk `w972` from directive 972, `.LNode_aggregate_with_177:`; regions 1 at `.reg .rbx`, 2 at `.reg .rax`. -/
def S972 : SState := (((init [1424, 8, 8] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 160)]).withAlign 0 4).withAlias (.reg
    .rbx) 1 0).withAlias (.reg .rax) 2 0
/-- Walk `w987` from directive 987, `movq 32(%rbx), %rsi`; regions 1 at `.reg .rbx`. -/
def S987 : SState := ((init [1424, 48] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 160)]).withAlign 0 4).withAlias (.reg .rbx) 1
    0
/-- Walk `w991` from directive 991, `movq 16(%rsp), %rsi`. -/
def S991 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 160)]).withAlign 0 4
/-- Walk `w1012` from directive 1012, `.LNode_aggregate_with_116:`. -/
def S1012 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1015` from directive 1015, `.LNode_aggregate_with_117:`; regions 1 at `.reg .rax`. -/
def S1015 : SState := ((init [1424, 8] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .rax) 1 0
/-- Walk `w1032` from directive 1032, `testq %rax, %rax`; regions 1 at `.reg .r15`. -/
def S1032 : SState := ((init [1424, 24] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r15) 1 0
/-- Walk `w1040` from directive 1040, `movq %rax, %r13`; regions 1 at `.reg .r15`. -/
def S1040 : SState := ((init [1424, 48] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r15) 1 0
/-- Walk `w1044` from directive 1044, `movq %r13, (%r14)`; regions 1 at `.reg .r14`. -/
def S1044 : SState := ((init [1424, 32] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r14) 1 0
/-- Walk `w1058` from directive 1058, `xorl %eax, %eax`. -/
def S1058 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1059` from directive 1059, `.LNode_aggregate_with_122:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.bin
.mul .W64 (.reg .rax) (.lit 8))`, 2 at `.bin .add .W64 (.load 0 88 8) (.bin .mul .W64 (.bin .add .W64 (.reg
.rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 8))`, 3 at `.bin .add .W64 (.ptr 0 32) (.bin .shl .W64
(.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 5))`, 4 at `.bin .add .W64 (.lit 704)
(.bin .add .W64 (.ptr 0 32) (.bin .shl .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2)))
(.lit 5)))`. -/
def S1059 : SState := (((((init [1424, 696, 24, 800, 88] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add .W64
    (.ptr 0 32) (.bin .mul .W64 (.reg .rax) (.lit 8))) 1 0).withAlias (.bin .add .W64 (.load 0 88 8) (.bin .mul .W64
    (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 8))) 2 0).withAlias (.bin .add .W64 (.ptr
    0 32) (.bin .shl .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 5))) 3 0).withAlias
    (.bin .add .W64 (.lit 704) (.bin .add .W64 (.ptr 0 32) (.bin .shl .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64
    (.reg .rax) (.lit 2))) (.lit 5)))) 4 0
/-- Walk `w1085` from directive 1085, `movl $.Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.17, %esi`. -/
def S1085 : SState := (init [1424] [(.r15, .ptr 0 416), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1090` from directive 1090, `leaq 8(,%r14,8), %rax`. -/
def S1090 : SState := (init [1424] [(.r15, .ptr 0 416), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1092` from directive 1092, `.LNode_aggregate_with_168:`; regions 1 at `.reg .rax` -8. -/
def S1092 : SState := ((init [1424, 16] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .rax) 1 8
/-- Walk `w1109` from directive 1109, `shlq $3, %rbx`. -/
def S1109 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1112` from directive 1112, `.LNode_aggregate_with_171:`; regions 1 at `.bin .add .W64 (.load 0 40 8)
(.reg .rbp)`. -/
def S1112 : SState := ((init [1424, 8] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add .W64 (.load 0 40 8)
    (.reg .rbp)) 1 0
/-- Walk `w1123` from directive 1123, `incq %r14`. -/
def S1123 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1132` from directive 1132, `.LNode_aggregate_with_174:`. -/
def S1132 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1153` from directive 1153, `movl $.Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.14, %esi`. -/
def S1153 : SState := (init [1424] [(.r14, .ptr 0 416), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1158` from directive 1158, `cmpq 88(%rsp), %rbx`. -/
def S1158 : SState := (init [1424] [(.r14, .ptr 0 416), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1168` from directive 1168, `movq %r14, %rdi`. -/
def S1168 : SState := (init [1424] [(.r14, .ptr 0 416), (.rbx, .ptr 0 960), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1171` from directive 1171, `movl $32, %edi`. -/
def S1171 : SState := (init [1424] [(.r14, .ptr 0 416), (.rbx, .ptr 0 960), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1173` from directive 1173, `testq %rax, %rax`; regions 1 at `.reg .rax`. -/
def S1173 : SState := ((init [1424, 32] [(.r14, .ptr 0 416), (.rbx, .ptr 0 960), (.rsp, .ptr 0 32)]).withAlign 0
    4).withAlias (.reg .rax) 1 0
/-- Walk `w1188` from directive 1188, `movq 24(%rsp), %r14`; regions 1 at `.load 0 56 8`. -/
def S1188 : SState := ((init [1424, 48] [(.r14, .ptr 0 416), (.rbx, .ptr 0 160), (.rsp, .ptr 0 32)]).withAlign 0
    4).withAlias (.load 0 56 8) 1 0
/-- Walk `w1193` from directive 1193, `movq 8(%r14), %rcx`; regions 1 at `.reg .r14`. -/
def S1193 : SState := ((init [1424, 24] [(.rbx, .ptr 0 160), (.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r14)
    1 0
/-- Walk `w1199` from directive 1199, `movq 528(%rsp), %r14`. -/
def S1199 : SState := (init [1424] [(.rbx, .ptr 0 160), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1214` from directive 1214, `movq 24(%rsp), %rcx`; regions 1 at `.load 0 56 8`. -/
def S1214 : SState := ((init [1424, 24] [(.rbx, .ptr 0 160), (.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 56
    8) 1 0
/-- Walk `w1228` from directive 1228, `movq 72(%rsp), %rax`; regions 1 at `.bin .add .W64 (.load 0 104 8) (.bin
.mul .W64 (.reg .r15) (.lit 8))`. -/
def S1228 : SState := ((init [1424, 40] [(.rbx, .ptr 0 160), (.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add
    .W64 (.load 0 104 8) (.bin .mul .W64 (.reg .r15) (.lit 8))) 1 0
/-- Walk `w1234` from directive 1234, `.LNode_aggregate_with_133:`; regions 1 at `.reg .rbx`. -/
def S1234 : SState := ((init [1424, 40] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .rbx) 1 0
/-- Walk `w1244` from directive 1244, `.LNode_aggregate_with_135:`. -/
def S1244 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1251` from directive 1251, `cmpb $0, 6(%rsp)`. -/
def S1251 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1268` from directive 1268, `addq $16, %rsp`. -/
def S1268 : SState := (init [1424] [(.r14, .ptr 0 1288), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w1276` from directive 1276, `leaq 1280(%rsp), %rcx`. -/
def S1276 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1285` from directive 1285, `testq %r14, %r14`. -/
def S1285 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1289` from directive 1289, `jmp .LNode_aggregate_with_142`. -/
def S1289 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1294` from directive 1294, `cmpq $0, 240(%rsp)`; regions 1 at `.load 0 280 8`. -/
def S1294 : SState := ((init [1424, 8] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 280 8) 1 0
/-- Walk `w1304` from directive 1304, `testq %rax, %rax`; regions 1 at `.reg .rax`. -/
def S1304 : SState := ((init [1424, 16] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .rax) 1 0
/-- Walk `w1318` from directive 1318, `vmovaps 928(%rsp), %xmm0`. -/
def S1318 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1330` from directive 1330, `movq 720(%rsp), %rax`. -/
def S1330 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1370` from directive 1370, `movb $1, %cl`. -/
def S1370 : SState := (init [1424] [(.r15, .ptr 0 960), (.rbx, .ptr 0 416), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1394` from directive 1394, `leaq 928(%rsp), %r12`. -/
def S1394 : SState := (init [1424] [(.r15, .ptr 0 416), (.rbx, .ptr 0 432), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1398` from directive 1398, `vmovups 8(%r12), %xmm0`; regions 1 at `.load 0 112 8`. -/
def S1398 : SState := ((init [1424, 144] [(.r12, .ptr 0 960), (.r15, .ptr 0 416), (.rbx, .ptr 0 432), (.rsp, .ptr 0
    32)]).withAlign 0 4).withAlias (.load 0 112 8) 1 0
/-- Walk `w1430` from directive 1430, `shlq $6, %r15`. -/
def S1430 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1437` from directive 1437, `movl 155(%rsp), %eax`; regions 1 at `.reg .rbx`. -/
def S1437 : SState := ((init [1424, 232] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 1224)]).withAlign 0 4).withAlias (.reg
    .rbx) 1 0
/-- Walk `w1474` from directive 1474, `.LNode_aggregate_with_147:`. -/
def S1474 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 1224)]).withAlign 0 4
/-- Walk `w1480` from directive 1480, `.LNode_aggregate_with_149:`. -/
def S1480 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 1224)]).withAlign 0 4
/-- Walk `w1485` from directive 1485, `cmpq $0, 128(%rsp)`. -/
def S1485 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 1224)]).withAlign 0 4
/-- Walk `w1489` from directive 1489, `.LNode_aggregate_with_151:`. -/
def S1489 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 1224)]).withAlign 0 4
/-- Walk `w1494` from directive 1494, `.LNode_aggregate_with_153:`. -/
def S1494 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 1224)]).withAlign 0 4
/-- Walk `w1503` from directive 1503, `.LNode_aggregate_with_154:`. -/
def S1503 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 1224)]).withAlign 0 4
/-- Walk `w1506` from directive 1506, `leaq 704(%rsp), %rdi`. -/
def S1506 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 1224)]).withAlign 0 4
/-- Walk `w1508` from directive 1508, `cmpq $0, 160(%rsp)`. -/
def S1508 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 1224)]).withAlign 0 4
/-- Walk `w1512` from directive 1512, `.LNode_aggregate_with_156:`. -/
def S1512 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 1224)]).withAlign 0 4
/-- Walk `w1517` from directive 1517, `.LNode_aggregate_with_158:`. -/
def S1517 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 1224)]).withAlign 0 4
/-- Walk `w1520` from directive 1520, `movq 32(%rsp), %r15`; regions 1 at `.load 0 80 8`, 2 at `.load 0 64 8`. -/
def S1520 : SState := (((init [1424, 16, 16] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 1224)]).withAlign 0 4).withAlias (.load
    0 80 8) 1 0).withAlias (.load 0 64 8) 2 0
/-- Walk `w1532` from directive 1532, `.LNode_aggregate_with_184:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.bin
.mul .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 8))`, 2 at `.bin .add .W64
(.lit 336) (.bin .add .W64 (.ptr 0 32) (.bin .mul .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax)
(.lit 2))) (.lit 8)))`. -/
def S1532 : SState := (((init [1424, 344, 16] [(.r12, .ptr 0 960), (.r15, .ptr 0 416), (.rbx, .ptr 0 432), (.rsp, .ptr
    0 32)]).withAlign 0 4).withAlias (.bin .add .W64 (.ptr 0 32) (.bin .mul .W64 (.bin .add .W64 (.reg .rax) (.bin
    .mul .W64 (.reg .rax) (.lit 2))) (.lit 8))) 1 0).withAlias (.bin .add .W64 (.lit 336) (.bin .add .W64 (.ptr 0 32)
    (.bin .mul .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 8)))) 2 0
/-- Walk `w1540` from directive 1540, `.LNode_aggregate_with_186:`. -/
def S1540 : SState := (init [1424] [(.r12, .ptr 0 960), (.r15, .ptr 0 416), (.rbx, .ptr 0 432), (.rsp, .ptr 0
    32)]).withAlign 0 4
/-- Walk `w1549` from directive 1549, `.LNode_aggregate_with_189:`. -/
def S1549 : SState := (init [1424] [(.r12, .ptr 0 960), (.r15, .ptr 0 416), (.rbx, .ptr 0 432), (.rsp, .ptr 0
    32)]).withAlign 0 4
/-- Walk `w1553` from directive 1553, `cmpq $0, 128(%rsp)`. -/
def S1553 : SState := (init [1424] [(.r12, .ptr 0 960), (.r15, .ptr 0 416), (.rbx, .ptr 0 432), (.rsp, .ptr 0
    32)]).withAlign 0 4
/-- Walk `w1557` from directive 1557, `.LNode_aggregate_with_191:`. -/
def S1557 : SState := (init [1424] [(.r12, .ptr 0 960), (.r15, .ptr 0 416), (.rbx, .ptr 0 432), (.rsp, .ptr 0
    32)]).withAlign 0 4
/-- Walk `w1562` from directive 1562, `.LNode_aggregate_with_193:`. -/
def S1562 : SState := (init [1424] [(.r12, .ptr 0 960), (.r15, .ptr 0 416), (.rbx, .ptr 0 432), (.rsp, .ptr 0
    32)]).withAlign 0 4
/-- Walk `w1570` from directive 1570, `.LNode_aggregate_with_196:`. -/
def S1570 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1573` from directive 1573, `.LNode_aggregate_with_197:`. -/
def S1573 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1580` from directive 1580, `.LNode_aggregate_with_198:`; regions 1 at `.bin .add .W64 (.lit 704) (.bin
.add .W64 (.ptr 0 32) (.bin .shl .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit
5)))`. -/
def S1580 : SState := ((init [1424, 88] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add .W64 (.lit 704) (.bin
    .add .W64 (.ptr 0 32) (.bin .shl .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit
    5)))) 1 0
/-- Walk `w1590` from directive 1590, `.LNode_aggregate_with_200:`; regions 1 at `.reg .r14`. -/
def S1590 : SState := ((init [1424, 88] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r14) 1 0
/-- Walk `w1596` from directive 1596, `.LNode_aggregate_with_202:`; regions 1 at `.reg .r14`. -/
def S1596 : SState := ((init [1424, 88] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r14) 1 0
/-- Walk `w1602` from directive 1602, `.LNode_aggregate_with_204:`; regions 1 at `.reg .r14`. -/
def S1602 : SState := ((init [1424, 88] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r14) 1 0
/-- Walk `w1608` from directive 1608, `.LNode_aggregate_with_206:`. -/
def S1608 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1619` from directive 1619, `.LNode_aggregate_with_209:`. -/
def S1619 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1626` from directive 1626, `.LNode_aggregate_with_211:`. -/
def S1626 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4

sym_walk w0 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946, 967,
    972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 0 S0
sym_walk w33 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 33 S33
sym_walk w38 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 38 S38
sym_walk w56 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 56 S56
sym_walk w81 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 81 S81
sym_walk w127 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 127 S127
sym_walk w141 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 141 S141
sym_walk w146 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 146 S146
sym_walk w174 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 174 S174
sym_walk w180 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 180 S180
sym_walk w187 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 187 S187
sym_walk w193 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 193 S193
sym_walk w198 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 198 S198
sym_walk w227 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 227 S227
sym_walk w231 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 231 S231
sym_walk w252 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 252 S252
sym_walk w273 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 273 S273
sym_walk w287 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 287 S287
sym_walk w332 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 332 S332
sym_walk w349 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 349 S349
sym_walk w362 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 362 S362
sym_walk w398 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 398 S398
sym_walk w432 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 432 S432
sym_walk w487 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 487 S487
sym_walk w504 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 504 S504
sym_walk w511 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 511 S511
sym_walk w516 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 516 S516
sym_walk w521 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 521 S521
sym_walk w551 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 551 S551
sym_walk w564 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 564 S564
sym_walk w574 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 574 S574
sym_walk w579 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 579 S579
sym_walk w587 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 587 S587
sym_walk w595 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 595 S595
sym_walk w600 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 600 S600
sym_walk w615 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 615 S615
sym_walk w631 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 631 S631
sym_walk w647 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 647 S647
sym_walk w653 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 653 S653
sym_walk w663 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 663 S663
sym_walk w671 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 671 S671
sym_walk w712 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 712 S712
sym_walk w758 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 758 S758
sym_walk w764 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 764 S764
sym_walk w780 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 780 S780
sym_walk w784 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 784 S784
sym_walk w794 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 794 S794
sym_walk w799 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 799 S799
sym_walk w802 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 802 S802
sym_walk w805 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 805 S805
sym_walk w808 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 808 S808
sym_walk w811 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 811 S811
sym_walk w814 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 814 S814
sym_walk w817 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 817 S817
sym_walk w821 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 821 S821
sym_walk w851 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 851 S851
sym_walk w856 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 856 S856
sym_walk w860 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 860 S860
sym_walk w865 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 865 S865
sym_walk w871 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 871 S871
sym_walk w876 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 876 S876
sym_walk w881 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 881 S881
sym_walk w885 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 885 S885
sym_walk w890 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 890 S890
sym_walk w900 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 900 S900
sym_walk w906 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 906 S906
sym_walk w910 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 910 S910
sym_walk w915 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 915 S915
sym_walk w946 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 946 S946
sym_walk w967 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 967 S967
sym_walk w972 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 972 S972
sym_walk w987 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 987 S987
sym_walk w991 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 991 S991
sym_walk w1012 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1012 S1012
sym_walk w1015 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1015 S1015
sym_walk w1032 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1032 S1032
sym_walk w1040 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1040 S1040
sym_walk w1044 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1044 S1044
sym_walk w1058 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1058 S1058
sym_walk w1059 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1059 S1059
sym_walk w1085 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1085 S1085
sym_walk w1090 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1090 S1090
sym_walk w1092 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1092 S1092
sym_walk w1109 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1109 S1109
sym_walk w1112 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1112 S1112
sym_walk w1123 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1123 S1123
sym_walk w1132 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1132 S1132
sym_walk w1153 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1153 S1153
sym_walk w1158 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1158 S1158
sym_walk w1168 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1168 S1168
sym_walk w1171 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1171 S1171
sym_walk w1173 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1173 S1173
sym_walk w1188 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1188 S1188
sym_walk w1193 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1193 S1193
sym_walk w1199 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1199 S1199
sym_walk w1214 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1214 S1214
sym_walk w1228 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1228 S1228
sym_walk w1234 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1234 S1234
sym_walk w1244 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1244 S1244
sym_walk w1251 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1251 S1251
sym_walk w1268 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1268 S1268
sym_walk w1276 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1276 S1276
sym_walk w1285 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1285 S1285
sym_walk w1289 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1289 S1289
sym_walk w1294 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1294 S1294
sym_walk w1304 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1304 S1304
sym_walk w1318 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1318 S1318
sym_walk w1330 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1330 S1330
sym_walk w1370 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1370 S1370
sym_walk w1394 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1394 S1394
sym_walk w1398 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1398 S1398
sym_walk w1430 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1430 S1430
sym_walk w1437 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1437 S1437
sym_walk w1474 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1474 S1474
sym_walk w1480 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1480 S1480
sym_walk w1485 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1485 S1485
sym_walk w1489 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1489 S1489
sym_walk w1494 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1494 S1494
sym_walk w1503 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1503 S1503
sym_walk w1506 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1506 S1506
sym_walk w1508 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1508 S1508
sym_walk w1512 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1512 S1512
sym_walk w1517 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1517 S1517
sym_walk w1520 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1520 S1520
sym_walk w1532 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1532 S1532
sym_walk w1540 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1540 S1540
sym_walk w1549 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1549 S1549
sym_walk w1553 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1553 S1553
sym_walk w1557 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1557 S1557
sym_walk w1562 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1562 S1562
sym_walk w1570 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1570 S1570
sym_walk w1573 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1573 S1573
sym_walk w1580 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1580 S1580
sym_walk w1590 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1590 S1590
sym_walk w1596 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1596 S1596
sym_walk w1602 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1602 S1602
sym_walk w1608 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1608 S1608
sym_walk w1619 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1619 S1619
sym_walk w1626 := run code jumps [56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1626 S1626

theorem w0_ok : (csOk w0.S0 && keeps w0.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w0.S0.reg .rax == some
    (.bin .sub .W64 (.load 0 1408 8) (.lit 1)) && w0.S0.reg .rsp == some (.ptr 0 1408) && loadSym w0.S0.mem 1 0 8 ==
    .lit 18446744073709551615 && loadSym w0.S0.mem 1 24 8 == .lit 25 && loadSym w0.S0.mem 1 16 8 == .label
    ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.1" && loadSym w0.S0.mem 1 8 8 == .lit 0 && loadSym w0.S0.mem 0 1352 8 ==
    .reg .rbx && loadSym w0.S0.mem 0 1360 8 == .reg .r12 && loadSym w0.S0.mem 0 1368 8 == .reg .r13 && loadSym w0.S0.mem
    0 1376 8 == .reg .r14 && loadSym w0.S0.mem 0 1384 8 == .reg .r15 && loadSym w0.S0.mem 0 1392 8 == .reg .rbp &&
    writesWithin w0.S0 [(0, 1352, 1400), (1, 0, 32)] && w0.S0.regions == [1424, 32, 128, 16, 16] && keeps w0.S1 [.rbx,
    .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12] && w0.S1.reg .rax == some (.bin .sub .W64 (.load 0 1408 8) (.lit
    1)) && w0.S1.reg .rdi == some (.load 4 8 8) && w0.S1.reg .rsp == some (.ptr 0 24) && w0.S1.reg .r13 == some (.reg
    .rdi) && w0.S1.reg .r14 == some (.reg .r9) && w0.S1.reg .r15 == some (.reg .r8) && loadSym w0.S1.mem 0 24 8 ==
    .retAddr && loadSym w0.S1.mem 1 0 8 == .lit 18446744073709551615 && loadSym w0.S1.mem 1 24 8 == .lit 25 && loadSym
    w0.S1.mem 1 16 8 == .label ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.1" && loadSym w0.S1.mem 1 8 8 == .lit 0 &&
    loadSym w0.S1.mem 0 1352 8 == .reg .rbx && loadSym w0.S1.mem 0 1360 8 == .reg .r12 && loadSym w0.S1.mem 0 1368 8 ==
    .reg .r13 && loadSym w0.S1.mem 0 1376 8 == .reg .r14 && loadSym w0.S1.mem 0 1384 8 == .reg .r15 && loadSym w0.S1.mem
    0 1392 8 == .reg .rbp && writesWithin w0.S1 [(0, 24, 32), (0, 1352, 1400), (1, 0, 32)] && w0.S1.regions == [1424,
    32, 128, 16, 16] && keeps w0.S2 [.rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12] && w0.S2.reg .rax == some
    (.bin .sub .W64 (.load 0 1408 8) (.lit 1)) && w0.S2.reg .rdi == some (.load 3 8 8) && w0.S2.reg .rsp == some (.ptr 0
    24) && w0.S2.reg .r13 == some (.reg .rdi) && w0.S2.reg .r14 == some (.reg .r9) && w0.S2.reg .r15 == some (.reg .r8)
    && loadSym w0.S2.mem 0 24 8 == .retAddr && loadSym w0.S2.mem 1 0 8 == .lit 18446744073709551615 && loadSym w0.S2.mem
    1 24 8 == .lit 25 && loadSym w0.S2.mem 1 16 8 == .label ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.1" && loadSym
    w0.S2.mem 1 8 8 == .lit 0 && loadSym w0.S2.mem 0 1352 8 == .reg .rbx && loadSym w0.S2.mem 0 1360 8 == .reg .r12 &&
    loadSym w0.S2.mem 0 1368 8 == .reg .r13 && loadSym w0.S2.mem 0 1376 8 == .reg .r14 && loadSym w0.S2.mem 0 1384 8 ==
    .reg .r15 && loadSym w0.S2.mem 0 1392 8 == .reg .rbp && writesWithin w0.S2 [(0, 24, 32), (0, 1352, 1400), (1, 0,
    32)] && w0.S2.regions == [1424, 32, 128, 16, 16] && keeps w0.S3 [.rbx, .rdx, .rsi, .rbp, .r12] && w0.S3.reg .rax ==
    some (.bin .add .W64 (.bin .shl .W64 (.reg .rcx) (.lit 5)) (.bin .mul .W64 (.bin .shl .W64 (.reg .rcx) (.lit 5))
    (.lit 4))) && w0.S3.reg .rcx == some (.reg .rdx) && w0.S3.reg .rdi == some (.load 2 120 8)) = true := by
  decide +kernel

theorem w0_ok_2 : (w0.S3.reg .rsp == some (.ptr 0 32) && w0.S3.reg .r8 == some (.reg .rcx) && w0.S3.reg .r9 == some
    (.load 2 112 8) && w0.S3.reg .r10 == some (.un .tzcnt .W64 (.load 2 120 8)) && w0.S3.reg .r11 == some (.bin .shl
    .W64 (.reg .rcx) (.lit 5)) && w0.S3.reg .r13 == some (.reg .rdi) && w0.S3.reg .r14 == some (.reg .r9) && w0.S3.reg
    .r15 == some (.reg .r8) && loadSym w0.S3.mem 0 88 8 == .bin .add .W64 (.bin .shl .W64 (.reg .rcx) (.lit 5)) (.bin
    .mul .W64 (.bin .shl .W64 (.reg .rcx) (.lit 5)) (.lit 4)) && loadSym w0.S3.mem 0 1352 8 == .reg .rbx && loadSym
    w0.S3.mem 0 1360 8 == .reg .r12 && loadSym w0.S3.mem 0 1368 8 == .reg .r13 && loadSym w0.S3.mem 0 1376 8 == .reg
    .r14 && loadSym w0.S3.mem 0 1384 8 == .reg .r15 && loadSym w0.S3.mem 0 1392 8 == .reg .rbp && writesWithin w0.S3
    [(0, 88, 96), (0, 1352, 1400)] && w0.S3.regions == [1424, 32, 128, 16, 16] && csOk w0.S4 && keeps w0.S4 [.rcx, .rdx,
    .rsi, .rdi, .r9, .r10, .r11] && w0.S4.reg .rax == some (.bin .sub .W64 (.load 0 1408 8) (.lit 1)) && w0.S4.reg .rsp
    == some (.ptr 0 1408) && w0.S4.reg .r8 == some (.reg .rcx) && loadSym w0.S4.mem 1 0 8 == .lit 18446744073709551615
    && loadSym w0.S4.mem 1 24 8 == .lit 33 && loadSym w0.S4.mem 1 16 8 == .label
    ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.25" && loadSym w0.S4.mem 1 8 8 == .lit 0 && loadSym w0.S4.mem 0 1352 8 ==
    .reg .rbx && loadSym w0.S4.mem 0 1360 8 == .reg .r12 && loadSym w0.S4.mem 0 1368 8 == .reg .r13 && loadSym w0.S4.mem
    0 1376 8 == .reg .r14 && loadSym w0.S4.mem 0 1384 8 == .reg .r15 && loadSym w0.S4.mem 0 1392 8 == .reg .rbp &&
    writesWithin w0.S4 [(0, 1352, 1400), (1, 0, 32)] && w0.S4.regions == [1424, 32, 128, 16, 16] && keeps w0.S5 [.rbx,
    .rcx, .rdx, .rsi, .rbp, .r9, .r10, .r11, .r12] && w0.S5.reg .rax == some (.bin .sub .W64 (.load 0 1408 8) (.lit 1))
    && w0.S5.reg .rdi == some (.load 4 8 8) && w0.S5.reg .rsp == some (.ptr 0 24) && w0.S5.reg .r8 == some (.reg .rcx)
    && w0.S5.reg .r13 == some (.reg .rdi) && w0.S5.reg .r14 == some (.reg .r9) && w0.S5.reg .r15 == some (.reg .r8) &&
    loadSym w0.S5.mem 0 24 8 == .retAddr && loadSym w0.S5.mem 1 0 8 == .lit 18446744073709551615 && loadSym w0.S5.mem 1
    24 8 == .lit 33 && loadSym w0.S5.mem 1 16 8 == .label ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.25" && loadSym
    w0.S5.mem 1 8 8 == .lit 0 && loadSym w0.S5.mem 0 1352 8 == .reg .rbx && loadSym w0.S5.mem 0 1360 8 == .reg .r12 &&
    loadSym w0.S5.mem 0 1368 8 == .reg .r13 && loadSym w0.S5.mem 0 1376 8 == .reg .r14 && loadSym w0.S5.mem 0 1384 8 ==
    .reg .r15 && loadSym w0.S5.mem 0 1392 8 == .reg .rbp && writesWithin w0.S5 [(0, 24, 32), (0, 1352, 1400), (1, 0,
    32)] && w0.S5.regions == [1424, 32, 128, 16, 16] && keeps w0.S6 [.rbx, .rcx, .rdx, .rsi, .rbp, .r9, .r10, .r11,
    .r12] && w0.S6.reg .rax == some (.bin .sub .W64 (.load 0 1408 8) (.lit 1)) && w0.S6.reg .rdi == some (.load 3 8 8)
    && w0.S6.reg .rsp == some (.ptr 0 24) && w0.S6.reg .r8 == some (.reg .rcx)) = true := by
  decide +kernel

theorem w0_ok_3 : (w0.S6.reg .r13 == some (.reg .rdi) && w0.S6.reg .r14 == some (.reg .r9) && w0.S6.reg .r15 == some
    (.reg .r8) && loadSym w0.S6.mem 0 24 8 == .retAddr && loadSym w0.S6.mem 1 0 8 == .lit 18446744073709551615 &&
    loadSym w0.S6.mem 1 24 8 == .lit 33 && loadSym w0.S6.mem 1 16 8 == .label
    ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.25" && loadSym w0.S6.mem 1 8 8 == .lit 0 && loadSym w0.S6.mem 0 1352 8 ==
    .reg .rbx && loadSym w0.S6.mem 0 1360 8 == .reg .r12 && loadSym w0.S6.mem 0 1368 8 == .reg .r13 && loadSym w0.S6.mem
    0 1376 8 == .reg .r14 && loadSym w0.S6.mem 0 1384 8 == .reg .r15 && loadSym w0.S6.mem 0 1392 8 == .reg .rbp &&
    writesWithin w0.S6 [(0, 24, 32), (0, 1352, 1400), (1, 0, 32)] && w0.S6.regions == [1424, 32, 128, 16, 16]) = true :=
    by
  decide +kernel

theorem w33_ok : (keeps w33.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w33.S0.reg .rbx == some (.load 0 1352 8) && w33.S0.reg .rbp == some (.load 0 1392 8) &&
    w33.S0.reg .rsp == some (.ptr 0 1408) && w33.S0.reg .r12 == some (.load 0 1360 8) &&
    w33.S0.reg .r13 == some (.load 0 1368 8) && w33.S0.reg .r14 == some (.load 0 1376 8) &&
    w33.S0.reg .r15 == some (.load 0 1384 8) && w33.S0.mem == [] && w33.S0.regions == [1424, 16] && csOk w33.S1 &&
    keeps w33.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w33.S1.reg .rdi == some (.load 1 8 8) &&
    w33.S1.reg .rsp == some (.ptr 0 24) && loadSym w33.S1.mem 0 24 8 == .retAddr &&
    writesWithin w33.S1 [(0, 24, 32)] && w33.S1.regions == [1424, 16]) = true := by
  decide +kernel

theorem w38_ok : (keeps w38.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w38.S0.reg .rbx == some (.load 0 1352 8) && w38.S0.reg .rbp == some (.load 0 1392 8) &&
    w38.S0.reg .rsp == some (.ptr 0 1408) && w38.S0.reg .r12 == some (.load 0 1360 8) &&
    w38.S0.reg .r13 == some (.load 0 1368 8) && w38.S0.reg .r14 == some (.load 0 1376 8) &&
    w38.S0.reg .r15 == some (.load 0 1384 8) && w38.S0.mem == [] && w38.S0.regions == [1424]) = true := by
  decide +kernel

theorem w56_ok : (keeps w56.S0 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] && w56.S0.reg .rax ==
    some (.lit 8) && w56.S0.reg .rcx == some (.lit 0) && w56.S0.reg .rdx == some (.lit 8) && w56.S0.reg .rsp == some
    (.ptr 0 32) && w56.S0.reg .r12 == some (.lit 0) && loadSym w56.S0.mem 0 40 8 == .lit 8 && loadSym w56.S0.mem 0 48 8
    == .lit 0 && loadSym w56.S0.mem 0 352 8 == .lit 0 && loadSym w56.S0.mem 0 344 8 == .lit 8 && loadSym w56.S0.mem 0
    336 8 == .lit 0 && loadSym w56.S0.mem 0 38 1 == .un (.bytes 0 1) .W64 (.ite (.not (.cmp .eq .W64 (.bin .and .W64
    (.reg .r8) (.reg .r8)) (.lit 0))) (.lit 1) (.lit 0)) && loadSym w56.S0.mem 0 432 8 == .lit 0 && loadSym w56.S0.mem 0
    208 8 == .lit 0 && loadSym w56.S0.mem 0 424 8 == .lit 8 && loadSym w56.S0.mem 0 416 8 == .lit 0 && loadSym
    w56.S0.mem 0 128 8 == .reg .rdx && loadSym w56.S0.mem 0 120 8 == .reg .r8 && loadSym w56.S0.mem 0 216 8 == .reg .rsi
    && loadSym w56.S0.mem 0 280 8 == .reg .r9 && loadSym w56.S0.mem 0 272 8 == .reg .rdi && loadSym w56.S0.mem 0 672 8
    == .reg .r10 && loadSym w56.S0.mem 0 56 8 == .reg .r11 && writesWithin w56.S0 [(0, 38, 39), (0, 40, 64), (0, 120,
    136), (0, 208, 224), (0, 272, 288), (0, 336, 360), (0, 416, 440), (0, 672, 680)] && w56.S0.regions == [1424, 112,
    16, 16, 16] && keeps w56.S1 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] && w56.S1.reg
    .rax == some (.lit 0) && w56.S1.reg .rcx == some (.bin .add .W64 (.reg .r11) (.bin .mul .W64 (.reg .r11) (.lit 4)))
    && w56.S1.reg .rsp == some (.ptr 0 32) && w56.S1.reg .r12 == some (.lit 0) && loadSym w56.S1.mem 0 112 8 == .reg
    .r13 && loadSym w56.S1.mem 0 80 8 == .reg .r14 && loadSym w56.S1.mem 0 128 8 == .reg .rdx && loadSym w56.S1.mem 0
    120 8 == .reg .r8 && loadSym w56.S1.mem 0 216 8 == .reg .rsi && loadSym w56.S1.mem 0 280 8 == .reg .r9 && loadSym
    w56.S1.mem 0 272 8 == .reg .rdi && loadSym w56.S1.mem 0 672 8 == .reg .r10 && loadSym w56.S1.mem 0 56 8 == .reg .r11
    && writesWithin w56.S1 [(0, 56, 64), (0, 80, 88), (0, 112, 136), (0, 216, 224), (0, 272, 288), (0, 672, 680)] &&
    w56.S1.regions == [1424, 112, 16, 16, 16] && csOk w56.S2 && keeps w56.S2 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w56.S2.reg .rax == some (.bin .add .W64 (.lit 18446744073709551456) (.reg .rax)) && w56.S2.reg .rcx == some (.bin
    .add .W64 (.reg .rcx) (.lit 160)) && w56.S2.reg .rsp == some (.ptr 0 32) && w56.S2.mem == [] && w56.S2.regions ==
    [1424, 112, 16, 16, 16] && keeps w56.S3 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w56.S3.reg .rax == some (.bin
    .add .W64 (.lit 18446744073709551456) (.reg .rax)) && w56.S3.reg .rbx == some (.load 0 1352 8) && w56.S3.reg .rcx ==
    some (.bin .add .W64 (.reg .rcx) (.lit 160)) && w56.S3.reg .rbp == some (.load 0 1392 8) && w56.S3.reg .rsp == some
    (.ptr 0 1408) && w56.S3.reg .r12 == some (.load 0 1360 8) && w56.S3.reg .r13 == some (.load 0 1368 8) && w56.S3.reg
    .r14 == some (.load 0 1376 8) && w56.S3.reg .r15 == some (.load 0 1384 8) && loadSym w56.S3.mem 2 0 8 == .lit
    18446744073709551615 && loadSym w56.S3.mem 2 8 8 == .lit 2) = true := by
  decide +kernel

theorem w56_ok_2 : (writesWithin w56.S3 [(2, 0, 16)] && w56.S3.regions == [1424, 112, 16, 16, 16] && csOk w56.S4 &&
    keeps w56.S4 [.rdx, .rsi, .r8, .r9, .r10, .r11] && w56.S4.reg .rax == some (.bin .add .W64 (.lit
    18446744073709551456) (.reg .rax)) && w56.S4.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 160)) && w56.S4.reg
    .rdi == some (.load 4 8 8) && w56.S4.reg .rsp == some (.ptr 0 24) && loadSym w56.S4.mem 0 24 8 == .retAddr &&
    loadSym w56.S4.mem 2 0 8 == .lit 18446744073709551615 && loadSym w56.S4.mem 2 8 8 == .lit 2 && writesWithin w56.S4
    [(0, 24, 32), (2, 0, 16)] && w56.S4.regions == [1424, 112, 16, 16, 16] && csOk w56.S5 && keeps w56.S5 [.rdx, .rsi,
    .r8, .r9, .r10, .r11] && w56.S5.reg .rax == some (.bin .add .W64 (.lit 18446744073709551456) (.reg .rax)) &&
    w56.S5.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 160)) && w56.S5.reg .rdi == some (.load 3 8 8) &&
    w56.S5.reg .rsp == some (.ptr 0 24) && loadSym w56.S5.mem 0 24 8 == .retAddr && loadSym w56.S5.mem 2 0 8 == .lit
    18446744073709551615 && loadSym w56.S5.mem 2 8 8 == .lit 2 && writesWithin w56.S5 [(0, 24, 32), (2, 0, 16)] &&
    w56.S5.regions == [1424, 112, 16, 16, 16]) = true := by
  decide +kernel

theorem w81_ok : (keeps w81.S0 [.rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w81.S0.reg .rax == some (.bin .shl .W64 (.reg .r8) (.lit 4)) && w81.S0.reg .rbx == some (.reg .r8) &&
    w81.S0.reg .rcx == some (.load 2 72 8) && w81.S0.reg .rsi == some (.lit 8) &&
w81.S0.reg .rdi == some (.bin .add .W64 (.bin .shl .W64 (.reg .r8) (.lit 4)) (.bin .mul .W64 (.bin .shl .W64 (.reg
      .r8) (.lit 4)) (.lit 2))) && w81.S0.reg .rsp == some (.ptr 0 24) &&
w81.S0.reg .r14 == some (.bin .add .W64 (.bin .shl .W64 (.reg .r8) (.lit 4)) (.bin .mul .W64 (.bin .shl .W64 (.reg
      .r8) (.lit 4)) (.lit 2))) && loadSym w81.S0.mem 0 24 8 == .retAddr &&
loadSym w81.S0.mem 0 39 1 == .un (.bytes 0 1) .W64 (.un .trunc .W8 (.bin .merge .W8 (.bin .shl .W64 (.bin .add .W64
      (.reg .r12) (.bin .mul .W64 (.reg .r12) (.lit 4))) (.lit 5)) (.un .trunc .W8 (.load 2 80 1)))) &&
    loadSym w81.S0.mem 0 616 8 == .load 2 72 8 && loadSym w81.S0.mem 0 608 8 == .load 2 64 8 &&
    loadSym w81.S0.mem 0 600 8 == .load 2 56 8 && loadSym w81.S0.mem 0 184 4 == .load 2 49 4 &&
    loadSym w81.S0.mem 0 208 8 == .bin .merge .W8 (.reg .rcx) (.un .trunc .W8 (.load 2 48 1)) &&
    writesWithin w81.S0 [(0, 24, 32), (0, 39, 40), (0, 184, 191), (0, 208, 216), (0, 600, 624)] &&
    w81.S0.regions == [1424, 49, 81] &&
    keeps w81.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w81.S1.reg .rax == some (.bin .add .W64 (.lit 160) (.reg .rax)) && w81.S1.reg .rsp == some (.ptr 0 32) &&
    w81.S1.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) && w81.S1.mem == [] &&
    w81.S1.regions == [1424, 49, 81] && keeps w81.S2 [.rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w81.S2.reg .rax == some (.bin .shl .W64 (.reg .r8) (.lit 4)) && w81.S2.reg .rbx == some (.reg .r8) &&
    w81.S2.reg .rsi == some (.lit 8) &&
w81.S2.reg .rdi == some (.bin .add .W64 (.bin .shl .W64 (.reg .r8) (.lit 4)) (.bin .mul .W64 (.bin .shl .W64 (.reg
      .r8) (.lit 4)) (.lit 2))) && w81.S2.reg .rsp == some (.ptr 0 24) && w81.S2.reg .r12 == some (.reg .r8) &&
w81.S2.reg .r14 == some (.bin .add .W64 (.bin .shl .W64 (.reg .r8) (.lit 4)) (.bin .mul .W64 (.bin .shl .W64 (.reg
      .r8) (.lit 4)) (.lit 2))) && loadSym w81.S2.mem 0 24 8 == .retAddr && loadSym w81.S2.mem 0 208 8 == .lit 0 &&
    writesWithin w81.S2 [(0, 24, 32), (0, 208, 216)] && w81.S2.regions == [1424, 49, 81]) = true := by
  decide +kernel

theorem w127_ok : (csOk w127.S0 && keeps w127.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w127.S0.reg .rsp == some (.ptr 0 32) && w127.S0.mem == [] && w127.S0.regions == [1424] &&
    keeps w127.S1 [.rax, .rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w127.S1.reg .rcx == some (.lit 0) && w127.S1.reg .rdx == some (.reg .rax) &&
    w127.S1.reg .rsp == some (.ptr 0 32) && w127.S1.reg .r13 == some (.load 0 112 8) &&
    w127.S1.reg .r14 == some (.load 0 80 8) && loadSym w127.S1.mem 0 40 8 == .reg .rax &&
    loadSym w127.S1.mem 0 48 8 == .lit 0 && loadSym w127.S1.mem 0 352 8 == .lit 0 &&
    loadSym w127.S1.mem 0 344 8 == .reg .rax && loadSym w127.S1.mem 0 336 8 == .reg .rbx &&
loadSym w127.S1.mem 0 38 1 == .un (.bytes 0 1) .W64 (.ite (.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg
      .rbx)) (.lit 0))) (.lit 1) (.lit 0)) && loadSym w127.S1.mem 0 432 8 == .lit 0 &&
    loadSym w127.S1.mem 0 424 8 == .reg .rax && loadSym w127.S1.mem 0 416 8 == .reg .rbx &&
    writesWithin w127.S1 [(0, 38, 39), (0, 40, 56), (0, 336, 360), (0, 416, 440)] && w127.S1.regions == [1424] &&
    keeps w127.S2 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w127.S2.reg .rax == some (.load 0 128 8) && w127.S2.reg .rbx == some (.lit 0) &&
    w127.S2.reg .rbp == some (.ptr 0 736) && w127.S2.reg .rsp == some (.ptr 0 32) &&
    w127.S2.reg .r13 == some (.reg .rax) && w127.S2.reg .r15 == some (.load 0 128 8) &&
    loadSym w127.S2.mem 0 64 8 == .reg .r15 &&
loadSym w127.S2.mem 0 38 1 == .un (.bytes 0 1) .W64 (.ite (.not (.cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg
      .rbx)) (.lit 0))) (.lit 1) (.lit 0)) && loadSym w127.S2.mem 0 432 8 == .lit 0 &&
    loadSym w127.S2.mem 0 424 8 == .reg .rax && loadSym w127.S2.mem 0 416 8 == .reg .rbx &&
    writesWithin w127.S2 [(0, 38, 39), (0, 64, 72), (0, 416, 440)] && w127.S2.regions == [1424]) = true := by
  decide +kernel

theorem w141_ok : (keeps w141.S0 [.rax, .rbx, .rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w141.S0.reg .rsi == some (.reg .r15) && w141.S0.reg .rdi == some (.ptr 0 736) &&
    w141.S0.reg .rbp == some (.ptr 0 736) && w141.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w141.S0.mem 0 24 8 == .retAddr && writesWithin w141.S0 [(0, 24, 32)] &&
    w141.S0.regions == [1424]) = true := by
  decide +kernel

theorem w146_ok : (keeps w146.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w146.S0.reg .rbx == some (.bin .add .W64 (.lit 48) (.reg .rbx)) && w146.S0.reg .rbp == some (.ptr 0 736) &&
    w146.S0.reg .rsp == some (.ptr 0 32) && w146.S0.reg .r15 == some (.bin .add .W64 (.lit 160) (.reg .r15)) &&
    loadSym w146.S0.mem 1 24 8 == .load 0 760 8 && loadSym w146.S0.mem 1 16 8 == .load 0 752 8 &&
    loadSym w146.S0.mem 1 8 8 == .load 0 744 8 && loadSym w146.S0.mem 1 0 8 == .load 0 736 8 &&
    loadSym w146.S0.mem 1 40 8 == .load 0 776 8 && loadSym w146.S0.mem 1 32 8 == .load 0 768 8 &&
    writesWithin w146.S0 [(1, 0, 48)] && w146.S0.regions == [1424, 48] &&
    keeps w146.S1 [.rsi, .rdi, .r8, .r9, .r10, .r11, .r12] &&
w146.S1.reg .rax == some (.bin .add .W64 (.load 0 424 8) (.bin .shl .W64 (.bin .add .W64 (.load 0 120 8) (.bin .mul
      .W64 (.load 0 120 8) (.lit 2))) (.lit 4))) &&
    w146.S1.reg .rbx == some (.bin .add .W64 (.lit 48) (.reg .rbx)) && w146.S1.reg .rcx == some (.load 0 120 8) &&
    w146.S1.reg .rdx == some (.load 0 424 8) && w146.S1.reg .rbp == some (.ptr 0 736) &&
    w146.S1.reg .rsp == some (.ptr 0 32) && w146.S1.reg .r13 == some (.load 0 112 8) &&
    w146.S1.reg .r14 == some (.load 0 80 8) && w146.S1.reg .r15 == some (.load 0 64 8) &&
    loadSym w146.S1.mem 0 40 8 == .load 0 424 8 && loadSym w146.S1.mem 0 48 8 == .load 0 120 8 &&
    loadSym w146.S1.mem 0 352 8 == .load 0 120 8 && loadSym w146.S1.mem 0 344 8 == .load 0 424 8 &&
    loadSym w146.S1.mem 0 336 8 == .load 0 416 8 && loadSym w146.S1.mem 1 24 8 == .load 0 760 8 &&
    loadSym w146.S1.mem 1 16 8 == .load 0 752 8 && loadSym w146.S1.mem 1 8 8 == .load 0 744 8 &&
    loadSym w146.S1.mem 1 0 8 == .load 0 736 8 && loadSym w146.S1.mem 1 40 8 == .load 0 776 8 &&
    loadSym w146.S1.mem 1 32 8 == .load 0 768 8 && writesWithin w146.S1 [(0, 40, 56), (0, 336, 360), (1, 0, 48)] &&
    w146.S1.regions == [1424, 48]) = true := by
  decide +kernel

theorem w174_ok : (keeps w174.S0 [.rbx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
w174.S0.reg .rax == some (.bin .merge .W8 (.bin .shr .W64 (.load 1 16 8) (.lit 58)) (.ite (.not (.cmp .eq .W64 (.bin
      .shr .W64 (.load 1 16 8) (.lit 58)) (.lit 0))) (.lit 1) (.lit 0))) &&
    w174.S0.reg .rdx == some (.load 1 16 8) && w174.S0.reg .rdi == some (.bin .shl .W64 (.load 1 16 8) (.lit 6)) &&
    w174.S0.reg .rbp == some (.ptr 0 736) && w174.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym w174.S0.mem 0 64 8 == .reg .r15 && writesWithin w174.S0 [(0, 64, 72)] && w174.S0.regions == [1424, 24] &&
    keeps w174.S1 [.r8, .r9, .r10, .r11, .r12] && w174.S1.reg .rax == some (.lit 1) &&
    w174.S1.reg .rbx == some (.load 1 16 8) && w174.S1.reg .rcx == some (.lit 0) &&
    w174.S1.reg .rdx == some (.load 1 16 8) && w174.S1.reg .rsi == some (.load 1 16 8) &&
    w174.S1.reg .rdi == some (.ptr 0 960) && w174.S1.reg .rbp == some (.ptr 0 736) &&
    w174.S1.reg .rsp == some (.ptr 0 24) && w174.S1.reg .r13 == some (.lit 288230376151711743) &&
    w174.S1.reg .r14 == some (.ptr 0 960) && w174.S1.reg .r15 == some (.load 1 8 8) &&
    loadSym w174.S1.mem 0 24 8 == .retAddr && loadSym w174.S1.mem 0 976 8 == .lit 0 &&
    loadSym w174.S1.mem 0 968 8 == .lit 1 && loadSym w174.S1.mem 0 960 8 == .lit 0 &&
    loadSym w174.S1.mem 0 80 8 == .reg .r14 && loadSym w174.S1.mem 0 112 8 == .reg .r13 &&
    loadSym w174.S1.mem 0 64 8 == .reg .r15 &&
    writesWithin w174.S1 [(0, 24, 32), (0, 64, 72), (0, 80, 88), (0, 112, 120), (0, 960, 984)] &&
    w174.S1.regions == [1424, 24] && keeps w174.S2 [.r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w174.S2.reg .rax == some (.reg .r15) && w174.S2.reg .rbx == some (.load 1 16 8) &&
    w174.S2.reg .rdx == some (.load 1 16 8) && w174.S2.reg .rsi == some (.lit 1) &&
    w174.S2.reg .rdi == some (.bin .shl .W64 (.load 1 16 8) (.lit 6)) && w174.S2.reg .rbp == some (.ptr 0 736) &&
    w174.S2.reg .rsp == some (.ptr 0 24) && w174.S2.reg .r15 == some (.load 1 8 8) &&
    loadSym w174.S2.mem 0 24 8 == .retAddr && loadSym w174.S2.mem 0 64 8 == .reg .r15 &&
    writesWithin w174.S2 [(0, 24, 32), (0, 64, 72)] && w174.S2.regions == [1424, 24] &&
    keeps w174.S3 [.rax, .rbx, .rsi, .rdi, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w174.S3.reg .rcx == some (.reg .rdx) && w174.S3.reg .rdx == some (.bin .add .W64 (.reg .rdx) (.lit 48)) &&
    w174.S3.reg .rbp == some (.ptr 0 736) && w174.S3.reg .rsp == some (.ptr 0 32) &&
    w174.S3.reg .r8 == some (.lit 0) && w174.S3.mem == [] && w174.S3.regions == [1424, 24]) = true := by
  decide +kernel

theorem w180_ok : (
    keeps w180.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w180.S0.reg .rbp == some (.ptr 0 736) && w180.S0.reg .rsp == some (.ptr 0 32) && w180.S0.mem == [] &&
    w180.S0.regions == [1424, 24] &&
    keeps w180.S1 [.rax, .rbx, .rcx, .rdx, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w180.S1.reg .rsi == some (.bin .add .W64 (.reg .r8) (.lit 24)) &&
    w180.S1.reg .rdi == some (.bin .add .W64 (.lit 64) (.load 1 8 8)) && w180.S1.reg .rbp == some (.ptr 0 736) &&
    w180.S1.reg .rsp == some (.ptr 0 32) && w180.S1.reg .r8 == some (.load 1 16 8) && w180.S1.mem == [] &&
    w180.S1.regions == [1424, 24]) = true := by
  decide +kernel

theorem w187_ok : (keeps w187.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w187.S0.reg .rbp == some (.ptr 0 736) && w187.S0.reg .rsp == some (.ptr 0 32) &&
    w187.S0.reg .r8 == some (.reg .rsi) && w187.S0.mem == [] && w187.S0.regions == [1424] &&
    keeps w187.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r11, .r12, .r13, .r14, .r15] &&
    w187.S1.reg .rbp == some (.ptr 0 736) && w187.S1.reg .rsp == some (.ptr 0 32) &&
    w187.S1.reg .r8 == some (.bin .sub .W64 (.reg .r8) (.lit 1)) && w187.S1.reg .r9 == some (.reg .rdi) &&
    w187.S1.reg .r10 == some (.lit 0) && w187.S1.mem == [] && w187.S1.regions == [1424]) = true := by
  decide +kernel

theorem w193_ok : (keeps w193.S0 [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w193.S0.reg .rbx == some (.load 0 40 8) && w193.S0.reg .rsi == some (.load 0 48 8) &&
    w193.S0.reg .rdi == some (.load 0 40 8) && w193.S0.reg .rbp == some (.ptr 0 736) &&
    w193.S0.reg .rsp == some (.ptr 0 24) && loadSym w193.S0.mem 0 24 8 == .retAddr &&
    loadSym w193.S0.mem 1 0 8 == .lit 18446744073709551615 && loadSym w193.S0.mem 1 8 8 == .lit 2 &&
    writesWithin w193.S0 [(0, 24, 32), (1, 0, 16)] && w193.S0.regions == [1424, 16] &&
    keeps w193.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r12, .r13, .r14, .r15] &&
    w193.S1.reg .rbp == some (.ptr 0 736) && w193.S1.reg .rsp == some (.ptr 0 32) &&
    w193.S1.reg .r10 == some (.bin .add .W64 (.reg .r10) (.lit 1)) && w193.S1.reg .r11 == some (.lit 0) &&
    w193.S1.mem == [] && w193.S1.regions == [1424, 16]) = true := by
  decide +kernel

theorem w198_ok : (keeps w198.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w198.S0.reg .rbp == some (.ptr 0 736) && w198.S0.reg .rsp == some (.ptr 0 32) &&
    w198.S0.reg .r9 == some (.bin .add .W64 (.lit 32) (.reg .r9)) && w198.S0.mem == [] &&
    w198.S0.regions == [1424, 65, 16] &&
    keeps w198.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r12, .r13, .r14, .r15] &&
    w198.S1.reg .rbx == some (.bin .merge .W8 (.reg .rbx) (.un .trunc .W8 (.load 1 0 1))) &&
    w198.S1.reg .rbp == some (.bin .merge .W8 (.ptr 0 736) (.un .trunc .W8 (.load 1 64 1))) &&
    w198.S1.reg .rsp == some (.ptr 0 32) && w198.S1.reg .r11 == some (.bin .add .W64 (.reg .r11) (.lit 1)) &&
    w198.S1.mem == [] && w198.S1.regions == [1424, 65, 16] &&
    keeps w198.S2 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r12, .r13, .r14, .r15] &&
    w198.S2.reg .rbx == some (.bin .merge .W8 (.reg .rbx) (.un .trunc .W8 (.load 1 0 1))) &&
    w198.S2.reg .rdi == some (.bin .add .W64 (.lit 64) (.reg .rdi)) &&
    w198.S2.reg .rbp == some (.bin .merge .W8 (.ptr 0 736) (.un .trunc .W8 (.load 1 64 1))) &&
    w198.S2.reg .rsp == some (.ptr 0 32) && w198.S2.reg .r11 == some (.bin .add .W64 (.reg .r11) (.lit 1)) &&
    w198.S2.mem == [] && w198.S2.regions == [1424, 65, 16] &&
    keeps w198.S3 [.rax, .rcx, .rdx, .r8, .r9, .r10, .r12, .r13, .r14, .r15] &&
    w198.S3.reg .rbx == some (.load 0 40 8) && w198.S3.reg .rsi == some (.load 0 48 8) &&
    w198.S3.reg .rdi == some (.load 0 40 8) &&
    w198.S3.reg .rbp == some (.bin .merge .W8 (.ptr 0 736) (.un .trunc .W8 (.load 1 64 1))) &&
    w198.S3.reg .rsp == some (.ptr 0 24) && w198.S3.reg .r11 == some (.bin .add .W64 (.reg .r11) (.lit 1)) &&
    loadSym w198.S3.mem 0 24 8 == .retAddr && loadSym w198.S3.mem 2 0 8 == .lit 18446744073709551615 &&
    loadSym w198.S3.mem 2 8 8 == .lit 2 && writesWithin w198.S3 [(0, 24, 32), (2, 0, 16)] &&
    w198.S3.regions == [1424, 65, 16]) = true := by
  decide +kernel

theorem w227_ok : (keeps w227.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w227.S0.reg .rbx == some (.load 0 1352 8) && w227.S0.reg .rbp == some (.load 0 1392 8) &&
    w227.S0.reg .rsp == some (.ptr 0 1408) && w227.S0.reg .r12 == some (.load 0 1360 8) &&
    w227.S0.reg .r13 == some (.load 0 1368 8) && w227.S0.reg .r14 == some (.load 0 1376 8) &&
    w227.S0.reg .r15 == some (.load 0 1384 8) && w227.S0.mem == [] && w227.S0.regions == [1424, 16, 16] &&
    keeps w227.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w227.S1.reg .rdi == some (.load 2 8 8) && w227.S1.reg .rbp == some (.ptr 0 736) &&
    w227.S1.reg .rsp == some (.ptr 0 24) && loadSym w227.S1.mem 0 24 8 == .retAddr &&
    writesWithin w227.S1 [(0, 24, 32)] && w227.S1.regions == [1424, 16, 16] &&
    keeps w227.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w227.S2.reg .rdi == some (.load 1 8 8) && w227.S2.reg .rbp == some (.ptr 0 736) &&
    w227.S2.reg .rsp == some (.ptr 0 24) && loadSym w227.S2.mem 0 24 8 == .retAddr &&
    writesWithin w227.S2 [(0, 24, 32)] && w227.S2.regions == [1424, 16, 16] &&
    keeps w227.S3 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w227.S3.reg .rdi == some (.reg .rbx) && w227.S3.reg .rbp == some (.ptr 0 736) &&
    w227.S3.reg .rsp == some (.ptr 0 24) && loadSym w227.S3.mem 0 24 8 == .retAddr &&
    writesWithin w227.S3 [(0, 24, 32)] && w227.S3.regions == [1424, 16, 16]) = true := by
  decide +kernel

theorem w231_ok : (keeps w231.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w231.S0.reg .rbx == some (.load 0 1352 8) && w231.S0.reg .rbp == some (.load 0 1392 8) &&
    w231.S0.reg .rsp == some (.ptr 0 1408) && w231.S0.reg .r12 == some (.load 0 1360 8) &&
    w231.S0.reg .r13 == some (.load 0 1368 8) && w231.S0.reg .r14 == some (.load 0 1376 8) &&
    w231.S0.reg .r15 == some (.load 0 1384 8) && w231.S0.mem == [] && w231.S0.regions == [1424, 16, 16] &&
    keeps w231.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w231.S1.reg .rdi == some (.load 2 8 8) && w231.S1.reg .rbp == some (.ptr 0 736) &&
    w231.S1.reg .rsp == some (.ptr 0 24) && loadSym w231.S1.mem 0 24 8 == .retAddr &&
    writesWithin w231.S1 [(0, 24, 32)] && w231.S1.regions == [1424, 16, 16] &&
    keeps w231.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w231.S2.reg .rdi == some (.load 1 8 8) && w231.S2.reg .rbp == some (.ptr 0 736) &&
    w231.S2.reg .rsp == some (.ptr 0 24) && loadSym w231.S2.mem 0 24 8 == .retAddr &&
    writesWithin w231.S2 [(0, 24, 32)] && w231.S2.regions == [1424, 16, 16]) = true := by
  decide +kernel

theorem w252_ok : (keeps w252.S0 [.rax, .rbx, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w252.S0.reg .rcx == some (.reg .rbx) && w252.S0.reg .rdx == some (.reg .rbx) &&
    w252.S0.reg .rsi == some (.reg .rbx) && w252.S0.reg .rdi == some (.ptr 0 960) &&
    w252.S0.reg .rbp == some (.ptr 0 736) && w252.S0.reg .rsp == some (.ptr 0 24) &&
    w252.S0.reg .r13 == some (.lit 288230376151711743) && w252.S0.reg .r14 == some (.ptr 0 960) &&
    loadSym w252.S0.mem 0 24 8 == .retAddr && loadSym w252.S0.mem 0 976 8 == .lit 0 &&
    loadSym w252.S0.mem 0 968 8 == .reg .rax && loadSym w252.S0.mem 0 960 8 == .reg .rbx &&
    loadSym w252.S0.mem 0 80 8 == .reg .r14 && loadSym w252.S0.mem 0 112 8 == .reg .r13 &&
    writesWithin w252.S0 [(0, 24, 32), (0, 80, 88), (0, 112, 120), (0, 960, 984)] && w252.S0.regions == [1424] &&
    keeps w252.S1 [.rax, .rbx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w252.S1.reg .rcx == some (.reg .rbx) && w252.S1.reg .rdx == some (.reg .rbx) &&
    w252.S1.reg .rbp == some (.ptr 0 736) && w252.S1.reg .rsp == some (.ptr 0 32) && w252.S1.mem == [] &&
    w252.S1.regions == [1424]) = true := by
  decide +kernel

theorem w273_ok : (keeps w273.S0 [.rdx, .r9, .r10, .r11, .r12] && w273.S0.reg .rax == some (.lit 1) &&
    w273.S0.reg .rbx == some (.load 0 976 8) && w273.S0.reg .rcx == some (.lit 0) &&
    w273.S0.reg .rsi == some (.load 1 16 8) && w273.S0.reg .rdi == some (.ptr 0 960) &&
    w273.S0.reg .rbp == some (.load 0 968 8) && w273.S0.reg .rsp == some (.ptr 0 24) &&
    w273.S0.reg .r8 == some (.load 0 80 8) && w273.S0.reg .r13 == some (.load 1 16 8) &&
    w273.S0.reg .r14 == some (.ptr 0 960) && w273.S0.reg .r15 == some (.load 1 8 8) &&
    loadSym w273.S0.mem 0 24 8 == .retAddr && loadSym w273.S0.mem 0 976 8 == .lit 0 &&
    loadSym w273.S0.mem 0 968 8 == .lit 1 && loadSym w273.S0.mem 0 960 8 == .lit 0 &&
    loadSym w273.S0.mem 0 152 8 == .load 0 960 8 &&
    writesWithin w273.S0 [(0, 24, 32), (0, 152, 160), (0, 960, 984)] && w273.S0.regions == [1424, 24] &&
    keeps w273.S1 [.rdx, .r9, .r10, .r11, .r12, .r13] && w273.S1.reg .rax == some (.load 0 960 8) &&
    w273.S1.reg .rbx == some (.load 0 976 8) && w273.S1.reg .rsi == some (.lit 1) &&
    w273.S1.reg .rdi == some (.bin .shl .W64 (.load 1 16 8) (.lit 6)) && w273.S1.reg .rbp == some (.load 0 968 8) &&
    w273.S1.reg .rsp == some (.ptr 0 24) && w273.S1.reg .r8 == some (.load 0 80 8) &&
    w273.S1.reg .r14 == some (.load 1 16 8) && w273.S1.reg .r15 == some (.load 1 8 8) &&
    loadSym w273.S1.mem 0 24 8 == .retAddr && loadSym w273.S1.mem 0 152 8 == .load 0 960 8 &&
    writesWithin w273.S1 [(0, 24, 32), (0, 152, 160)] && w273.S1.regions == [1424, 24] &&
    keeps w273.S2 [.rdx, .rsi, .r9, .r10, .r11, .r12, .r13, .r15] &&
w273.S2.reg .rax == some (.bin .merge .W8 (.reg .rax) (.ite (.and (.not (.cmp .ult .W64 (.load 1 16 8) (.reg .r13)))
      (.not (.cmp .eq .W64 (.load 1 16 8) (.reg .r13)))) (.lit 1) (.lit 0))) &&
    w273.S2.reg .rbx == some (.load 0 976 8) && w273.S2.reg .rdi == some (.bin .shl .W64 (.load 1 16 8) (.lit 6)) &&
    w273.S2.reg .rbp == some (.load 0 968 8) && w273.S2.reg .rsp == some (.ptr 0 32) &&
    w273.S2.reg .r8 == some (.load 0 80 8) && w273.S2.reg .r14 == some (.load 1 16 8) && w273.S2.mem == [] &&
    w273.S2.regions == [1424, 24] && keeps w273.S3 [.r9, .r10, .r11, .r12, .r13] &&
    w273.S3.reg .rax == some (.ptr 0 768) && w273.S3.reg .rbx == some (.load 0 976 8) &&
    w273.S3.reg .rcx == some (.ptr 0 432) &&
    w273.S3.reg .rdx == some (.bin .add .W64 (.load 0 968 8) (.bin .shl .W64 (.load 0 976 8) (.lit 6))) &&
    w273.S3.reg .rsi == some (.lit 0) && w273.S3.reg .rdi == some (.un .neg .W64 (.reg .rbx)) &&
    w273.S3.reg .rbp == some (.load 0 968 8) && w273.S3.reg .rsp == some (.ptr 0 32) &&
    w273.S3.reg .r8 == some (.load 0 80 8) && w273.S3.reg .r14 == some (.ptr 0 960) &&
    w273.S3.reg .r15 == some (.bin .add .W64 (.lit 32) (.reg .r15)) && w273.S3.mem == [] &&
    w273.S3.regions == [1424, 24]) = true := by
  decide +kernel

theorem w287_ok : (keeps w287.S0 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] && w287.S0.reg .rax == some (.ptr
    0 768) && w287.S0.reg .rcx == some (.ptr 0 432) && w287.S0.reg .rdx == some (.bin .add .W64 (.lit 64) (.reg .rdx))
    && w287.S0.reg .rsi == some (.bin .sub .W64 (.reg .rsi) (.lit 1)) && w287.S0.reg .rsp == some (.ptr 0 32) &&
    w287.S0.reg .r14 == some (.ptr 0 960) && w287.S0.reg .r15 == some (.bin .add .W64 (.lit 2468) (.reg .r15)) &&
    loadSym w287.S0.mem 2 24 8 == .load 1 24 8 && loadSym w287.S0.mem 2 16 8 == .load 1 16 8 && loadSym w287.S0.mem 2 8
    8 == .load 1 8 8 && loadSym w287.S0.mem 2 0 8 == .load 1 0 8 && loadSym w287.S0.mem 2 56 8 == .load 1 56 8 &&
    loadSym w287.S0.mem 2 48 8 == .load 1 48 8 && loadSym w287.S0.mem 2 40 8 == .load 1 40 8 && loadSym w287.S0.mem 2 32
    8 == .load 1 32 8 && loadSym w287.S0.mem 0 792 8 == .load 1 56 8 && loadSym w287.S0.mem 0 784 8 == .load 1 48 8 &&
    loadSym w287.S0.mem 0 776 8 == .load 1 40 8 && loadSym w287.S0.mem 0 768 8 == .load 1 32 8 && loadSym w287.S0.mem 0
    760 8 == .load 1 24 8 && loadSym w287.S0.mem 0 752 8 == .load 1 16 8 && loadSym w287.S0.mem 0 744 8 == .load 1 8 8
    && loadSym w287.S0.mem 0 736 8 == .load 1 0 8 && loadSym w287.S0.mem 0 440 8 == .load 1 24 8 && loadSym w287.S0.mem
    0 432 8 == .load 1 16 8 && loadSym w287.S0.mem 0 424 8 == .load 1 8 8 && loadSym w287.S0.mem 0 416 8 == .load 1 0 8
    && writesWithin w287.S0 [(0, 416, 448), (0, 736, 800), (2, 0, 64)] && w287.S0.regions == [1424, 64, 64, 24] && keeps
    w287.S1 [.rbp, .r8, .r9, .r10, .r11, .r12] && w287.S1.reg .rax == some (.lit 1) && w287.S1.reg .rbx == some (.bin
    .sub .W64 (.reg .rbx) (.bin .sub .W64 (.reg .rsi) (.lit 1))) && w287.S1.reg .rcx == some (.lit 0) && w287.S1.reg
    .rdx == some (.bin .add .W64 (.lit 64) (.reg .rdx)) && w287.S1.reg .rsi == some (.load 3 16 8) && w287.S1.reg .rdi
    == some (.ptr 0 960) && w287.S1.reg .rsp == some (.ptr 0 24) && w287.S1.reg .r13 == some (.load 3 16 8) &&
    w287.S1.reg .r14 == some (.ptr 0 960) && w287.S1.reg .r15 == some (.load 3 8 8) && loadSym w287.S1.mem 0 24 8 ==
    .retAddr && loadSym w287.S1.mem 0 976 8 == .lit 0 && loadSym w287.S1.mem 0 968 8 == .lit 1 && loadSym w287.S1.mem 0
    960 8 == .lit 0 && loadSym w287.S1.mem 0 152 8 == .load 0 960 8 && loadSym w287.S1.mem 2 24 8 == .load 1 24 8 &&
    loadSym w287.S1.mem 2 16 8 == .load 1 16 8 && loadSym w287.S1.mem 2 8 8 == .load 1 8 8 && loadSym w287.S1.mem 2 0 8
    == .load 1 0 8 && loadSym w287.S1.mem 2 56 8 == .load 1 56 8 && loadSym w287.S1.mem 2 48 8 == .load 1 48 8 &&
    loadSym w287.S1.mem 2 40 8 == .load 1 40 8 && loadSym w287.S1.mem 2 32 8 == .load 1 32 8 && loadSym w287.S1.mem 0
    792 8 == .load 1 56 8 && loadSym w287.S1.mem 0 784 8 == .load 1 48 8 && loadSym w287.S1.mem 0 776 8 == .load 1 40 8
    && loadSym w287.S1.mem 0 768 8 == .load 1 32 8 && loadSym w287.S1.mem 0 760 8 == .load 1 24 8 && loadSym w287.S1.mem
    0 752 8 == .load 1 16 8) = true := by
  decide +kernel

theorem w287_ok_2 : (loadSym w287.S1.mem 0 744 8 == .load 1 8 8 && loadSym w287.S1.mem 0 736 8 == .load 1 0 8 && loadSym
    w287.S1.mem 0 440 8 == .load 1 24 8 && loadSym w287.S1.mem 0 432 8 == .load 1 16 8 && loadSym w287.S1.mem 0 424 8 ==
    .load 1 8 8 && loadSym w287.S1.mem 0 416 8 == .load 1 0 8 && writesWithin w287.S1 [(0, 24, 32), (0, 152, 160), (0,
    416, 448), (0, 736, 800), (0, 960, 984), (2, 0, 64)] && w287.S1.regions == [1424, 64, 64, 24] && keeps w287.S2
    [.rbp, .r8, .r9, .r10, .r11, .r12, .r13] && w287.S2.reg .rax == some (.load 0 960 8) && w287.S2.reg .rbx == some
    (.bin .sub .W64 (.reg .rbx) (.bin .sub .W64 (.reg .rsi) (.lit 1))) && w287.S2.reg .rdx == some (.bin .add .W64 (.lit
    64) (.reg .rdx)) && w287.S2.reg .rsi == some (.lit 1) && w287.S2.reg .rdi == some (.bin .shl .W64 (.load 3 16 8)
    (.lit 6)) && w287.S2.reg .rsp == some (.ptr 0 24) && w287.S2.reg .r14 == some (.load 3 16 8) && w287.S2.reg .r15 ==
    some (.load 3 8 8) && loadSym w287.S2.mem 0 24 8 == .retAddr && loadSym w287.S2.mem 0 152 8 == .load 0 960 8 &&
    loadSym w287.S2.mem 2 24 8 == .load 1 24 8 && loadSym w287.S2.mem 2 16 8 == .load 1 16 8 && loadSym w287.S2.mem 2 8
    8 == .load 1 8 8 && loadSym w287.S2.mem 2 0 8 == .load 1 0 8 && loadSym w287.S2.mem 2 56 8 == .load 1 56 8 &&
    loadSym w287.S2.mem 2 48 8 == .load 1 48 8 && loadSym w287.S2.mem 2 40 8 == .load 1 40 8 && loadSym w287.S2.mem 2 32
    8 == .load 1 32 8 && loadSym w287.S2.mem 0 792 8 == .load 1 56 8 && loadSym w287.S2.mem 0 784 8 == .load 1 48 8 &&
    loadSym w287.S2.mem 0 776 8 == .load 1 40 8 && loadSym w287.S2.mem 0 768 8 == .load 1 32 8 && loadSym w287.S2.mem 0
    760 8 == .load 1 24 8 && loadSym w287.S2.mem 0 752 8 == .load 1 16 8 && loadSym w287.S2.mem 0 744 8 == .load 1 8 8
    && loadSym w287.S2.mem 0 736 8 == .load 1 0 8 && loadSym w287.S2.mem 0 440 8 == .load 1 24 8 && loadSym w287.S2.mem
    0 432 8 == .load 1 16 8 && loadSym w287.S2.mem 0 424 8 == .load 1 8 8 && loadSym w287.S2.mem 0 416 8 == .load 1 0 8
    && writesWithin w287.S2 [(0, 24, 32), (0, 152, 160), (0, 416, 448), (0, 736, 800), (2, 0, 64)] && w287.S2.regions ==
    [1424, 64, 64, 24] && keeps w287.S3 [.rbp, .r8, .r9, .r10, .r11, .r12, .r13] && w287.S3.reg .rax == some (.bin
    .merge .W8 (.ptr 0 768) (.ite (.and (.not (.cmp .ult .W64 (.load 3 16 8) (.reg .r13))) (.not (.cmp .eq .W64 (.load 3
    16 8) (.reg .r13)))) (.lit 1) (.lit 0))) && w287.S3.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.bin .sub .W64
    (.reg .rsi) (.lit 1))) && w287.S3.reg .rdx == some (.bin .add .W64 (.lit 64) (.reg .rdx)) && w287.S3.reg .rsi ==
    some (.bin .sub .W64 (.reg .rsi) (.lit 1)) && w287.S3.reg .rdi == some (.bin .shl .W64 (.load 3 16 8) (.lit 6)) &&
    w287.S3.reg .rsp == some (.ptr 0 32) && w287.S3.reg .r14 == some (.load 3 16 8) && w287.S3.reg .r15 == some (.bin
    .add .W64 (.lit 2468) (.reg .r15)) && loadSym w287.S3.mem 2 24 8 == .load 1 24 8 && loadSym w287.S3.mem 2 16 8 ==
    .load 1 16 8 && loadSym w287.S3.mem 2 8 8 == .load 1 8 8 && loadSym w287.S3.mem 2 0 8 == .load 1 0 8 && loadSym
    w287.S3.mem 2 56 8 == .load 1 56 8 && loadSym w287.S3.mem 2 48 8 == .load 1 48 8 && loadSym w287.S3.mem 2 40 8 ==
    .load 1 40 8 && loadSym w287.S3.mem 2 32 8 == .load 1 32 8 && loadSym w287.S3.mem 0 792 8 == .load 1 56 8 && loadSym
    w287.S3.mem 0 784 8 == .load 1 48 8) = true := by
  decide +kernel

theorem w287_ok_3 : (loadSym w287.S3.mem 0 776 8 == .load 1 40 8 && loadSym w287.S3.mem 0 768 8 == .load 1 32 8 &&
    loadSym w287.S3.mem 0 760 8 == .load 1 24 8 && loadSym w287.S3.mem 0 752 8 == .load 1 16 8 && loadSym w287.S3.mem 0
    744 8 == .load 1 8 8 && loadSym w287.S3.mem 0 736 8 == .load 1 0 8 && loadSym w287.S3.mem 0 440 8 == .load 1 24 8 &&
    loadSym w287.S3.mem 0 432 8 == .load 1 16 8 && loadSym w287.S3.mem 0 424 8 == .load 1 8 8 && loadSym w287.S3.mem 0
    416 8 == .load 1 0 8 && writesWithin w287.S3 [(0, 416, 448), (0, 736, 800), (2, 0, 64)] && w287.S3.regions == [1424,
    64, 64, 24]) = true := by
  decide +kernel

theorem w332_ok : (csOk w332.S0 && keeps w332.S0 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w332.S0.reg .rcx == some (.reg .r14) && w332.S0.reg .rsp == some (.ptr 0 32) && w332.S0.mem == [] &&
    w332.S0.regions == [1424] && keeps w332.S1 [.rax, .rbx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w332.S1.reg .rcx == some (.reg .r14) && w332.S1.reg .rsi == some (.reg .r14) &&
    w332.S1.reg .rdi == some (.ptr 0 960) && w332.S1.reg .rsp == some (.ptr 0 24) &&
    w332.S1.reg .r13 == some (.reg .r14) && w332.S1.reg .r14 == some (.ptr 0 960) &&
    loadSym w332.S1.mem 0 24 8 == .retAddr && loadSym w332.S1.mem 0 976 8 == .lit 0 &&
    loadSym w332.S1.mem 0 968 8 == .reg .rax && loadSym w332.S1.mem 0 960 8 == .reg .r14 &&
    writesWithin w332.S1 [(0, 24, 32), (0, 960, 984)] && w332.S1.regions == [1424]) = true := by
  decide +kernel

theorem w349_ok : (keeps w349.S0 [.rbp, .r10, .r11, .r12, .r13] && w349.S0.reg .rax == some (.load 0 960 8) &&
    w349.S0.reg .rbx == some (.load 0 48 8) && w349.S0.reg .rcx == some (.reg .rbx) &&
    w349.S0.reg .rdx == some (.reg .rbp) && w349.S0.reg .rsi == some (.lit 0) &&
    w349.S0.reg .rdi == some (.ptr 0 416) && w349.S0.reg .rsp == some (.ptr 0 24) &&
    w349.S0.reg .r8 == some (.load 0 40 8) && w349.S0.reg .r9 == some (.load 0 48 8) &&
    w349.S0.reg .r14 == some (.ptr 0 416) && w349.S0.reg .r15 == some (.load 0 40 8) &&
    loadSym w349.S0.mem 0 24 8 == .retAddr && loadSym w349.S0.mem 0 192 8 == .load 0 960 8 &&
    loadSym w349.S0.mem 0 104 8 == .load 0 976 8 && loadSym w349.S0.mem 0 136 8 == .load 0 968 8 &&
    writesWithin w349.S0 [(0, 24, 32), (0, 104, 112), (0, 136, 144), (0, 192, 200)] && w349.S0.regions == [1424] &&
    keeps w349.S1 [.rbx, .rbp, .r9, .r10, .r11, .r12] && w349.S1.reg .rax == some (.ptr 0 768) &&
    w349.S1.reg .rcx == some (.ptr 0 432) &&
    w349.S1.reg .rdx == some (.bin .add .W64 (.load 0 968 8) (.bin .shl .W64 (.load 0 976 8) (.lit 6))) &&
    w349.S1.reg .rsi == some (.lit 0) && w349.S1.reg .rdi == some (.load 0 968 8) &&
    w349.S1.reg .rsp == some (.ptr 0 32) && w349.S1.reg .r8 == some (.load 0 976 8) &&
    w349.S1.reg .r13 == some (.un .neg .W64 (.reg .r13)) && w349.S1.reg .r14 == some (.ptr 0 960) &&
    w349.S1.reg .r15 == some (.bin .add .W64 (.lit 32) (.reg .r15)) &&
    loadSym w349.S1.mem 0 136 8 == .load 0 968 8 && writesWithin w349.S1 [(0, 136, 144)] &&
    w349.S1.regions == [1424]) = true := by
  decide +kernel

theorem w362_ok : (keeps w362.S0 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] && w362.S0.reg .rax == some (.ptr
    0 768) && w362.S0.reg .rcx == some (.ptr 0 432) && w362.S0.reg .rdx == some (.bin .add .W64 (.lit 64) (.reg .rdx))
    && w362.S0.reg .rsi == some (.bin .sub .W64 (.reg .rsi) (.lit 1)) && w362.S0.reg .rsp == some (.ptr 0 32) &&
    w362.S0.reg .r14 == some (.ptr 0 960) && w362.S0.reg .r15 == some (.bin .add .W64 (.lit 7804) (.reg .r15)) &&
    loadSym w362.S0.mem 2 24 8 == .load 1 24 8 && loadSym w362.S0.mem 2 16 8 == .load 1 16 8 && loadSym w362.S0.mem 2 8
    8 == .load 1 8 8 && loadSym w362.S0.mem 2 0 8 == .load 1 0 8 && loadSym w362.S0.mem 2 56 8 == .load 1 56 8 &&
    loadSym w362.S0.mem 2 48 8 == .load 1 48 8 && loadSym w362.S0.mem 2 40 8 == .load 1 40 8 && loadSym w362.S0.mem 2 32
    8 == .load 1 32 8 && loadSym w362.S0.mem 0 792 8 == .load 1 56 8 && loadSym w362.S0.mem 0 784 8 == .load 1 48 8 &&
    loadSym w362.S0.mem 0 776 8 == .load 1 40 8 && loadSym w362.S0.mem 0 768 8 == .load 1 32 8 && loadSym w362.S0.mem 0
    760 8 == .load 1 24 8 && loadSym w362.S0.mem 0 752 8 == .load 1 16 8 && loadSym w362.S0.mem 0 744 8 == .load 1 8 8
    && loadSym w362.S0.mem 0 736 8 == .load 1 0 8 && loadSym w362.S0.mem 0 440 8 == .load 1 24 8 && loadSym w362.S0.mem
    0 432 8 == .load 1 16 8 && loadSym w362.S0.mem 0 424 8 == .load 1 8 8 && loadSym w362.S0.mem 0 416 8 == .load 1 0 8
    && writesWithin w362.S0 [(0, 416, 448), (0, 736, 800), (2, 0, 64)] && w362.S0.regions == [1424, 64, 64] && keeps
    w362.S1 [.rbp, .r10, .r11, .r12, .r13] && w362.S1.reg .rax == some (.load 0 960 8) && w362.S1.reg .rbx == some
    (.load 0 48 8) && w362.S1.reg .rcx == some (.reg .rbx) && w362.S1.reg .rdx == some (.reg .rbp) && w362.S1.reg .rsi
    == some (.lit 0) && w362.S1.reg .rdi == some (.ptr 0 416) && w362.S1.reg .rsp == some (.ptr 0 24) && w362.S1.reg .r8
    == some (.load 0 40 8) && w362.S1.reg .r9 == some (.load 0 48 8) && w362.S1.reg .r14 == some (.ptr 0 416) &&
    w362.S1.reg .r15 == some (.load 0 40 8) && loadSym w362.S1.mem 0 24 8 == .retAddr && loadSym w362.S1.mem 0 192 8 ==
    .load 0 960 8 && loadSym w362.S1.mem 0 104 8 == .bin .sub .W64 (.reg .r8) (.bin .sub .W64 (.reg .rsi) (.lit 1)) &&
    loadSym w362.S1.mem 2 24 8 == .load 1 24 8 && loadSym w362.S1.mem 2 16 8 == .load 1 16 8 && loadSym w362.S1.mem 2 8
    8 == .load 1 8 8 && loadSym w362.S1.mem 2 0 8 == .load 1 0 8 && loadSym w362.S1.mem 2 56 8 == .load 1 56 8 &&
    loadSym w362.S1.mem 2 48 8 == .load 1 48 8 && loadSym w362.S1.mem 2 40 8 == .load 1 40 8 && loadSym w362.S1.mem 2 32
    8 == .load 1 32 8 && loadSym w362.S1.mem 0 792 8 == .load 1 56 8 && loadSym w362.S1.mem 0 784 8 == .load 1 48 8 &&
    loadSym w362.S1.mem 0 776 8 == .load 1 40 8 && loadSym w362.S1.mem 0 768 8 == .load 1 32 8 && loadSym w362.S1.mem 0
    760 8 == .load 1 24 8 && loadSym w362.S1.mem 0 752 8 == .load 1 16 8 && loadSym w362.S1.mem 0 744 8 == .load 1 8 8)
    = true := by
  decide +kernel

theorem w362_ok_2 : (loadSym w362.S1.mem 0 736 8 == .load 1 0 8 && loadSym w362.S1.mem 0 440 8 == .load 1 24 8 &&
    loadSym w362.S1.mem 0 432 8 == .load 1 16 8 && loadSym w362.S1.mem 0 424 8 == .load 1 8 8 && loadSym w362.S1.mem 0
    416 8 == .load 1 0 8 && writesWithin w362.S1 [(0, 24, 32), (0, 104, 112), (0, 192, 200), (0, 416, 448), (0, 736,
    800), (2, 0, 64)] && w362.S1.regions == [1424, 64, 64]) = true := by
  decide +kernel

theorem w398_ok : (keeps w398.S0 [.rdx, .r8, .r9, .r10, .r11] && w398.S0.reg .rax == some (.load 0 112 8) && w398.S0.reg
    .rbx == some (.load 0 344 8) && w398.S0.reg .rcx == some (.load 0 424 8) && w398.S0.reg .rsi == some (.load 0 352 8)
    && w398.S0.reg .rdi == some (.load 0 344 8) && w398.S0.reg .rbp == some (.load 0 136 8) && w398.S0.reg .rsp == some
    (.ptr 0 24) && w398.S0.reg .r12 == some (.load 0 152 8) && w398.S0.reg .r13 == some (.load 0 192 8) && w398.S0.reg
    .r14 == some (.load 0 80 8) && w398.S0.reg .r15 == some (.load 0 64 8) && loadSym w398.S0.mem 0 24 8 == .retAddr &&
    loadSym w398.S0.mem 1 0 8 == .lit 18446744073709551615 && loadSym w398.S0.mem 1 24 8 == .load 0 440 8 && loadSym
    w398.S0.mem 1 16 8 == .load 0 432 8 && loadSym w398.S0.mem 1 8 8 == .load 0 424 8 && loadSym w398.S0.mem 0 592 8 ==
    .reg .rbp && writesWithin w398.S0 [(0, 24, 32), (0, 592, 600), (1, 0, 32)] && w398.S0.regions == [1424, 32] && keeps
    w398.S1 [.rbx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w398.S1.reg .rax == some (.load 0 112 8) && w398.S1.reg .rcx ==
    some (.load 0 424 8) && w398.S1.reg .rdi == some (.reg .rbp) && w398.S1.reg .rbp == some (.load 0 136 8) &&
    w398.S1.reg .rsp == some (.ptr 0 24) && w398.S1.reg .r12 == some (.load 0 152 8) && w398.S1.reg .r13 == some (.load
    0 192 8) && w398.S1.reg .r14 == some (.load 0 80 8) && w398.S1.reg .r15 == some (.load 0 64 8) && loadSym
    w398.S1.mem 0 24 8 == .retAddr && loadSym w398.S1.mem 1 0 8 == .lit 18446744073709551615 && loadSym w398.S1.mem 1 24
    8 == .load 0 440 8 && loadSym w398.S1.mem 1 16 8 == .load 0 432 8 && loadSym w398.S1.mem 1 8 8 == .load 0 424 8 &&
    loadSym w398.S1.mem 0 592 8 == .reg .rbp && writesWithin w398.S1 [(0, 24, 32), (0, 592, 600), (1, 0, 32)] &&
    w398.S1.regions == [1424, 32] && keeps w398.S2 [.rbx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w398.S2.reg .rax == some
    (.load 0 112 8) && w398.S2.reg .rcx == some (.load 0 424 8) && w398.S2.reg .rdi == some (.load 0 136 8) &&
    w398.S2.reg .rbp == some (.load 0 136 8) && w398.S2.reg .rsp == some (.ptr 0 24) && w398.S2.reg .r12 == some (.load
    0 152 8) && w398.S2.reg .r13 == some (.load 0 192 8) && w398.S2.reg .r14 == some (.load 0 440 8) && w398.S2.reg .r15
    == some (.load 0 64 8) && loadSym w398.S2.mem 0 24 8 == .retAddr && loadSym w398.S2.mem 1 0 8 == .lit
    18446744073709551615 && loadSym w398.S2.mem 1 24 8 == .load 0 440 8 && loadSym w398.S2.mem 1 16 8 == .load 0 432 8
    && loadSym w398.S2.mem 1 8 8 == .load 0 424 8 && loadSym w398.S2.mem 0 592 8 == .reg .rbp && writesWithin w398.S2
    [(0, 24, 32), (0, 592, 600), (1, 0, 32)] && w398.S2.regions == [1424, 32] && keeps w398.S3 [.rbx, .r10, .r11, .r12,
    .r15] && w398.S3.reg .rax == some (.load 0 504 8) && w398.S3.reg .rcx == some (.load 0 104 8) && w398.S3.reg .rdx ==
    some (.load 0 136 8)) = true := by
  decide +kernel

theorem w398_ok_2 : (w398.S3.reg .rsi == some (.lit 1) && w398.S3.reg .rdi == some (.ptr 0 416) && w398.S3.reg .rbp ==
    some (.load 0 416 8) && w398.S3.reg .rsp == some (.ptr 0 24) && w398.S3.reg .r8 == some (.reg .r15) && w398.S3.reg
    .r9 == some (.reg .rbx) && w398.S3.reg .r13 == some (.load 0 432 8) && w398.S3.reg .r14 == some (.ptr 0 416) &&
    loadSym w398.S3.mem 0 24 8 == .retAddr && loadSym w398.S3.mem 0 648 8 == .load 0 504 8 && loadSym w398.S3.mem 0 72 8
    == .load 0 496 8 && loadSym w398.S3.mem 0 264 8 == .load 0 488 8 && loadSym w398.S3.mem 0 656 8 == .load 0 480 8 &&
    loadSym w398.S3.mem 0 200 8 == .load 0 472 8 && loadSym w398.S3.mem 0 144 8 == .load 0 464 8 && loadSym w398.S3.mem
    0 664 8 == .load 0 456 8 && loadSym w398.S3.mem 0 256 8 == .load 0 448 8 && loadSym w398.S3.mem 0 96 8 == .load 0
    440 8 && loadSym w398.S3.mem 0 248 8 == .load 0 424 8 && loadSym w398.S3.mem 0 592 8 == .reg .rbp && writesWithin
    w398.S3 [(0, 24, 32), (0, 72, 80), (0, 96, 104), (0, 144, 152), (0, 200, 208), (0, 248, 272), (0, 592, 600), (0,
    648, 672)] && w398.S3.regions == [1424, 32]) = true := by
  decide +kernel

theorem w432_ok : (keeps w432.S0 [.r8, .r9, .r10, .r11] && w432.S0.reg .rax == some (.load 0 112 8) && w432.S0.reg .rbx
    == some (.load 0 344 8) && w432.S0.reg .rcx == some (.load 0 424 8) && w432.S0.reg .rdx == some (.load 0 424 8) &&
    w432.S0.reg .rsi == some (.load 0 352 8) && w432.S0.reg .rdi == some (.load 0 344 8) && w432.S0.reg .rbp == some
    (.load 0 136 8) && w432.S0.reg .rsp == some (.ptr 0 24) && w432.S0.reg .r12 == some (.load 0 152 8) && w432.S0.reg
    .r13 == some (.load 0 192 8) && w432.S0.reg .r14 == some (.load 0 80 8) && w432.S0.reg .r15 == some (.load 0 64 8)
    && loadSym w432.S0.mem 0 24 8 == .retAddr && loadSym w432.S0.mem 1 0 8 == .lit 18446744073709551615 && loadSym
    w432.S0.mem 1 24 8 == .load 0 440 8 && loadSym w432.S0.mem 1 16 8 == .load 0 432 8 && loadSym w432.S0.mem 1 8 8 ==
    .load 0 424 8 && loadSym w432.S0.mem 0 40 8 == .load 0 424 8 && writesWithin w432.S0 [(0, 24, 32), (0, 40, 48), (1,
    0, 32)] && w432.S0.regions == [1424, 32, 24] && keeps w432.S1 [.rsi, .r8, .r9, .r10, .r11] && w432.S1.reg .rax ==
    some (.load 0 112 8) && w432.S1.reg .rbx == some (.load 0 432 8) && w432.S1.reg .rcx == some (.load 0 424 8) &&
    w432.S1.reg .rdx == some (.load 0 424 8) && w432.S1.reg .rdi == some (.load 0 592 8) && w432.S1.reg .rbp == some
    (.load 0 136 8) && w432.S1.reg .rsp == some (.ptr 0 24) && w432.S1.reg .r12 == some (.load 0 152 8) && w432.S1.reg
    .r13 == some (.load 0 192 8) && w432.S1.reg .r14 == some (.load 0 80 8) && w432.S1.reg .r15 == some (.load 0 64 8)
    && loadSym w432.S1.mem 0 24 8 == .retAddr && loadSym w432.S1.mem 1 0 8 == .lit 18446744073709551615 && loadSym
    w432.S1.mem 1 24 8 == .load 0 440 8 && loadSym w432.S1.mem 1 16 8 == .load 0 432 8 && loadSym w432.S1.mem 1 8 8 ==
    .load 0 424 8 && loadSym w432.S1.mem 0 40 8 == .load 0 424 8 && writesWithin w432.S1 [(0, 24, 32), (0, 40, 48), (1,
    0, 32)] && w432.S1.regions == [1424, 32, 24] && keeps w432.S2 [.rsi, .r8, .r9, .r10, .r11] && w432.S2.reg .rax ==
    some (.load 0 112 8) && w432.S2.reg .rbx == some (.load 0 432 8) && w432.S2.reg .rcx == some (.load 0 424 8) &&
    w432.S2.reg .rdx == some (.load 0 424 8) && w432.S2.reg .rdi == some (.load 0 136 8) && w432.S2.reg .rbp == some
    (.load 0 136 8) && w432.S2.reg .rsp == some (.ptr 0 24) && w432.S2.reg .r12 == some (.load 0 152 8) && w432.S2.reg
    .r13 == some (.load 0 192 8) && w432.S2.reg .r14 == some (.load 0 440 8) && w432.S2.reg .r15 == some (.load 0 64 8)
    && loadSym w432.S2.mem 0 24 8 == .retAddr && loadSym w432.S2.mem 1 0 8 == .lit 18446744073709551615 && loadSym
    w432.S2.mem 1 24 8 == .load 0 440 8 && loadSym w432.S2.mem 1 16 8 == .load 0 432 8 && loadSym w432.S2.mem 1 8 8 ==
    .load 0 424 8 && loadSym w432.S2.mem 0 40 8 == .load 0 424 8 && writesWithin w432.S2 [(0, 24, 32), (0, 40, 48), (1,
    0, 32)]) = true := by
  decide +kernel

theorem w432_ok_2 : (w432.S2.regions == [1424, 32, 24] && keeps w432.S3 [.rcx, .rsi, .r8, .r9, .r10, .r11] &&
    w432.S3.reg .rax == some (.load 0 416 8) && w432.S3.reg .rbx == some (.load 0 432 8) && w432.S3.reg .rdx == some
    (.load 0 424 8) && w432.S3.reg .rdi == some (.load 0 72 8) && w432.S3.reg .rbp == some (.load 0 136 8) &&
    w432.S3.reg .rsp == some (.ptr 0 24) && w432.S3.reg .r12 == some (.load 0 152 8) && w432.S3.reg .r13 == some (.load
    0 264 8) && w432.S3.reg .r14 == some (.load 0 440 8) && w432.S3.reg .r15 == some (.load 0 256 8) && loadSym
    w432.S3.mem 0 24 8 == .retAddr && loadSym w432.S3.mem 0 40 8 == .load 0 424 8 && writesWithin w432.S3 [(0, 24, 32),
    (0, 40, 48)] && w432.S3.regions == [1424, 32, 24] && keeps w432.S4 [.rcx, .rsi, .r8, .r9, .r10, .r11] && w432.S4.reg
    .rax == some (.load 0 416 8) && w432.S4.reg .rbx == some (.load 0 432 8) && w432.S4.reg .rdx == some (.load 0 424 8)
    && w432.S4.reg .rdi == some (.load 0 200 8) && w432.S4.reg .rbp == some (.load 0 136 8) && w432.S4.reg .rsp == some
    (.ptr 0 24) && w432.S4.reg .r12 == some (.load 0 152 8) && w432.S4.reg .r13 == some (.load 0 264 8) && w432.S4.reg
    .r14 == some (.load 0 440 8) && w432.S4.reg .r15 == some (.load 0 256 8) && loadSym w432.S4.mem 0 24 8 == .retAddr
    && loadSym w432.S4.mem 0 40 8 == .load 0 424 8 && writesWithin w432.S4 [(0, 24, 32), (0, 40, 48)] && w432.S4.regions
    == [1424, 32, 24] && keeps w432.S5 [.rcx, .rsi, .r8, .r9, .r10, .r11] && w432.S5.reg .rax == some (.load 0 416 8) &&
    w432.S5.reg .rbx == some (.load 0 432 8) && w432.S5.reg .rdx == some (.load 0 424 8) && w432.S5.reg .rdi == some
    (.load 0 256 8) && w432.S5.reg .rbp == some (.load 0 136 8) && w432.S5.reg .rsp == some (.ptr 0 24) && w432.S5.reg
    .r12 == some (.load 0 152 8) && w432.S5.reg .r13 == some (.load 0 264 8) && w432.S5.reg .r14 == some (.load 0 440 8)
    && w432.S5.reg .r15 == some (.load 0 256 8) && loadSym w432.S5.mem 0 24 8 == .retAddr && loadSym w432.S5.mem 0 40 8
    == .load 0 424 8 && writesWithin w432.S5 [(0, 24, 32), (0, 40, 48)] && w432.S5.regions == [1424, 32, 24] && keeps
    w432.S6 [.rcx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12] && w432.S6.reg .rax == some (.load 0 416 8) && w432.S6.reg
    .rbx == some (.load 0 432 8) && w432.S6.reg .rdx == some (.load 0 424 8) && w432.S6.reg .rdi == some (.load 0 248 8)
    && w432.S6.reg .rsp == some (.ptr 0 24) && w432.S6.reg .r13 == some (.load 0 264 8) && w432.S6.reg .r14 == some
    (.load 0 440 8) && w432.S6.reg .r15 == some (.load 0 256 8) && loadSym w432.S6.mem 0 24 8 == .retAddr && loadSym
    w432.S6.mem 0 40 8 == .load 0 424 8 && writesWithin w432.S6 [(0, 24, 32), (0, 40, 48)] && w432.S6.regions == [1424,
    32, 24] && keeps w432.S7 [.rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15]) = true := by
  decide +kernel

theorem w432_ok_3 : (w432.S7.reg .rax == some (.lit 192153584101141162) && w432.S7.reg .rbx == some (.load 0 64 8) &&
    w432.S7.reg .rcx == some (.load 0 120 8) && w432.S7.reg .rdx == some (.lit 0) && w432.S7.reg .rsi == some (.load 0
    128 8) && w432.S7.reg .rbp == some (.bin .add .W64 (.load 0 480 8) (.bin .add .W64 (.load 0 120 8) (.load 0 656 8)))
    && w432.S7.reg .rsp == some (.ptr 0 32) && w432.S7.reg .r14 == some (.load 0 80 8) && loadSym w432.S7.mem 0 712 8 ==
    .load 0 656 8 && loadSym w432.S7.mem 0 704 8 == .load 0 120 8 && loadSym w432.S7.mem 0 696 8 == .un .tzcnt .W64
    (.load 2 16 8) && loadSym w432.S7.mem 0 96 8 == .lit 0 && loadSym w432.S7.mem 0 240 8 == .lit 0 && loadSym
    w432.S7.mem 0 200 8 == .lit 0 && loadSym w432.S7.mem 0 232 8 == .lit 8 && loadSym w432.S7.mem 0 224 8 == .lit 0 &&
    loadSym w432.S7.mem 0 104 8 == .lit 8 && loadSym w432.S7.mem 0 328 8 == .lit 0 && loadSym w432.S7.mem 0 320 8 ==
    .lit 8 && loadSym w432.S7.mem 0 312 8 == .lit 0 && loadSym w432.S7.mem 0 304 8 == .lit 0 && loadSym w432.S7.mem 0
    296 8 == .lit 8 && loadSym w432.S7.mem 0 288 8 == .lit 0 && loadSym w432.S7.mem 0 688 8 == .ptr 0 880 && loadSym
    w432.S7.mem 0 680 8 == .ptr 0 784 && loadSym w432.S7.mem 0 736 8 == .reg .rbp && loadSym w432.S7.mem 0 760 8 ==
    .load 0 96 8 && loadSym w432.S7.mem 0 752 8 == .reg .r13 && loadSym w432.S7.mem 0 744 8 == .load 0 248 8 && loadSym
    w432.S7.mem 0 920 8 == .load 0 504 8 && loadSym w432.S7.mem 0 912 8 == .load 0 496 8 && loadSym w432.S7.mem 0 904 8
    == .load 0 488 8 && loadSym w432.S7.mem 0 896 8 == .load 0 480 8 && loadSym w432.S7.mem 0 888 8 == .load 0 472 8 &&
    loadSym w432.S7.mem 0 880 8 == .load 0 464 8 && loadSym w432.S7.mem 0 872 8 == .load 0 456 8 && loadSym w432.S7.mem
    0 864 8 == .load 0 448 8 && loadSym w432.S7.mem 0 856 8 == .load 0 440 8 && loadSym w432.S7.mem 0 848 8 == .load 0
    432 8 && loadSym w432.S7.mem 0 840 8 == .load 0 424 8 && loadSym w432.S7.mem 0 832 8 == .load 0 416 8 && loadSym
    w432.S7.mem 0 824 8 == .load 0 648 8 && loadSym w432.S7.mem 0 816 8 == .load 0 72 8 && loadSym w432.S7.mem 0 808 8
    == .load 0 264 8 && loadSym w432.S7.mem 0 800 8 == .load 0 656 8 && loadSym w432.S7.mem 0 792 8 == .load 0 200 8 &&
    loadSym w432.S7.mem 0 784 8 == .load 0 144 8 && loadSym w432.S7.mem 0 776 8 == .load 0 664 8 && loadSym w432.S7.mem
    0 768 8 == .load 0 256 8 && writesWithin w432.S7 [(0, 96, 112), (0, 200, 208), (0, 224, 248), (0, 288, 336), (0,
    680, 720), (0, 736, 928)] && w432.S7.regions == [1424, 32, 24] && keeps w432.S8 [.r8, .r9, .r10, .r11, .r12] &&
    w432.S8.reg .rax == some (.ptr 0 680) && w432.S8.reg .rbx == some (.load 0 64 8) && w432.S8.reg .rcx == some (.load
    0 120 8) && w432.S8.reg .rdx == some (.ptr 0 416) && w432.S8.reg .rdi == some (.bin .add .W64 (.load 0 480 8) (.bin
    .add .W64 (.load 0 120 8) (.load 0 656 8))) && w432.S8.reg .rbp == some (.bin .add .W64 (.load 0 480 8) (.bin .add
    .W64 (.load 0 120 8) (.load 0 656 8))) && w432.S8.reg .rsp == some (.ptr 0 24) && w432.S8.reg .r14 == some (.load 0
    80 8)) = true := by
  decide +kernel

theorem w432_ok_4 : (w432.S8.reg .r15 == some (.lit 8) && loadSym w432.S8.mem 0 24 8 == .retAddr && loadSym w432.S8.mem
    0 496 8 == .lit 8 && loadSym w432.S8.mem 0 488 8 == .load 0 80 8 && loadSym w432.S8.mem 0 480 8 == .ptr 0 680 &&
    loadSym w432.S8.mem 0 472 8 == .load 0 64 8 && loadSym w432.S8.mem 0 464 8 == .ptr 0 712 && loadSym w432.S8.mem 0
    456 8 == .ptr 0 696 && loadSym w432.S8.mem 0 448 8 == .load 0 216 8 && loadSym w432.S8.mem 0 440 8 == .load 0 120 8
    && loadSym w432.S8.mem 0 432 8 == .load 0 128 8 && loadSym w432.S8.mem 0 424 8 == .ptr 0 224 && loadSym w432.S8.mem
    0 416 8 == .ptr 0 704 && loadSym w432.S8.mem 0 944 8 == .lit 8 && loadSym w432.S8.mem 0 936 8 == .lit 0 && loadSym
    w432.S8.mem 0 712 8 == .load 0 656 8 && loadSym w432.S8.mem 0 704 8 == .load 0 120 8 && loadSym w432.S8.mem 0 696 8
    == .un .tzcnt .W64 (.load 2 16 8) && loadSym w432.S8.mem 0 96 8 == .lit 0 && loadSym w432.S8.mem 0 240 8 == .lit 0
    && loadSym w432.S8.mem 0 200 8 == .lit 0 && loadSym w432.S8.mem 0 232 8 == .lit 8 && loadSym w432.S8.mem 0 224 8 ==
    .lit 0 && loadSym w432.S8.mem 0 104 8 == .lit 8 && loadSym w432.S8.mem 0 328 8 == .lit 0 && loadSym w432.S8.mem 0
    320 8 == .lit 8 && loadSym w432.S8.mem 0 312 8 == .lit 0 && loadSym w432.S8.mem 0 304 8 == .lit 0 && loadSym
    w432.S8.mem 0 296 8 == .lit 8 && loadSym w432.S8.mem 0 288 8 == .lit 0 && loadSym w432.S8.mem 0 688 8 == .ptr 0 880
    && loadSym w432.S8.mem 0 680 8 == .ptr 0 784 && loadSym w432.S8.mem 0 736 8 == .reg .rbp && loadSym w432.S8.mem 0
    760 8 == .load 0 96 8 && loadSym w432.S8.mem 0 752 8 == .reg .r13 && loadSym w432.S8.mem 0 744 8 == .load 0 248 8 &&
    loadSym w432.S8.mem 0 920 8 == .load 0 504 8 && loadSym w432.S8.mem 0 912 8 == .load 0 496 8 && loadSym w432.S8.mem
    0 904 8 == .load 0 488 8 && loadSym w432.S8.mem 0 896 8 == .load 0 480 8 && loadSym w432.S8.mem 0 888 8 == .load 0
    472 8 && loadSym w432.S8.mem 0 880 8 == .load 0 464 8 && loadSym w432.S8.mem 0 872 8 == .load 0 456 8 && loadSym
    w432.S8.mem 0 864 8 == .load 0 448 8 && loadSym w432.S8.mem 0 856 8 == .load 0 440 8 && loadSym w432.S8.mem 0 848 8
    == .load 0 432 8 && loadSym w432.S8.mem 0 840 8 == .load 0 424 8 && loadSym w432.S8.mem 0 832 8 == .load 0 416 8 &&
    loadSym w432.S8.mem 0 824 8 == .load 0 648 8 && loadSym w432.S8.mem 0 816 8 == .load 0 72 8 && loadSym w432.S8.mem 0
    808 8 == .load 0 264 8 && loadSym w432.S8.mem 0 800 8 == .load 0 656 8 && loadSym w432.S8.mem 0 792 8 == .load 0 200
    8 && loadSym w432.S8.mem 0 784 8 == .load 0 144 8 && loadSym w432.S8.mem 0 776 8 == .load 0 664 8 && loadSym
    w432.S8.mem 0 768 8 == .load 0 256 8 && writesWithin w432.S8 [(0, 24, 32), (0, 96, 112), (0, 200, 208), (0, 224,
    248), (0, 288, 336), (0, 416, 504), (0, 680, 720), (0, 736, 928), (0, 936, 952)] && w432.S8.regions == [1424, 32,
    24] && keeps w432.S9 [.r8, .r9, .r10, .r11, .r12, .r15] && w432.S9.reg .rax == some (.bin .shl .W64 (.bin .add .W64
    (.load 0 480 8) (.bin .add .W64 (.load 0 120 8) (.load 0 656 8))) (.lit 4))) = true := by
  decide +kernel

theorem w432_ok_5 : (w432.S9.reg .rbx == some (.load 0 64 8) && w432.S9.reg .rcx == some (.load 0 120 8) && w432.S9.reg
    .rdx == some (.lit 0) && w432.S9.reg .rsi == some (.lit 8) && w432.S9.reg .rbp == some (.bin .add .W64 (.load 0 480
    8) (.bin .add .W64 (.load 0 120 8) (.load 0 656 8))) && w432.S9.reg .rsp == some (.ptr 0 24) && w432.S9.reg .r14 ==
    some (.load 0 80 8) && loadSym w432.S9.mem 0 24 8 == .retAddr && loadSym w432.S9.mem 0 712 8 == .load 0 656 8 &&
    loadSym w432.S9.mem 0 704 8 == .load 0 120 8 && loadSym w432.S9.mem 0 696 8 == .un .tzcnt .W64 (.load 2 16 8) &&
    loadSym w432.S9.mem 0 96 8 == .lit 0 && loadSym w432.S9.mem 0 240 8 == .lit 0 && loadSym w432.S9.mem 0 200 8 == .lit
    0 && loadSym w432.S9.mem 0 232 8 == .lit 8 && loadSym w432.S9.mem 0 224 8 == .lit 0 && loadSym w432.S9.mem 0 104 8
    == .lit 8 && loadSym w432.S9.mem 0 328 8 == .lit 0 && loadSym w432.S9.mem 0 320 8 == .lit 8 && loadSym w432.S9.mem 0
    312 8 == .lit 0 && loadSym w432.S9.mem 0 304 8 == .lit 0 && loadSym w432.S9.mem 0 296 8 == .lit 8 && loadSym
    w432.S9.mem 0 288 8 == .lit 0 && loadSym w432.S9.mem 0 688 8 == .ptr 0 880 && loadSym w432.S9.mem 0 680 8 == .ptr 0
    784 && loadSym w432.S9.mem 0 736 8 == .reg .rbp && loadSym w432.S9.mem 0 760 8 == .load 0 96 8 && loadSym
    w432.S9.mem 0 752 8 == .reg .r13 && loadSym w432.S9.mem 0 744 8 == .load 0 248 8 && loadSym w432.S9.mem 0 920 8 ==
    .load 0 504 8 && loadSym w432.S9.mem 0 912 8 == .load 0 496 8 && loadSym w432.S9.mem 0 904 8 == .load 0 488 8 &&
    loadSym w432.S9.mem 0 896 8 == .load 0 480 8 && loadSym w432.S9.mem 0 888 8 == .load 0 472 8 && loadSym w432.S9.mem
    0 880 8 == .load 0 464 8 && loadSym w432.S9.mem 0 872 8 == .load 0 456 8 && loadSym w432.S9.mem 0 864 8 == .load 0
    448 8 && loadSym w432.S9.mem 0 856 8 == .load 0 440 8 && loadSym w432.S9.mem 0 848 8 == .load 0 432 8 && loadSym
    w432.S9.mem 0 840 8 == .load 0 424 8 && loadSym w432.S9.mem 0 832 8 == .load 0 416 8 && loadSym w432.S9.mem 0 824 8
    == .load 0 648 8 && loadSym w432.S9.mem 0 816 8 == .load 0 72 8 && loadSym w432.S9.mem 0 808 8 == .load 0 264 8 &&
    loadSym w432.S9.mem 0 800 8 == .load 0 656 8 && loadSym w432.S9.mem 0 792 8 == .load 0 200 8 && loadSym w432.S9.mem
    0 784 8 == .load 0 144 8 && loadSym w432.S9.mem 0 776 8 == .load 0 664 8 && loadSym w432.S9.mem 0 768 8 == .load 0
    256 8 && writesWithin w432.S9 [(0, 24, 32), (0, 96, 112), (0, 200, 208), (0, 224, 248), (0, 288, 336), (0, 680,
    720), (0, 736, 928)] && w432.S9.regions == [1424, 32, 24] && keeps w432.S10 [.rbp, .r8, .r9, .r10, .r11, .r12, .r13,
    .r15] && w432.S10.reg .rax == some (.lit 8) && w432.S10.reg .rbx == some (.load 0 64 8) && w432.S10.reg .rcx == some
    (.load 0 120 8) && w432.S10.reg .rdx == some (.lit 0) && w432.S10.reg .rsi == some (.lit 8) && w432.S10.reg .rdi ==
    some (.load 0 56 8) && w432.S10.reg .rsp == some (.ptr 0 24) && w432.S10.reg .r14 == some (.load 0 80 8)) = true :=
    by
  decide +kernel

theorem w432_ok_6 : (loadSym w432.S10.mem 0 24 8 == .retAddr && loadSym w432.S10.mem 0 104 8 == .lit 8 && loadSym
    w432.S10.mem 0 328 8 == .lit 0 && loadSym w432.S10.mem 0 320 8 == .lit 8 && loadSym w432.S10.mem 0 312 8 == .lit 0
    && loadSym w432.S10.mem 0 304 8 == .lit 0 && loadSym w432.S10.mem 0 296 8 == .lit 8 && loadSym w432.S10.mem 0 288 8
    == .lit 0 && loadSym w432.S10.mem 0 688 8 == .ptr 0 880 && loadSym w432.S10.mem 0 680 8 == .ptr 0 784 && loadSym
    w432.S10.mem 0 736 8 == .reg .rbp && loadSym w432.S10.mem 0 760 8 == .load 0 96 8 && loadSym w432.S10.mem 0 752 8 ==
    .reg .r13 && loadSym w432.S10.mem 0 744 8 == .load 0 248 8 && loadSym w432.S10.mem 0 920 8 == .load 0 504 8 &&
    loadSym w432.S10.mem 0 912 8 == .load 0 496 8 && loadSym w432.S10.mem 0 904 8 == .load 0 488 8 && loadSym
    w432.S10.mem 0 896 8 == .load 0 480 8 && loadSym w432.S10.mem 0 888 8 == .load 0 472 8 && loadSym w432.S10.mem 0 880
    8 == .load 0 464 8 && loadSym w432.S10.mem 0 872 8 == .load 0 456 8 && loadSym w432.S10.mem 0 864 8 == .load 0 448 8
    && loadSym w432.S10.mem 0 856 8 == .load 0 440 8 && loadSym w432.S10.mem 0 848 8 == .load 0 432 8 && loadSym
    w432.S10.mem 0 840 8 == .load 0 424 8 && loadSym w432.S10.mem 0 832 8 == .load 0 416 8 && loadSym w432.S10.mem 0 824
    8 == .load 0 648 8 && loadSym w432.S10.mem 0 816 8 == .load 0 72 8 && loadSym w432.S10.mem 0 808 8 == .load 0 264 8
    && loadSym w432.S10.mem 0 800 8 == .load 0 656 8 && loadSym w432.S10.mem 0 792 8 == .load 0 200 8 && loadSym
    w432.S10.mem 0 784 8 == .load 0 144 8 && loadSym w432.S10.mem 0 776 8 == .load 0 664 8 && loadSym w432.S10.mem 0 768
    8 == .load 0 256 8 && writesWithin w432.S10 [(0, 24, 32), (0, 104, 112), (0, 288, 336), (0, 680, 696), (0, 736,
    928)] && w432.S10.regions == [1424, 32, 24] && keeps w432.S11 [.rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w432.S11.reg .rax == some (.bin .shl .W64 (.load 0 120 8) (.lit 4)) && w432.S11.reg .rbx == some (.load 0 64 8) &&
    w432.S11.reg .rcx == some (.load 0 120 8) && w432.S11.reg .rdx == some (.load 0 424 8) && w432.S11.reg .rsi == some
    (.lit 8) && w432.S11.reg .rdi == some (.bin .add .W64 (.bin .shl .W64 (.load 0 120 8) (.lit 4)) (.bin .mul .W64
    (.bin .shl .W64 (.load 0 120 8) (.lit 4)) (.lit 4))) && w432.S11.reg .rsp == some (.ptr 0 24) && w432.S11.reg .r14
    == some (.load 0 80 8) && w432.S11.reg .r15 == some (.load 0 120 8) && loadSym w432.S11.mem 0 24 8 == .retAddr &&
    loadSym w432.S11.mem 0 688 8 == .ptr 0 880 && loadSym w432.S11.mem 0 680 8 == .ptr 0 784 && loadSym w432.S11.mem 0
    736 8 == .reg .rbp && loadSym w432.S11.mem 0 760 8 == .load 0 96 8 && loadSym w432.S11.mem 0 752 8 == .reg .r13 &&
    loadSym w432.S11.mem 0 744 8 == .load 0 248 8 && loadSym w432.S11.mem 0 920 8 == .load 0 504 8 && loadSym
    w432.S11.mem 0 912 8 == .load 0 496 8 && loadSym w432.S11.mem 0 904 8 == .load 0 488 8 && loadSym w432.S11.mem 0 896
    8 == .load 0 480 8 && loadSym w432.S11.mem 0 888 8 == .load 0 472 8 && loadSym w432.S11.mem 0 880 8 == .load 0 464 8
    && loadSym w432.S11.mem 0 872 8 == .load 0 456 8) = true := by
  decide +kernel

theorem w432_ok_7 : (loadSym w432.S11.mem 0 864 8 == .load 0 448 8 && loadSym w432.S11.mem 0 856 8 == .load 0 440 8 &&
    loadSym w432.S11.mem 0 848 8 == .load 0 432 8 && loadSym w432.S11.mem 0 840 8 == .load 0 424 8 && loadSym
    w432.S11.mem 0 832 8 == .load 0 416 8 && loadSym w432.S11.mem 0 824 8 == .load 0 648 8 && loadSym w432.S11.mem 0 816
    8 == .load 0 72 8 && loadSym w432.S11.mem 0 808 8 == .load 0 264 8 && loadSym w432.S11.mem 0 800 8 == .load 0 656 8
    && loadSym w432.S11.mem 0 792 8 == .load 0 200 8 && loadSym w432.S11.mem 0 784 8 == .load 0 144 8 && loadSym
    w432.S11.mem 0 776 8 == .load 0 664 8 && loadSym w432.S11.mem 0 768 8 == .load 0 256 8 && writesWithin w432.S11 [(0,
    24, 32), (0, 680, 696), (0, 736, 928)] && w432.S11.regions == [1424, 32, 24] && keeps w432.S12 [.rdi, .r8, .r9,
    .r10, .r11] && w432.S12.reg .rax == some (.lit 0) && w432.S12.reg .rbx == some (.lit 0) && w432.S12.reg .rcx == some
    (.ptr 0 784) && w432.S12.reg .rdx == some (.load 0 424 8) && w432.S12.reg .rsi == some (.load 0 648 8) &&
    w432.S12.reg .rbp == some (.load 0 136 8) && w432.S12.reg .rsp == some (.ptr 0 32) && w432.S12.reg .r12 == some
    (.load 0 152 8) && w432.S12.reg .r13 == some (.load 0 192 8) && w432.S12.reg .r14 == some (.load 0 440 8) &&
    w432.S12.reg .r15 == some (.load 0 64 8) && loadSym w432.S12.mem 1 0 8 == .lit 18446744073709551615 && loadSym
    w432.S12.mem 1 24 8 == .lit 18 && loadSym w432.S12.mem 1 16 8 == .label ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.23"
    && loadSym w432.S12.mem 1 8 8 == .lit 0 && loadSym w432.S12.mem 0 688 8 == .ptr 0 880 && loadSym w432.S12.mem 0 680
    8 == .ptr 0 784 && loadSym w432.S12.mem 0 736 8 == .reg .rbp && loadSym w432.S12.mem 0 760 8 == .load 0 96 8 &&
    loadSym w432.S12.mem 0 752 8 == .reg .r13 && loadSym w432.S12.mem 0 744 8 == .load 0 248 8 && loadSym w432.S12.mem 0
    920 8 == .load 0 504 8 && loadSym w432.S12.mem 0 912 8 == .load 0 496 8 && loadSym w432.S12.mem 0 904 8 == .load 0
    488 8 && loadSym w432.S12.mem 0 896 8 == .load 0 480 8 && loadSym w432.S12.mem 0 888 8 == .load 0 472 8 && loadSym
    w432.S12.mem 0 880 8 == .load 0 464 8 && loadSym w432.S12.mem 0 872 8 == .load 0 456 8 && loadSym w432.S12.mem 0 864
    8 == .load 0 448 8 && loadSym w432.S12.mem 0 856 8 == .load 0 440 8 && loadSym w432.S12.mem 0 848 8 == .load 0 432 8
    && loadSym w432.S12.mem 0 840 8 == .load 0 424 8 && loadSym w432.S12.mem 0 832 8 == .load 0 416 8 && loadSym
    w432.S12.mem 0 824 8 == .load 0 648 8 && loadSym w432.S12.mem 0 816 8 == .load 0 72 8 && loadSym w432.S12.mem 0 808
    8 == .load 0 264 8 && loadSym w432.S12.mem 0 800 8 == .load 0 656 8 && loadSym w432.S12.mem 0 792 8 == .load 0 200 8
    && loadSym w432.S12.mem 0 784 8 == .load 0 144 8 && loadSym w432.S12.mem 0 776 8 == .load 0 664 8 && loadSym
    w432.S12.mem 0 768 8 == .load 0 256 8 && writesWithin w432.S12 [(0, 680, 696), (0, 736, 928), (1, 0, 32)] &&
    w432.S12.regions == [1424, 32, 24]) = true := by
  decide +kernel

theorem w487_ok : (csOk w487.S0 && keeps w487.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w487.S0.reg
    .rsp == some (.ptr 0 32) && w487.S0.mem == [] && w487.S0.regions == [1424, 24] && keeps w487.S1 [.rbx, .rdi, .r8,
    .r9, .r10, .r11, .r12, .r13, .r14, .r15] && w487.S1.reg .rax == some (.lit 192153584101141162) && w487.S1.reg .rcx
    == some (.reg .r15) && w487.S1.reg .rdx == some (.lit 0) && w487.S1.reg .rsi == some (.load 0 128 8) && w487.S1.reg
    .rbp == some (.bin .add .W64 (.load 0 896 8) (.bin .add .W64 (.reg .r15) (.load 0 800 8))) && w487.S1.reg .rsp ==
    some (.ptr 0 32) && loadSym w487.S1.mem 0 712 8 == .load 0 800 8 && loadSym w487.S1.mem 0 704 8 == .reg .r15 &&
    loadSym w487.S1.mem 0 696 8 == .un .tzcnt .W64 (.load 1 16 8) && loadSym w487.S1.mem 0 96 8 == .lit 0 && loadSym
    w487.S1.mem 0 240 8 == .lit 0 && loadSym w487.S1.mem 0 200 8 == .lit 0 && loadSym w487.S1.mem 0 232 8 == .lit 8 &&
    loadSym w487.S1.mem 0 224 8 == .lit 0 && loadSym w487.S1.mem 0 104 8 == .reg .rax && loadSym w487.S1.mem 0 328 8 ==
    .lit 0 && loadSym w487.S1.mem 0 320 8 == .lit 8 && loadSym w487.S1.mem 0 312 8 == .lit 0 && loadSym w487.S1.mem 0
    304 8 == .lit 0 && loadSym w487.S1.mem 0 296 8 == .reg .rax && loadSym w487.S1.mem 0 288 8 == .bin .add .W64 (.reg
    .r15) (.reg .r15) && writesWithin w487.S1 [(0, 96, 112), (0, 200, 208), (0, 224, 248), (0, 288, 336), (0, 696, 720)]
    && w487.S1.regions == [1424, 24] && keeps w487.S2 [.rbx, .r8, .r9, .r10, .r11, .r12, .r14] && w487.S2.reg .rax ==
    some (.ptr 0 680) && w487.S2.reg .rcx == some (.reg .r15) && w487.S2.reg .rdx == some (.ptr 0 416) && w487.S2.reg
    .rdi == some (.bin .add .W64 (.load 0 896 8) (.bin .add .W64 (.reg .r15) (.load 0 800 8))) && w487.S2.reg .rbp ==
    some (.bin .add .W64 (.load 0 896 8) (.bin .add .W64 (.reg .r15) (.load 0 800 8))) && w487.S2.reg .rsp == some (.ptr
    0 24) && w487.S2.reg .r15 == some (.lit 8) && loadSym w487.S2.mem 0 24 8 == .retAddr && loadSym w487.S2.mem 0 496 8
    == .lit 8 && loadSym w487.S2.mem 0 488 8 == .reg .r14 && loadSym w487.S2.mem 0 480 8 == .ptr 0 680 && loadSym
    w487.S2.mem 0 472 8 == .reg .rbx && loadSym w487.S2.mem 0 464 8 == .ptr 0 712 && loadSym w487.S2.mem 0 456 8 == .ptr
    0 696 && loadSym w487.S2.mem 0 448 8 == .load 0 216 8 && loadSym w487.S2.mem 0 440 8 == .reg .r15 && loadSym
    w487.S2.mem 0 432 8 == .load 0 128 8 && loadSym w487.S2.mem 0 424 8 == .ptr 0 224 && loadSym w487.S2.mem 0 416 8 ==
    .ptr 0 704 && loadSym w487.S2.mem 0 944 8 == .lit 8 && loadSym w487.S2.mem 0 936 8 == .lit 0 && loadSym w487.S2.mem
    0 712 8 == .load 0 800 8 && loadSym w487.S2.mem 0 704 8 == .reg .r15 && loadSym w487.S2.mem 0 696 8 == .un .tzcnt
    .W64 (.load 1 16 8) && loadSym w487.S2.mem 0 96 8 == .lit 0 && loadSym w487.S2.mem 0 240 8 == .lit 0 && loadSym
    w487.S2.mem 0 200 8 == .lit 0 && loadSym w487.S2.mem 0 232 8 == .lit 8 && loadSym w487.S2.mem 0 224 8 == .lit 0 &&
    loadSym w487.S2.mem 0 104 8 == .reg .rax) = true := by
  decide +kernel

theorem w487_ok_2 : (loadSym w487.S2.mem 0 328 8 == .lit 0 && loadSym w487.S2.mem 0 320 8 == .lit 8 && loadSym
    w487.S2.mem 0 312 8 == .lit 0 && loadSym w487.S2.mem 0 304 8 == .lit 0 && loadSym w487.S2.mem 0 296 8 == .reg .rax
    && loadSym w487.S2.mem 0 288 8 == .bin .add .W64 (.reg .r15) (.reg .r15) && writesWithin w487.S2 [(0, 24, 32), (0,
    96, 112), (0, 200, 208), (0, 224, 248), (0, 288, 336), (0, 416, 504), (0, 696, 720), (0, 936, 952)] &&
    w487.S2.regions == [1424, 24] && keeps w487.S3 [.rbx, .r8, .r9, .r10, .r11, .r12, .r14, .r15] && w487.S3.reg .rax ==
    some (.bin .shl .W64 (.bin .add .W64 (.load 0 896 8) (.bin .add .W64 (.reg .r15) (.load 0 800 8))) (.lit 4)) &&
    w487.S3.reg .rcx == some (.reg .r15) && w487.S3.reg .rdx == some (.lit 0) && w487.S3.reg .rsi == some (.lit 8) &&
    w487.S3.reg .rbp == some (.bin .add .W64 (.load 0 896 8) (.bin .add .W64 (.reg .r15) (.load 0 800 8))) &&
    w487.S3.reg .rsp == some (.ptr 0 24) && loadSym w487.S3.mem 0 24 8 == .retAddr && loadSym w487.S3.mem 0 712 8 ==
    .load 0 800 8 && loadSym w487.S3.mem 0 704 8 == .reg .r15 && loadSym w487.S3.mem 0 696 8 == .un .tzcnt .W64 (.load 1
    16 8) && loadSym w487.S3.mem 0 96 8 == .lit 0 && loadSym w487.S3.mem 0 240 8 == .lit 0 && loadSym w487.S3.mem 0 200
    8 == .lit 0 && loadSym w487.S3.mem 0 232 8 == .lit 8 && loadSym w487.S3.mem 0 224 8 == .lit 0 && loadSym w487.S3.mem
    0 104 8 == .reg .rax && loadSym w487.S3.mem 0 328 8 == .lit 0 && loadSym w487.S3.mem 0 320 8 == .lit 8 && loadSym
    w487.S3.mem 0 312 8 == .lit 0 && loadSym w487.S3.mem 0 304 8 == .lit 0 && loadSym w487.S3.mem 0 296 8 == .reg .rax
    && loadSym w487.S3.mem 0 288 8 == .bin .add .W64 (.reg .r15) (.reg .r15) && writesWithin w487.S3 [(0, 24, 32), (0,
    96, 112), (0, 200, 208), (0, 224, 248), (0, 288, 336), (0, 696, 720)] && w487.S3.regions == [1424, 24] && csOk
    w487.S4 && keeps w487.S4 [.rax, .r8, .r9, .r10, .r11] && w487.S4.reg .rcx == some (.reg .r15) && w487.S4.reg .rdx ==
    some (.lit 0) && w487.S4.reg .rsi == some (.lit 8) && w487.S4.reg .rdi == some (.load 0 56 8) && w487.S4.reg .rsp ==
    some (.ptr 0 24) && loadSym w487.S4.mem 0 24 8 == .retAddr && loadSym w487.S4.mem 0 104 8 == .reg .rax && loadSym
    w487.S4.mem 0 328 8 == .lit 0 && loadSym w487.S4.mem 0 320 8 == .lit 8 && loadSym w487.S4.mem 0 312 8 == .lit 0 &&
    loadSym w487.S4.mem 0 304 8 == .lit 0 && loadSym w487.S4.mem 0 296 8 == .reg .rax && loadSym w487.S4.mem 0 288 8 ==
    .bin .add .W64 (.reg .r15) (.reg .r15) && writesWithin w487.S4 [(0, 24, 32), (0, 104, 112), (0, 288, 336)] &&
    w487.S4.regions == [1424, 24]) = true := by
  decide +kernel

theorem w504_ok : (keeps w504.S0 [.rdx, .r8, .r9, .r10, .r11] && w504.S0.reg .rax == some (.load 0 112 8) && w504.S0.reg
    .rbx == some (.load 0 344 8) && w504.S0.reg .rcx == some (.load 0 40 8) && w504.S0.reg .rsi == some (.load 0 352 8)
    && w504.S0.reg .rdi == some (.load 0 344 8) && w504.S0.reg .rbp == some (.load 0 136 8) && w504.S0.reg .rsp == some
    (.ptr 0 24) && w504.S0.reg .r12 == some (.load 0 152 8) && w504.S0.reg .r13 == some (.load 0 192 8) && w504.S0.reg
    .r14 == some (.load 0 80 8) && w504.S0.reg .r15 == some (.load 0 64 8) && loadSym w504.S0.mem 0 24 8 == .retAddr &&
    loadSym w504.S0.mem 1 0 8 == .lit 18446744073709551615 && loadSym w504.S0.mem 1 24 8 == .reg .r14 && loadSym
    w504.S0.mem 1 16 8 == .reg .rbx && loadSym w504.S0.mem 1 8 8 == .load 0 40 8 && writesWithin w504.S0 [(0, 24, 32),
    (1, 0, 32)] && w504.S0.regions == [1424, 32] && keeps w504.S1 [.rbx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w504.S1.reg .rax == some (.load 0 112 8) && w504.S1.reg .rcx == some (.load 0 40 8) && w504.S1.reg .rdi == some
    (.load 0 592 8) && w504.S1.reg .rbp == some (.load 0 136 8) && w504.S1.reg .rsp == some (.ptr 0 24) && w504.S1.reg
    .r12 == some (.load 0 152 8) && w504.S1.reg .r13 == some (.load 0 192 8) && w504.S1.reg .r14 == some (.load 0 80 8)
    && w504.S1.reg .r15 == some (.load 0 64 8) && loadSym w504.S1.mem 0 24 8 == .retAddr && loadSym w504.S1.mem 1 0 8 ==
    .lit 18446744073709551615 && loadSym w504.S1.mem 1 24 8 == .reg .r14 && loadSym w504.S1.mem 1 16 8 == .reg .rbx &&
    loadSym w504.S1.mem 1 8 8 == .load 0 40 8 && writesWithin w504.S1 [(0, 24, 32), (1, 0, 32)] && w504.S1.regions ==
    [1424, 32] && keeps w504.S2 [.rbx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r14] && w504.S2.reg .rax == some (.load 0 112
    8) && w504.S2.reg .rcx == some (.load 0 40 8) && w504.S2.reg .rdi == some (.load 0 136 8) && w504.S2.reg .rbp ==
    some (.load 0 136 8) && w504.S2.reg .rsp == some (.ptr 0 24) && w504.S2.reg .r12 == some (.load 0 152 8) &&
    w504.S2.reg .r13 == some (.load 0 192 8) && w504.S2.reg .r15 == some (.load 0 64 8) && loadSym w504.S2.mem 0 24 8 ==
    .retAddr && loadSym w504.S2.mem 1 0 8 == .lit 18446744073709551615 && loadSym w504.S2.mem 1 24 8 == .reg .r14 &&
    loadSym w504.S2.mem 1 16 8 == .reg .rbx && loadSym w504.S2.mem 1 8 8 == .load 0 40 8 && writesWithin w504.S2 [(0,
    24, 32), (1, 0, 32)] && w504.S2.regions == [1424, 32] && keeps w504.S3 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9,
    .r10, .r11, .r13, .r14, .r15] && w504.S3.reg .rdi == some (.load 0 72 8) && w504.S3.reg .rbp == some (.load 0 136 8)
    && w504.S3.reg .rsp == some (.ptr 0 24) && w504.S3.reg .r12 == some (.load 0 152 8) && loadSym w504.S3.mem 0 24 8 ==
    .retAddr && writesWithin w504.S3 [(0, 24, 32)] && w504.S3.regions == [1424, 32]) = true := by
  decide +kernel

theorem w504_ok_2 : (keeps w504.S4 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13, .r14, .r15] && w504.S4.reg
    .rdi == some (.load 0 200 8) && w504.S4.reg .rbp == some (.load 0 136 8) && w504.S4.reg .rsp == some (.ptr 0 24) &&
    w504.S4.reg .r12 == some (.load 0 152 8) && loadSym w504.S4.mem 0 24 8 == .retAddr && writesWithin w504.S4 [(0, 24,
    32)] && w504.S4.regions == [1424, 32] && keeps w504.S5 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r13,
    .r14, .r15] && w504.S5.reg .rdi == some (.reg .r15) && w504.S5.reg .rbp == some (.load 0 136 8) && w504.S5.reg .rsp
    == some (.ptr 0 24) && w504.S5.reg .r12 == some (.load 0 152 8) && loadSym w504.S5.mem 0 24 8 == .retAddr &&
    writesWithin w504.S5 [(0, 24, 32)] && w504.S5.regions == [1424, 32]) = true := by
  decide +kernel

theorem w511_ok : (keeps w511.S0 [.rdx, .rbp, .r8, .r9, .r10, .r11, .r12] &&
    w511.S0.reg .rax == some (.load 0 112 8) && w511.S0.reg .rbx == some (.load 0 344 8) &&
    w511.S0.reg .rcx == some (.load 0 40 8) && w511.S0.reg .rsi == some (.load 0 352 8) &&
    w511.S0.reg .rdi == some (.load 0 344 8) && w511.S0.reg .rsp == some (.ptr 0 24) &&
    w511.S0.reg .r13 == some (.load 0 192 8) && w511.S0.reg .r14 == some (.load 0 80 8) &&
    w511.S0.reg .r15 == some (.load 0 64 8) && loadSym w511.S0.mem 0 24 8 == .retAddr &&
    loadSym w511.S0.mem 1 0 8 == .lit 18446744073709551615 && loadSym w511.S0.mem 1 24 8 == .reg .r14 &&
    loadSym w511.S0.mem 1 16 8 == .reg .rbx && loadSym w511.S0.mem 1 8 8 == .load 0 40 8 &&
    writesWithin w511.S0 [(0, 24, 32), (1, 0, 32)] && w511.S0.regions == [1424, 32] &&
    keeps w511.S1 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12] && w511.S1.reg .rax == some (.load 0 112 8) &&
    w511.S1.reg .rcx == some (.load 0 40 8) && w511.S1.reg .rdi == some (.load 0 592 8) &&
    w511.S1.reg .rsp == some (.ptr 0 24) && w511.S1.reg .r13 == some (.load 0 192 8) &&
    w511.S1.reg .r14 == some (.load 0 80 8) && w511.S1.reg .r15 == some (.load 0 64 8) &&
    loadSym w511.S1.mem 0 24 8 == .retAddr && loadSym w511.S1.mem 1 0 8 == .lit 18446744073709551615 &&
    loadSym w511.S1.mem 1 24 8 == .reg .r14 && loadSym w511.S1.mem 1 16 8 == .reg .rbx &&
    loadSym w511.S1.mem 1 8 8 == .load 0 40 8 && writesWithin w511.S1 [(0, 24, 32), (1, 0, 32)] &&
    w511.S1.regions == [1424, 32] && keeps w511.S2 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w511.S2.reg .rax == some (.load 0 112 8) && w511.S2.reg .rcx == some (.load 0 40 8) &&
    w511.S2.reg .rdi == some (.reg .rbp) && w511.S2.reg .rsp == some (.ptr 0 24) &&
    w511.S2.reg .r13 == some (.load 0 192 8) && w511.S2.reg .r15 == some (.load 0 64 8) &&
    loadSym w511.S2.mem 0 24 8 == .retAddr && loadSym w511.S2.mem 1 0 8 == .lit 18446744073709551615 &&
    loadSym w511.S2.mem 1 24 8 == .reg .r14 && loadSym w511.S2.mem 1 16 8 == .reg .rbx &&
    loadSym w511.S2.mem 1 8 8 == .load 0 40 8 && writesWithin w511.S2 [(0, 24, 32), (1, 0, 32)] &&
    w511.S2.regions == [1424, 32] && csOk w511.S3 && keeps w511.S3 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w511.S3.reg .rdi == some (.load 0 72 8) && w511.S3.reg .rsp == some (.ptr 0 24) &&
    loadSym w511.S3.mem 0 24 8 == .retAddr && writesWithin w511.S3 [(0, 24, 32)] && w511.S3.regions == [1424, 32] &&
    csOk w511.S4 && keeps w511.S4 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w511.S4.reg .rdi == some (.load 0 200 8) && w511.S4.reg .rsp == some (.ptr 0 24) &&
    loadSym w511.S4.mem 0 24 8 == .retAddr && writesWithin w511.S4 [(0, 24, 32)] &&
    w511.S4.regions == [1424, 32]) = true := by
  decide +kernel

theorem w516_ok : (keeps w516.S0 [.rdx, .rbp, .r8, .r9, .r10, .r11, .r12] &&
    w516.S0.reg .rax == some (.load 0 112 8) && w516.S0.reg .rbx == some (.load 0 344 8) &&
    w516.S0.reg .rcx == some (.load 0 40 8) && w516.S0.reg .rsi == some (.load 0 352 8) &&
    w516.S0.reg .rdi == some (.load 0 344 8) && w516.S0.reg .rsp == some (.ptr 0 24) &&
    w516.S0.reg .r13 == some (.load 0 192 8) && w516.S0.reg .r14 == some (.load 0 80 8) &&
    w516.S0.reg .r15 == some (.load 0 64 8) && loadSym w516.S0.mem 0 24 8 == .retAddr &&
    loadSym w516.S0.mem 1 0 8 == .lit 18446744073709551615 && loadSym w516.S0.mem 1 24 8 == .reg .r14 &&
    loadSym w516.S0.mem 1 16 8 == .reg .rbx && loadSym w516.S0.mem 1 8 8 == .load 0 40 8 &&
    writesWithin w516.S0 [(0, 24, 32), (1, 0, 32)] && w516.S0.regions == [1424, 32] &&
    keeps w516.S1 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12] && w516.S1.reg .rax == some (.load 0 112 8) &&
    w516.S1.reg .rcx == some (.load 0 40 8) && w516.S1.reg .rdi == some (.load 0 592 8) &&
    w516.S1.reg .rsp == some (.ptr 0 24) && w516.S1.reg .r13 == some (.load 0 192 8) &&
    w516.S1.reg .r14 == some (.load 0 80 8) && w516.S1.reg .r15 == some (.load 0 64 8) &&
    loadSym w516.S1.mem 0 24 8 == .retAddr && loadSym w516.S1.mem 1 0 8 == .lit 18446744073709551615 &&
    loadSym w516.S1.mem 1 24 8 == .reg .r14 && loadSym w516.S1.mem 1 16 8 == .reg .rbx &&
    loadSym w516.S1.mem 1 8 8 == .load 0 40 8 && writesWithin w516.S1 [(0, 24, 32), (1, 0, 32)] &&
    w516.S1.regions == [1424, 32] && keeps w516.S2 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w516.S2.reg .rax == some (.load 0 112 8) && w516.S2.reg .rcx == some (.load 0 40 8) &&
    w516.S2.reg .rdi == some (.reg .rbp) && w516.S2.reg .rsp == some (.ptr 0 24) &&
    w516.S2.reg .r13 == some (.load 0 192 8) && w516.S2.reg .r15 == some (.load 0 64 8) &&
    loadSym w516.S2.mem 0 24 8 == .retAddr && loadSym w516.S2.mem 1 0 8 == .lit 18446744073709551615 &&
    loadSym w516.S2.mem 1 24 8 == .reg .r14 && loadSym w516.S2.mem 1 16 8 == .reg .rbx &&
    loadSym w516.S2.mem 1 8 8 == .load 0 40 8 && writesWithin w516.S2 [(0, 24, 32), (1, 0, 32)] &&
    w516.S2.regions == [1424, 32] && csOk w516.S3 && keeps w516.S3 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w516.S3.reg .rdi == some (.load 0 72 8) && w516.S3.reg .rsp == some (.ptr 0 24) &&
    loadSym w516.S3.mem 0 24 8 == .retAddr && writesWithin w516.S3 [(0, 24, 32)] &&
    w516.S3.regions == [1424, 32]) = true := by
  decide +kernel

theorem w521_ok : (keeps w521.S0 [.rdx, .rbp, .r8, .r9, .r10, .r11, .r12] &&
    w521.S0.reg .rax == some (.load 0 112 8) && w521.S0.reg .rbx == some (.load 0 344 8) &&
    w521.S0.reg .rcx == some (.load 0 40 8) && w521.S0.reg .rsi == some (.load 0 352 8) &&
    w521.S0.reg .rdi == some (.load 0 344 8) && w521.S0.reg .rsp == some (.ptr 0 24) &&
    w521.S0.reg .r13 == some (.load 0 192 8) && w521.S0.reg .r14 == some (.load 0 80 8) &&
    w521.S0.reg .r15 == some (.load 0 64 8) && loadSym w521.S0.mem 0 24 8 == .retAddr &&
    loadSym w521.S0.mem 1 0 8 == .lit 18446744073709551615 && loadSym w521.S0.mem 1 24 8 == .reg .r14 &&
    loadSym w521.S0.mem 1 16 8 == .reg .rbx && loadSym w521.S0.mem 1 8 8 == .load 0 40 8 &&
    writesWithin w521.S0 [(0, 24, 32), (1, 0, 32)] && w521.S0.regions == [1424, 32] &&
    keeps w521.S1 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12] && w521.S1.reg .rax == some (.load 0 112 8) &&
    w521.S1.reg .rcx == some (.load 0 40 8) && w521.S1.reg .rdi == some (.load 0 592 8) &&
    w521.S1.reg .rsp == some (.ptr 0 24) && w521.S1.reg .r13 == some (.load 0 192 8) &&
    w521.S1.reg .r14 == some (.load 0 80 8) && w521.S1.reg .r15 == some (.load 0 64 8) &&
    loadSym w521.S1.mem 0 24 8 == .retAddr && loadSym w521.S1.mem 1 0 8 == .lit 18446744073709551615 &&
    loadSym w521.S1.mem 1 24 8 == .reg .r14 && loadSym w521.S1.mem 1 16 8 == .reg .rbx &&
    loadSym w521.S1.mem 1 8 8 == .load 0 40 8 && writesWithin w521.S1 [(0, 24, 32), (1, 0, 32)] &&
    w521.S1.regions == [1424, 32] && keeps w521.S2 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w521.S2.reg .rax == some (.load 0 112 8) && w521.S2.reg .rcx == some (.load 0 40 8) &&
    w521.S2.reg .rdi == some (.reg .rbp) && w521.S2.reg .rsp == some (.ptr 0 24) &&
    w521.S2.reg .r13 == some (.load 0 192 8) && w521.S2.reg .r15 == some (.load 0 64 8) &&
    loadSym w521.S2.mem 0 24 8 == .retAddr && loadSym w521.S2.mem 1 0 8 == .lit 18446744073709551615 &&
    loadSym w521.S2.mem 1 24 8 == .reg .r14 && loadSym w521.S2.mem 1 16 8 == .reg .rbx &&
    loadSym w521.S2.mem 1 8 8 == .load 0 40 8 && writesWithin w521.S2 [(0, 24, 32), (1, 0, 32)] &&
    w521.S2.regions == [1424, 32]) = true := by
  decide +kernel

theorem w551_ok : (csOk w551.S0 && keeps w551.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w551.S0.reg .rsp == some (.ptr 0 32) && w551.S0.mem == [] && w551.S0.regions == [1424] &&
    keeps w551.S1 [.rbx, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w551.S1.reg .rax == some (.bin .add .W64 (.load 0 128 8) (.lit 48)) &&
    w551.S1.reg .rcx == some (.load 0 120 8) && w551.S1.reg .rdx == some (.ptr 0 224) &&
    w551.S1.reg .rsi == some (.load 0 128 8) && w551.S1.reg .rbp == some (.lit 0) &&
    w551.S1.reg .rsp == some (.ptr 0 32) && w551.S1.reg .r14 == some (.lit 0) &&
    loadSym w551.S1.mem 0 72 8 == .bin .add .W64 (.load 0 128 8) (.lit 48) &&
    loadSym w551.S1.mem 0 48 8 == .bin .add .W64 (.load 0 48 8) (.lit 1) && loadSym w551.S1.mem 0 240 8 == .lit 0 &&
    loadSym w551.S1.mem 0 232 8 == .reg .rax && loadSym w551.S1.mem 0 224 8 == .load 0 120 8 &&
    writesWithin w551.S1 [(0, 48, 56), (0, 72, 80), (0, 224, 248)] && w551.S1.regions == [1424]) = true := by
  decide +kernel

theorem w564_ok : (keeps w564.S0 [.rax, .rbx, .rbp, .r9, .r10, .r11, .r12, .r13] &&
    w564.S0.reg .rcx == some (.load 1 96 8) && w564.S0.reg .rdx == some (.load 0 272 8) &&
    w564.S0.reg .rsi == some (.load 0 280 8) && w564.S0.reg .rdi == some (.ptr 0 368) &&
    w564.S0.reg .rsp == some (.ptr 0 24) && w564.S0.reg .r8 == some (.load 1 104 8) &&
    w564.S0.reg .r14 == some (.load 1 96 8) && w564.S0.reg .r15 == some (.load 1 104 8) &&
    loadSym w564.S0.mem 0 24 8 == .retAddr && loadSym w564.S0.mem 0 96 8 == .reg .r14 &&
    writesWithin w564.S0 [(0, 24, 32), (0, 96, 104)] && w564.S0.regions == [1424, 112]) = true := by
  decide +kernel

theorem w574_ok : (keeps w574.S0 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w574.S0.reg .rbx == some (.ptr 0 960) && w574.S0.reg .rdx == some (.reg .r15) &&
    w574.S0.reg .rsi == some (.reg .r14) && w574.S0.reg .rdi == some (.ptr 0 960) &&
    w574.S0.reg .rsp == some (.ptr 0 24) && loadSym w574.S0.mem 0 24 8 == .retAddr &&
    writesWithin w574.S0 [(0, 24, 32)] && w574.S0.regions == [1424]) = true := by
  decide +kernel

theorem w579_ok : (keeps w579.S0 [.rax, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w579.S0.reg .rbx == some (.ptr 0 960) && w579.S0.reg .rcx == some (.load 0 384 8) &&
    w579.S0.reg .rdx == some (.load 0 376 8) && w579.S0.reg .rsi == some (.ptr 0 960) &&
    w579.S0.reg .rdi == some (.ptr 0 416) && w579.S0.reg .rsp == some (.ptr 0 24) &&
    w579.S0.reg .r13 == some (.load 0 384 8) && w579.S0.reg .r14 == some (.ptr 0 416) &&
    loadSym w579.S0.mem 0 24 8 == .retAddr && loadSym w579.S0.mem 0 56 8 == .load 0 376 8 &&
    writesWithin w579.S0 [(0, 24, 32), (0, 56, 64)] && w579.S0.regions == [1424]) = true := by
  decide +kernel

theorem w587_ok : (keeps w587.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w587.S0.reg .rbx == some (.ptr 0 960) && w587.S0.reg .rsp == some (.ptr 0 32) &&
    w587.S0.reg .r14 == some (.ptr 0 416) && loadSym w587.S0.mem 0 48 8 == .bin .sub .W64 (.load 0 48 8) (.lit 1) &&
    writesWithin w587.S0 [(0, 48, 56)] && w587.S0.regions == [1424] &&
    keeps w587.S1 [.rax, .rbp, .r9, .r10, .r11, .r12, .r13, .r15] && w587.S1.reg .rbx == some (.ptr 0 960) &&
    w587.S1.reg .rcx == some (.load 0 72 8) && w587.S1.reg .rdx == some (.load 0 40 8) &&
    w587.S1.reg .rsi == some (.load 0 216 8) && w587.S1.reg .rdi == some (.ptr 0 960) &&
    w587.S1.reg .rsp == some (.ptr 0 24) && w587.S1.reg .r8 == some (.ptr 0 416) &&
    w587.S1.reg .r14 == some (.ptr 0 416) && loadSym w587.S1.mem 0 24 8 == .retAddr &&
    loadSym w587.S1.mem 0 48 8 == .bin .sub .W64 (.load 0 48 8) (.lit 1) &&
    writesWithin w587.S1 [(0, 24, 32), (0, 48, 56)] && w587.S1.regions == [1424]) = true := by
  decide +kernel

theorem w595_ok : (keeps w595.S0 [.rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] && w595.S0.reg .rax == some (.load 0 448
    8) && w595.S0.reg .rbx == some (.ptr 0 312) && w595.S0.reg .rcx == some (.load 0 296 8) && w595.S0.reg .rsi == some
    (.reg .r13) && w595.S0.reg .rdi == some (.ptr 0 312) && w595.S0.reg .rsp == some (.ptr 0 24) && w595.S0.reg .r14 ==
    some (.bin .add .W64 (.load 0 96 8) (.lit 2)) && w595.S0.reg .r15 == some (.load 0 368 8) && loadSym w595.S0.mem 0
    24 8 == .retAddr && loadSym w595.S0.mem 0 304 8 == .bin .add .W64 (.load 0 96 8) (.lit 2) && loadSym w595.S0.mem 3
    64 8 == .load 0 440 8 && loadSym w595.S0.mem 3 56 8 == .load 0 432 8 && loadSym w595.S0.mem 3 48 8 == .load 0 424 8
    && loadSym w595.S0.mem 3 40 8 == .load 0 416 8 && loadSym w595.S0.mem 0 104 8 == .load 0 296 8 && loadSym
    w595.S0.mem 3 72 8 == .load 0 448 8 && loadSym w595.S0.mem 2 32 8 == .lit 0 && loadSym w595.S0.mem 2 24 8 == .lit 0
    && loadSym w595.S0.mem 2 16 8 == .lit 0 && loadSym w595.S0.mem 2 8 8 == .lit 8 && loadSym w595.S0.mem 2 0 8 == .lit
    0 && loadSym w595.S0.mem 0 240 8 == .bin .add .W64 (.load 0 240 8) (.lit 1) && loadSym w595.S0.mem 1 24 8 == .load 0
    984 8 && loadSym w595.S0.mem 1 16 8 == .load 0 976 8 && loadSym w595.S0.mem 1 8 8 == .load 0 968 8 && loadSym
    w595.S0.mem 1 0 8 == .load 0 960 8 && writesWithin w595.S0 [(0, 24, 32), (0, 104, 112), (0, 240, 248), (0, 304,
    312), (1, 0, 32), (2, 0, 40), (3, 40, 80)] && w595.S0.regions == [1424, 32, 40, 80] && keeps w595.S1 [.rbp, .r8,
    .r9, .r10, .r11, .r12, .r13, .r15] && w595.S1.reg .rax == some (.load 0 448 8) && w595.S1.reg .rbx == some (.ptr 0
    312) && w595.S1.reg .rcx == some (.load 0 296 8) && w595.S1.reg .rdx == some (.lit 0) && w595.S1.reg .rsi == some
    (.reg .r13) && w595.S1.reg .rdi == some (.ptr 0 312) && w595.S1.reg .rsp == some (.ptr 0 24) && w595.S1.reg .r14 ==
    some (.bin .add .W64 (.load 0 96 8) (.lit 2)) && loadSym w595.S1.mem 0 24 8 == .retAddr && loadSym w595.S1.mem 0 304
    8 == .bin .add .W64 (.load 0 96 8) (.lit 2) && loadSym w595.S1.mem 3 64 8 == .load 0 440 8 && loadSym w595.S1.mem 3
    56 8 == .load 0 432 8 && loadSym w595.S1.mem 3 48 8 == .load 0 424 8 && loadSym w595.S1.mem 3 40 8 == .load 0 416 8
    && loadSym w595.S1.mem 0 104 8 == .load 0 296 8 && loadSym w595.S1.mem 3 72 8 == .load 0 448 8 && loadSym
    w595.S1.mem 2 32 8 == .lit 0 && loadSym w595.S1.mem 2 24 8 == .lit 0 && loadSym w595.S1.mem 2 16 8 == .lit 0 &&
    loadSym w595.S1.mem 2 8 8 == .lit 8 && loadSym w595.S1.mem 2 0 8 == .lit 0 && loadSym w595.S1.mem 0 240 8 == .bin
    .add .W64 (.load 0 240 8) (.lit 1) && loadSym w595.S1.mem 1 24 8 == .load 0 984 8 && loadSym w595.S1.mem 1 16 8 ==
    .load 0 976 8 && loadSym w595.S1.mem 1 8 8 == .load 0 968 8 && loadSym w595.S1.mem 1 0 8 == .load 0 960 8 &&
    writesWithin w595.S1 [(0, 24, 32), (0, 104, 112), (0, 240, 248), (0, 304, 312), (1, 0, 32), (2, 0, 40), (3, 40, 80)]
    && w595.S1.regions == [1424, 32, 40, 80] && keeps w595.S2 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15]
    && w595.S2.reg .rax == some (.load 0 104 8)) = true := by
  decide +kernel

theorem w595_ok_2 : (w595.S2.reg .rbx == some (.ptr 0 312) && w595.S2.reg .rcx == some (.lit 0) && w595.S2.reg .rdi ==
    some (.ptr 0 288) && w595.S2.reg .rsp == some (.ptr 0 24) && w595.S2.reg .r14 == some (.bin .add .W64 (.load 0 96 8)
    (.lit 1)) && loadSym w595.S2.mem 0 24 8 == .retAddr && loadSym w595.S2.mem 0 304 8 == .bin .add .W64 (.load 0 96 8)
    (.lit 1) && loadSym w595.S2.mem 2 32 8 == .lit 0 && loadSym w595.S2.mem 2 24 8 == .lit 0 && loadSym w595.S2.mem 2 16
    8 == .lit 0 && loadSym w595.S2.mem 2 8 8 == .lit 8 && loadSym w595.S2.mem 2 0 8 == .lit 0 && loadSym w595.S2.mem 0
    240 8 == .bin .add .W64 (.load 0 240 8) (.lit 1) && loadSym w595.S2.mem 1 24 8 == .load 0 984 8 && loadSym
    w595.S2.mem 1 16 8 == .load 0 976 8 && loadSym w595.S2.mem 1 8 8 == .load 0 968 8 && loadSym w595.S2.mem 1 0 8 ==
    .load 0 960 8 && writesWithin w595.S2 [(0, 24, 32), (0, 240, 248), (0, 304, 312), (1, 0, 32), (2, 0, 40)] &&
    w595.S2.regions == [1424, 32, 40, 80] && keeps w595.S3 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w595.S3.reg .rax == some (.load 0 104 8) && w595.S3.reg .rbx == some (.load 0 96 8) && w595.S3.reg .rcx == some
    (.bin .shl .W64 (.load 0 240 8) (.lit 5)) && w595.S3.reg .rdi == some (.ptr 0 288) && w595.S3.reg .rsp == some (.ptr
    0 24) && w595.S3.reg .r14 == some (.ptr 0 416) && loadSym w595.S3.mem 0 24 8 == .retAddr && loadSym w595.S3.mem 0
    240 8 == .bin .add .W64 (.load 0 240 8) (.lit 1) && loadSym w595.S3.mem 1 24 8 == .load 0 984 8 && loadSym
    w595.S3.mem 1 16 8 == .load 0 976 8 && loadSym w595.S3.mem 1 8 8 == .load 0 968 8 && loadSym w595.S3.mem 1 0 8 ==
    .load 0 960 8 && writesWithin w595.S3 [(0, 24, 32), (0, 240, 248), (1, 0, 32)] && w595.S3.regions == [1424, 32, 40,
    80] && keeps w595.S4 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w595.S4.reg .rbx ==
    some (.load 0 240 8) && w595.S4.reg .rdi == some (.ptr 0 224) && w595.S4.reg .rsp == some (.ptr 0 24) && w595.S4.reg
    .r14 == some (.ptr 0 416) && loadSym w595.S4.mem 0 24 8 == .retAddr && writesWithin w595.S4 [(0, 24, 32)] &&
    w595.S4.regions == [1424, 32, 40, 80]) = true := by
  decide +kernel

theorem w600_ok : (keeps w600.S0 [.rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] && w600.S0.reg .rax == some (.load 0 448
    8) && w600.S0.reg .rbx == some (.ptr 0 312) && w600.S0.reg .rcx == some (.load 0 296 8) && w600.S0.reg .rsi == some
    (.reg .r13) && w600.S0.reg .rdi == some (.ptr 0 312) && w600.S0.reg .rsp == some (.ptr 0 24) && w600.S0.reg .r14 ==
    some (.bin .add .W64 (.load 0 96 8) (.lit 2)) && w600.S0.reg .r15 == some (.load 0 368 8) && loadSym w600.S0.mem 0
    24 8 == .retAddr && loadSym w600.S0.mem 0 304 8 == .bin .add .W64 (.load 0 96 8) (.lit 2) && loadSym w600.S0.mem 3
    64 8 == .load 0 440 8 && loadSym w600.S0.mem 3 56 8 == .load 0 432 8 && loadSym w600.S0.mem 3 48 8 == .load 0 424 8
    && loadSym w600.S0.mem 3 40 8 == .load 0 416 8 && loadSym w600.S0.mem 0 104 8 == .load 0 296 8 && loadSym
    w600.S0.mem 3 72 8 == .load 0 448 8 && loadSym w600.S0.mem 2 32 8 == .lit 0 && loadSym w600.S0.mem 2 24 8 == .lit 0
    && loadSym w600.S0.mem 2 16 8 == .lit 0 && loadSym w600.S0.mem 2 8 8 == .lit 8 && loadSym w600.S0.mem 2 0 8 == .lit
    0 && loadSym w600.S0.mem 0 240 8 == .bin .add .W64 (.reg .rbx) (.lit 1) && loadSym w600.S0.mem 1 24 8 == .load 0 984
    8 && loadSym w600.S0.mem 1 16 8 == .load 0 976 8 && loadSym w600.S0.mem 1 8 8 == .load 0 968 8 && loadSym
    w600.S0.mem 1 0 8 == .load 0 960 8 && writesWithin w600.S0 [(0, 24, 32), (0, 104, 112), (0, 240, 248), (0, 304,
    312), (1, 0, 32), (2, 0, 40), (3, 40, 80)] && w600.S0.regions == [1424, 32, 40, 80] && keeps w600.S1 [.rbp, .r8,
    .r9, .r10, .r11, .r12, .r13, .r15] && w600.S1.reg .rax == some (.load 0 448 8) && w600.S1.reg .rbx == some (.ptr 0
    312) && w600.S1.reg .rcx == some (.load 0 296 8) && w600.S1.reg .rdx == some (.lit 0) && w600.S1.reg .rsi == some
    (.reg .r13) && w600.S1.reg .rdi == some (.ptr 0 312) && w600.S1.reg .rsp == some (.ptr 0 24) && w600.S1.reg .r14 ==
    some (.bin .add .W64 (.load 0 96 8) (.lit 2)) && loadSym w600.S1.mem 0 24 8 == .retAddr && loadSym w600.S1.mem 0 304
    8 == .bin .add .W64 (.load 0 96 8) (.lit 2) && loadSym w600.S1.mem 3 64 8 == .load 0 440 8 && loadSym w600.S1.mem 3
    56 8 == .load 0 432 8 && loadSym w600.S1.mem 3 48 8 == .load 0 424 8 && loadSym w600.S1.mem 3 40 8 == .load 0 416 8
    && loadSym w600.S1.mem 0 104 8 == .load 0 296 8 && loadSym w600.S1.mem 3 72 8 == .load 0 448 8 && loadSym
    w600.S1.mem 2 32 8 == .lit 0 && loadSym w600.S1.mem 2 24 8 == .lit 0 && loadSym w600.S1.mem 2 16 8 == .lit 0 &&
    loadSym w600.S1.mem 2 8 8 == .lit 8 && loadSym w600.S1.mem 2 0 8 == .lit 0 && loadSym w600.S1.mem 0 240 8 == .bin
    .add .W64 (.reg .rbx) (.lit 1) && loadSym w600.S1.mem 1 24 8 == .load 0 984 8 && loadSym w600.S1.mem 1 16 8 == .load
    0 976 8 && loadSym w600.S1.mem 1 8 8 == .load 0 968 8 && loadSym w600.S1.mem 1 0 8 == .load 0 960 8 && writesWithin
    w600.S1 [(0, 24, 32), (0, 104, 112), (0, 240, 248), (0, 304, 312), (1, 0, 32), (2, 0, 40), (3, 40, 80)] &&
    w600.S1.regions == [1424, 32, 40, 80] && keeps w600.S2 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w600.S2.reg .rax == some (.load 0 104 8)) = true := by
  decide +kernel

theorem w600_ok_2 : (w600.S2.reg .rbx == some (.ptr 0 312) && w600.S2.reg .rcx == some (.lit 0) && w600.S2.reg .rdi ==
    some (.ptr 0 288) && w600.S2.reg .rsp == some (.ptr 0 24) && w600.S2.reg .r14 == some (.bin .add .W64 (.load 0 96 8)
    (.lit 1)) && loadSym w600.S2.mem 0 24 8 == .retAddr && loadSym w600.S2.mem 0 304 8 == .bin .add .W64 (.load 0 96 8)
    (.lit 1) && loadSym w600.S2.mem 2 32 8 == .lit 0 && loadSym w600.S2.mem 2 24 8 == .lit 0 && loadSym w600.S2.mem 2 16
    8 == .lit 0 && loadSym w600.S2.mem 2 8 8 == .lit 8 && loadSym w600.S2.mem 2 0 8 == .lit 0 && loadSym w600.S2.mem 0
    240 8 == .bin .add .W64 (.reg .rbx) (.lit 1) && loadSym w600.S2.mem 1 24 8 == .load 0 984 8 && loadSym w600.S2.mem 1
    16 8 == .load 0 976 8 && loadSym w600.S2.mem 1 8 8 == .load 0 968 8 && loadSym w600.S2.mem 1 0 8 == .load 0 960 8 &&
    writesWithin w600.S2 [(0, 24, 32), (0, 240, 248), (0, 304, 312), (1, 0, 32), (2, 0, 40)] && w600.S2.regions ==
    [1424, 32, 40, 80] && keeps w600.S3 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w600.S3.reg .rax
    == some (.load 0 104 8) && w600.S3.reg .rbx == some (.load 0 96 8) && w600.S3.reg .rcx == some (.bin .shl .W64 (.reg
    .rbx) (.lit 5)) && w600.S3.reg .rdi == some (.ptr 0 288) && w600.S3.reg .rsp == some (.ptr 0 24) && w600.S3.reg .r14
    == some (.ptr 0 416) && loadSym w600.S3.mem 0 24 8 == .retAddr && loadSym w600.S3.mem 0 240 8 == .bin .add .W64
    (.reg .rbx) (.lit 1) && loadSym w600.S3.mem 1 24 8 == .load 0 984 8 && loadSym w600.S3.mem 1 16 8 == .load 0 976 8
    && loadSym w600.S3.mem 1 8 8 == .load 0 968 8 && loadSym w600.S3.mem 1 0 8 == .load 0 960 8 && writesWithin w600.S3
    [(0, 24, 32), (0, 240, 248), (1, 0, 32)] && w600.S3.regions == [1424, 32, 40, 80]) = true := by
  decide +kernel

theorem w615_ok : (keeps w615.S0 [.rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] && w615.S0.reg .rax == some (.load 0 448
    8) && w615.S0.reg .rbx == some (.ptr 0 312) && w615.S0.reg .rcx == some (.load 0 296 8) && w615.S0.reg .rsi == some
    (.reg .r13) && w615.S0.reg .rdi == some (.ptr 0 312) && w615.S0.reg .rsp == some (.ptr 0 24) && w615.S0.reg .r14 ==
    some (.bin .add .W64 (.reg .rbx) (.lit 2)) && w615.S0.reg .r15 == some (.load 0 368 8) && loadSym w615.S0.mem 0 24 8
    == .retAddr && loadSym w615.S0.mem 0 304 8 == .bin .add .W64 (.reg .rbx) (.lit 2) && loadSym w615.S0.mem 1 64 8 ==
    .load 0 440 8 && loadSym w615.S0.mem 1 56 8 == .load 0 432 8 && loadSym w615.S0.mem 1 48 8 == .load 0 424 8 &&
    loadSym w615.S0.mem 1 40 8 == .load 0 416 8 && loadSym w615.S0.mem 0 104 8 == .load 0 296 8 && loadSym w615.S0.mem 1
    72 8 == .load 0 448 8 && loadSym w615.S0.mem 1 32 8 == .lit 0 && loadSym w615.S0.mem 1 24 8 == .lit 0 && loadSym
    w615.S0.mem 1 16 8 == .lit 0 && loadSym w615.S0.mem 1 8 8 == .lit 8 && loadSym w615.S0.mem 1 0 8 == .lit 0 &&
    writesWithin w615.S0 [(0, 24, 32), (0, 104, 112), (0, 304, 312), (1, 0, 80)] && w615.S0.regions == [1424, 80] &&
    keeps w615.S1 [.rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w615.S1.reg .rax == some (.load 0 448 8) &&
    w615.S1.reg .rbx == some (.ptr 0 312) && w615.S1.reg .rcx == some (.load 0 296 8) && w615.S1.reg .rdx == some (.lit
    0) && w615.S1.reg .rsi == some (.reg .r13) && w615.S1.reg .rdi == some (.ptr 0 312) && w615.S1.reg .rsp == some
    (.ptr 0 24) && w615.S1.reg .r14 == some (.bin .add .W64 (.reg .rbx) (.lit 2)) && loadSym w615.S1.mem 0 24 8 ==
    .retAddr && loadSym w615.S1.mem 0 304 8 == .bin .add .W64 (.reg .rbx) (.lit 2) && loadSym w615.S1.mem 1 64 8 ==
    .load 0 440 8 && loadSym w615.S1.mem 1 56 8 == .load 0 432 8 && loadSym w615.S1.mem 1 48 8 == .load 0 424 8 &&
    loadSym w615.S1.mem 1 40 8 == .load 0 416 8 && loadSym w615.S1.mem 0 104 8 == .load 0 296 8 && loadSym w615.S1.mem 1
    72 8 == .load 0 448 8 && loadSym w615.S1.mem 1 32 8 == .lit 0 && loadSym w615.S1.mem 1 24 8 == .lit 0 && loadSym
    w615.S1.mem 1 16 8 == .lit 0 && loadSym w615.S1.mem 1 8 8 == .lit 8 && loadSym w615.S1.mem 1 0 8 == .lit 0 &&
    writesWithin w615.S1 [(0, 24, 32), (0, 104, 112), (0, 304, 312), (1, 0, 80)] && w615.S1.regions == [1424, 80] &&
    keeps w615.S2 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w615.S2.reg .rax == some (.load 0 296 8)
    && w615.S2.reg .rbx == some (.ptr 0 312) && w615.S2.reg .rcx == some (.lit 0) && w615.S2.reg .rdi == some (.ptr 0
    288) && w615.S2.reg .rsp == some (.ptr 0 24) && w615.S2.reg .r14 == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    loadSym w615.S2.mem 0 24 8 == .retAddr && loadSym w615.S2.mem 0 304 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
    loadSym w615.S2.mem 1 32 8 == .lit 0 && loadSym w615.S2.mem 1 24 8 == .lit 0 && loadSym w615.S2.mem 1 16 8 == .lit
    0) = true := by
  decide +kernel

theorem w615_ok_2 : (loadSym w615.S2.mem 1 8 8 == .lit 8 && loadSym w615.S2.mem 1 0 8 == .lit 0 && writesWithin w615.S2
    [(0, 24, 32), (0, 304, 312), (1, 0, 40)] && w615.S2.regions == [1424, 80]) = true := by
  decide +kernel

theorem w631_ok : (keeps w631.S0 [.rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w631.S0.reg .rax == some (.load 0 448 8) && w631.S0.reg .rbx == some (.ptr 0 312) &&
    w631.S0.reg .rcx == some (.load 0 296 8) && w631.S0.reg .rsi == some (.reg .r13) &&
    w631.S0.reg .rdi == some (.ptr 0 312) && w631.S0.reg .rsp == some (.ptr 0 24) &&
    w631.S0.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) && w631.S0.reg .r15 == some (.load 0 368 8) &&
    loadSym w631.S0.mem 0 24 8 == .retAddr && loadSym w631.S0.mem 0 304 8 == .bin .add .W64 (.reg .r14) (.lit 1) &&
    loadSym w631.S0.mem 1 64 8 == .load 0 440 8 && loadSym w631.S0.mem 1 56 8 == .load 0 432 8 &&
    loadSym w631.S0.mem 1 48 8 == .load 0 424 8 && loadSym w631.S0.mem 1 40 8 == .load 0 416 8 &&
    loadSym w631.S0.mem 0 104 8 == .load 0 296 8 && loadSym w631.S0.mem 1 72 8 == .load 0 448 8 &&
    writesWithin w631.S0 [(0, 24, 32), (0, 104, 112), (0, 304, 312), (1, 40, 80)] && w631.S0.regions == [1424, 80] &&
    keeps w631.S1 [.rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w631.S1.reg .rax == some (.load 0 448 8) &&
    w631.S1.reg .rbx == some (.ptr 0 312) && w631.S1.reg .rcx == some (.load 0 296 8) &&
    w631.S1.reg .rdx == some (.lit 0) && w631.S1.reg .rsi == some (.reg .r13) &&
    w631.S1.reg .rdi == some (.ptr 0 312) && w631.S1.reg .rsp == some (.ptr 0 24) &&
    w631.S1.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) && loadSym w631.S1.mem 0 24 8 == .retAddr &&
    loadSym w631.S1.mem 0 304 8 == .bin .add .W64 (.reg .r14) (.lit 1) &&
    loadSym w631.S1.mem 1 64 8 == .load 0 440 8 && loadSym w631.S1.mem 1 56 8 == .load 0 432 8 &&
    loadSym w631.S1.mem 1 48 8 == .load 0 424 8 && loadSym w631.S1.mem 1 40 8 == .load 0 416 8 &&
    loadSym w631.S1.mem 0 104 8 == .load 0 296 8 && loadSym w631.S1.mem 1 72 8 == .load 0 448 8 &&
    writesWithin w631.S1 [(0, 24, 32), (0, 104, 112), (0, 304, 312), (1, 40, 80)] &&
    w631.S1.regions == [1424, 80]) = true := by
  decide +kernel

theorem w647_ok : (keeps w647.S0 [.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w647.S0.reg .rbx == some (.ptr 0 312) && w647.S0.reg .rsi == some (.reg .r13) &&
    w647.S0.reg .rdi == some (.ptr 0 312) && w647.S0.reg .rsp == some (.ptr 0 24) &&
    w647.S0.reg .r15 == some (.load 0 368 8) && loadSym w647.S0.mem 0 24 8 == .retAddr &&
    writesWithin w647.S0 [(0, 24, 32)] && w647.S0.regions == [1424]) = true := by
  decide +kernel

theorem w653_ok : (keeps w653.S0 [.rax, .rcx, .rdx, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] && w653.S0.reg
    .rbx == some (.bin .add .W64 (.reg .r13) (.load 0 328 8)) && w653.S0.reg .rsi == some (.load 0 128 8) && w653.S0.reg
    .rbp == some (.bin .add .W64 (.lit 80) (.reg .rbp)) && w653.S0.reg .rsp == some (.ptr 0 32) && loadSym w653.S0.mem 0
    88 8 == .bin .add .W64 (.lit 18446744073709551456) (.load 0 88 8) && loadSym w653.S0.mem 0 72 8 == .bin .add .W64
    (.lit 160) (.load 0 72 8) && loadSym w653.S0.mem 0 40 8 == .bin .add .W64 (.lit 48) (.load 0 40 8) && loadSym
    w653.S0.mem 0 328 8 == .bin .add .W64 (.reg .r13) (.load 0 328 8) && loadSym w653.S0.mem 0 200 8 == .bin .add .W64
    (.reg .r13) (.load 0 328 8) && writesWithin w653.S0 [(0, 40, 48), (0, 72, 80), (0, 88, 96), (0, 200, 208), (0, 328,
    336)] && w653.S0.regions == [1424, 24] && keeps w653.S1 [.rdx, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w653.S1.reg .rax == some (.lit 192153584101141162) && w653.S1.reg .rbx == some (.load 0 64 8) && w653.S1.reg .rcx ==
    some (.load 0 120 8) && w653.S1.reg .rsi == some (.load 0 128 8) && w653.S1.reg .rbp == some (.bin .add .W64 (.load
    0 896 8) (.bin .add .W64 (.load 0 120 8) (.load 0 800 8))) && w653.S1.reg .rsp == some (.ptr 0 32) && w653.S1.reg
    .r14 == some (.load 0 80 8) && loadSym w653.S1.mem 0 712 8 == .load 0 800 8 && loadSym w653.S1.mem 0 704 8 == .load
    0 120 8 && loadSym w653.S1.mem 0 696 8 == .un .tzcnt .W64 (.load 1 16 8) && loadSym w653.S1.mem 0 96 8 == .bin .add
    .W64 (.lit 2) (.load 0 96 8) && loadSym w653.S1.mem 0 88 8 == .bin .add .W64 (.lit 18446744073709551456) (.load 0 88
    8) && loadSym w653.S1.mem 0 72 8 == .bin .add .W64 (.lit 160) (.load 0 72 8) && loadSym w653.S1.mem 0 40 8 == .bin
    .add .W64 (.lit 48) (.load 0 40 8) && loadSym w653.S1.mem 0 328 8 == .bin .add .W64 (.reg .r13) (.load 0 328 8) &&
    loadSym w653.S1.mem 0 200 8 == .bin .add .W64 (.reg .r13) (.load 0 328 8) && writesWithin w653.S1 [(0, 40, 48), (0,
    72, 80), (0, 88, 104), (0, 200, 208), (0, 328, 336), (0, 696, 720)] && w653.S1.regions == [1424, 24] && keeps
    w653.S2 [.r8, .r9, .r10, .r11, .r12] && w653.S2.reg .rax == some (.ptr 0 680) && w653.S2.reg .rbx == some (.load 0
    64 8) && w653.S2.reg .rcx == some (.load 0 120 8) && w653.S2.reg .rdx == some (.ptr 0 416) && w653.S2.reg .rdi ==
    some (.bin .add .W64 (.load 0 896 8) (.bin .add .W64 (.load 0 120 8) (.load 0 800 8))) && w653.S2.reg .rbp == some
    (.bin .add .W64 (.load 0 896 8) (.bin .add .W64 (.load 0 120 8) (.load 0 800 8))) && w653.S2.reg .rsp == some (.ptr
    0 24) && w653.S2.reg .r14 == some (.load 0 80 8) && w653.S2.reg .r15 == some (.lit 8) && loadSym w653.S2.mem 0 24 8
    == .retAddr && loadSym w653.S2.mem 0 496 8 == .lit 8 && loadSym w653.S2.mem 0 488 8 == .load 0 80 8 && loadSym
    w653.S2.mem 0 480 8 == .ptr 0 680 && loadSym w653.S2.mem 0 472 8 == .load 0 64 8 && loadSym w653.S2.mem 0 464 8 ==
    .ptr 0 712 && loadSym w653.S2.mem 0 456 8 == .ptr 0 696 && loadSym w653.S2.mem 0 448 8 == .load 0 216 8 && loadSym
    w653.S2.mem 0 440 8 == .load 0 120 8 && loadSym w653.S2.mem 0 432 8 == .load 0 128 8 && loadSym w653.S2.mem 0 424 8
    == .ptr 0 224 && loadSym w653.S2.mem 0 416 8 == .ptr 0 704 && loadSym w653.S2.mem 0 944 8 == .lit 8 && loadSym
    w653.S2.mem 0 936 8 == .lit 0 && loadSym w653.S2.mem 0 712 8 == .load 0 800 8 && loadSym w653.S2.mem 0 704 8 ==
    .load 0 120 8 && loadSym w653.S2.mem 0 696 8 == .un .tzcnt .W64 (.load 1 16 8) && loadSym w653.S2.mem 0 96 8 == .bin
    .add .W64 (.lit 2) (.load 0 96 8) && loadSym w653.S2.mem 0 88 8 == .bin .add .W64 (.lit 18446744073709551456) (.load
    0 88 8)) = true := by
  decide +kernel

theorem w653_ok_2 : (loadSym w653.S2.mem 0 72 8 == .bin .add .W64 (.lit 160) (.load 0 72 8) && loadSym w653.S2.mem 0 40
    8 == .bin .add .W64 (.lit 48) (.load 0 40 8) && loadSym w653.S2.mem 0 328 8 == .bin .add .W64 (.reg .r13) (.load 0
    328 8) && loadSym w653.S2.mem 0 200 8 == .bin .add .W64 (.reg .r13) (.load 0 328 8) && writesWithin w653.S2 [(0, 24,
    32), (0, 40, 48), (0, 72, 80), (0, 88, 104), (0, 200, 208), (0, 328, 336), (0, 416, 504), (0, 696, 720), (0, 936,
    952)] && w653.S2.regions == [1424, 24] && keeps w653.S3 [.rdx, .r8, .r9, .r10, .r11, .r12, .r15] && w653.S3.reg .rax
    == some (.bin .shl .W64 (.bin .add .W64 (.load 0 896 8) (.bin .add .W64 (.load 0 120 8) (.load 0 800 8))) (.lit 4))
    && w653.S3.reg .rbx == some (.load 0 64 8) && w653.S3.reg .rcx == some (.load 0 120 8) && w653.S3.reg .rsi == some
    (.lit 8) && w653.S3.reg .rbp == some (.bin .add .W64 (.load 0 896 8) (.bin .add .W64 (.load 0 120 8) (.load 0 800
    8))) && w653.S3.reg .rsp == some (.ptr 0 24) && w653.S3.reg .r14 == some (.load 0 80 8) && loadSym w653.S3.mem 0 24
    8 == .retAddr && loadSym w653.S3.mem 0 712 8 == .load 0 800 8 && loadSym w653.S3.mem 0 704 8 == .load 0 120 8 &&
    loadSym w653.S3.mem 0 696 8 == .un .tzcnt .W64 (.load 1 16 8) && loadSym w653.S3.mem 0 96 8 == .bin .add .W64 (.lit
    2) (.load 0 96 8) && loadSym w653.S3.mem 0 88 8 == .bin .add .W64 (.lit 18446744073709551456) (.load 0 88 8) &&
    loadSym w653.S3.mem 0 72 8 == .bin .add .W64 (.lit 160) (.load 0 72 8) && loadSym w653.S3.mem 0 40 8 == .bin .add
    .W64 (.lit 48) (.load 0 40 8) && loadSym w653.S3.mem 0 328 8 == .bin .add .W64 (.reg .r13) (.load 0 328 8) &&
    loadSym w653.S3.mem 0 200 8 == .bin .add .W64 (.reg .r13) (.load 0 328 8) && writesWithin w653.S3 [(0, 24, 32), (0,
    40, 48), (0, 72, 80), (0, 88, 104), (0, 200, 208), (0, 328, 336), (0, 696, 720)] && w653.S3.regions == [1424, 24] &&
    keeps w653.S4 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] && w653.S4.reg .rbx ==
    some (.bin .add .W64 (.reg .r13) (.load 0 328 8)) && w653.S4.reg .rdi == some (.load 0 56 8) && w653.S4.reg .rsp ==
    some (.ptr 0 24) && loadSym w653.S4.mem 0 24 8 == .retAddr && loadSym w653.S4.mem 0 328 8 == .bin .add .W64 (.reg
    .r13) (.load 0 328 8) && loadSym w653.S4.mem 0 200 8 == .bin .add .W64 (.reg .r13) (.load 0 328 8) && writesWithin
    w653.S4 [(0, 24, 32), (0, 200, 208), (0, 328, 336)] && w653.S4.regions == [1424, 24] && keeps w653.S5 [.rax, .rcx,
    .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] && w653.S5.reg .rbx == some (.load 0 328 8) && w653.S5.reg .rdx
    == some (.bin .shl .W64 (.reg .r13) (.lit 4)) && w653.S5.reg .rsi == some (.load 0 56 8) && w653.S5.reg .rdi == some
    (.bin .add .W64 (.load 0 320 8) (.bin .shl .W64 (.load 0 328 8) (.lit 4))) && w653.S5.reg .rsp == some (.ptr 0 24)
    && loadSym w653.S5.mem 0 24 8 == .retAddr && writesWithin w653.S5 [(0, 24, 32)] && w653.S5.regions == [1424, 24]) =
    true := by
  decide +kernel

theorem w663_ok : (keeps w663.S0 [.rax, .rcx, .rdx, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] && w663.S0.reg
    .rbx == some (.bin .add .W64 (.reg .r13) (.reg .rbx)) && w663.S0.reg .rsi == some (.load 0 128 8) && w663.S0.reg
    .rbp == some (.bin .add .W64 (.lit 80) (.reg .rbp)) && w663.S0.reg .rsp == some (.ptr 0 32) && loadSym w663.S0.mem 0
    88 8 == .bin .add .W64 (.lit 18446744073709551456) (.load 0 88 8) && loadSym w663.S0.mem 0 72 8 == .bin .add .W64
    (.lit 160) (.load 0 72 8) && loadSym w663.S0.mem 0 40 8 == .bin .add .W64 (.lit 48) (.load 0 40 8) && loadSym
    w663.S0.mem 0 328 8 == .bin .add .W64 (.reg .r13) (.reg .rbx) && loadSym w663.S0.mem 0 200 8 == .bin .add .W64 (.reg
    .r13) (.reg .rbx) && writesWithin w663.S0 [(0, 40, 48), (0, 72, 80), (0, 88, 96), (0, 200, 208), (0, 328, 336)] &&
    w663.S0.regions == [1424, 24] && keeps w663.S1 [.rdx, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w663.S1.reg
    .rax == some (.lit 192153584101141162) && w663.S1.reg .rbx == some (.load 0 64 8) && w663.S1.reg .rcx == some (.load
    0 120 8) && w663.S1.reg .rsi == some (.load 0 128 8) && w663.S1.reg .rbp == some (.bin .add .W64 (.load 0 896 8)
    (.bin .add .W64 (.load 0 120 8) (.load 0 800 8))) && w663.S1.reg .rsp == some (.ptr 0 32) && w663.S1.reg .r14 ==
    some (.load 0 80 8) && loadSym w663.S1.mem 0 712 8 == .load 0 800 8 && loadSym w663.S1.mem 0 704 8 == .load 0 120 8
    && loadSym w663.S1.mem 0 696 8 == .un .tzcnt .W64 (.load 1 16 8) && loadSym w663.S1.mem 0 96 8 == .bin .add .W64
    (.lit 2) (.load 0 96 8) && loadSym w663.S1.mem 0 88 8 == .bin .add .W64 (.lit 18446744073709551456) (.load 0 88 8)
    && loadSym w663.S1.mem 0 72 8 == .bin .add .W64 (.lit 160) (.load 0 72 8) && loadSym w663.S1.mem 0 40 8 == .bin .add
    .W64 (.lit 48) (.load 0 40 8) && loadSym w663.S1.mem 0 328 8 == .bin .add .W64 (.reg .r13) (.reg .rbx) && loadSym
    w663.S1.mem 0 200 8 == .bin .add .W64 (.reg .r13) (.reg .rbx) && writesWithin w663.S1 [(0, 40, 48), (0, 72, 80), (0,
    88, 104), (0, 200, 208), (0, 328, 336), (0, 696, 720)] && w663.S1.regions == [1424, 24] && keeps w663.S2 [.r8, .r9,
    .r10, .r11, .r12] && w663.S2.reg .rax == some (.ptr 0 680) && w663.S2.reg .rbx == some (.load 0 64 8) && w663.S2.reg
    .rcx == some (.load 0 120 8) && w663.S2.reg .rdx == some (.ptr 0 416) && w663.S2.reg .rdi == some (.bin .add .W64
    (.load 0 896 8) (.bin .add .W64 (.load 0 120 8) (.load 0 800 8))) && w663.S2.reg .rbp == some (.bin .add .W64 (.load
    0 896 8) (.bin .add .W64 (.load 0 120 8) (.load 0 800 8))) && w663.S2.reg .rsp == some (.ptr 0 24) && w663.S2.reg
    .r14 == some (.load 0 80 8) && w663.S2.reg .r15 == some (.lit 8) && loadSym w663.S2.mem 0 24 8 == .retAddr &&
    loadSym w663.S2.mem 0 496 8 == .lit 8 && loadSym w663.S2.mem 0 488 8 == .load 0 80 8 && loadSym w663.S2.mem 0 480 8
    == .ptr 0 680 && loadSym w663.S2.mem 0 472 8 == .load 0 64 8 && loadSym w663.S2.mem 0 464 8 == .ptr 0 712 && loadSym
    w663.S2.mem 0 456 8 == .ptr 0 696 && loadSym w663.S2.mem 0 448 8 == .load 0 216 8 && loadSym w663.S2.mem 0 440 8 ==
    .load 0 120 8 && loadSym w663.S2.mem 0 432 8 == .load 0 128 8 && loadSym w663.S2.mem 0 424 8 == .ptr 0 224 &&
    loadSym w663.S2.mem 0 416 8 == .ptr 0 704 && loadSym w663.S2.mem 0 944 8 == .lit 8 && loadSym w663.S2.mem 0 936 8 ==
    .lit 0 && loadSym w663.S2.mem 0 712 8 == .load 0 800 8 && loadSym w663.S2.mem 0 704 8 == .load 0 120 8 && loadSym
    w663.S2.mem 0 696 8 == .un .tzcnt .W64 (.load 1 16 8) && loadSym w663.S2.mem 0 96 8 == .bin .add .W64 (.lit 2)
    (.load 0 96 8) && loadSym w663.S2.mem 0 88 8 == .bin .add .W64 (.lit 18446744073709551456) (.load 0 88 8)) = true :=
    by
  decide +kernel

theorem w663_ok_2 : (loadSym w663.S2.mem 0 72 8 == .bin .add .W64 (.lit 160) (.load 0 72 8) && loadSym w663.S2.mem 0 40
    8 == .bin .add .W64 (.lit 48) (.load 0 40 8) && loadSym w663.S2.mem 0 328 8 == .bin .add .W64 (.reg .r13) (.reg
    .rbx) && loadSym w663.S2.mem 0 200 8 == .bin .add .W64 (.reg .r13) (.reg .rbx) && writesWithin w663.S2 [(0, 24, 32),
    (0, 40, 48), (0, 72, 80), (0, 88, 104), (0, 200, 208), (0, 328, 336), (0, 416, 504), (0, 696, 720), (0, 936, 952)]
    && w663.S2.regions == [1424, 24] && keeps w663.S3 [.rdx, .r8, .r9, .r10, .r11, .r12, .r15] && w663.S3.reg .rax ==
    some (.bin .shl .W64 (.bin .add .W64 (.load 0 896 8) (.bin .add .W64 (.load 0 120 8) (.load 0 800 8))) (.lit 4)) &&
    w663.S3.reg .rbx == some (.load 0 64 8) && w663.S3.reg .rcx == some (.load 0 120 8) && w663.S3.reg .rsi == some
    (.lit 8) && w663.S3.reg .rbp == some (.bin .add .W64 (.load 0 896 8) (.bin .add .W64 (.load 0 120 8) (.load 0 800
    8))) && w663.S3.reg .rsp == some (.ptr 0 24) && w663.S3.reg .r14 == some (.load 0 80 8) && loadSym w663.S3.mem 0 24
    8 == .retAddr && loadSym w663.S3.mem 0 712 8 == .load 0 800 8 && loadSym w663.S3.mem 0 704 8 == .load 0 120 8 &&
    loadSym w663.S3.mem 0 696 8 == .un .tzcnt .W64 (.load 1 16 8) && loadSym w663.S3.mem 0 96 8 == .bin .add .W64 (.lit
    2) (.load 0 96 8) && loadSym w663.S3.mem 0 88 8 == .bin .add .W64 (.lit 18446744073709551456) (.load 0 88 8) &&
    loadSym w663.S3.mem 0 72 8 == .bin .add .W64 (.lit 160) (.load 0 72 8) && loadSym w663.S3.mem 0 40 8 == .bin .add
    .W64 (.lit 48) (.load 0 40 8) && loadSym w663.S3.mem 0 328 8 == .bin .add .W64 (.reg .r13) (.reg .rbx) && loadSym
    w663.S3.mem 0 200 8 == .bin .add .W64 (.reg .r13) (.reg .rbx) && writesWithin w663.S3 [(0, 24, 32), (0, 40, 48), (0,
    72, 80), (0, 88, 104), (0, 200, 208), (0, 328, 336), (0, 696, 720)] && w663.S3.regions == [1424, 24] && keeps
    w663.S4 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] && w663.S4.reg .rbx == some
    (.bin .add .W64 (.reg .r13) (.reg .rbx)) && w663.S4.reg .rdi == some (.load 0 56 8) && w663.S4.reg .rsp == some
    (.ptr 0 24) && loadSym w663.S4.mem 0 24 8 == .retAddr && loadSym w663.S4.mem 0 328 8 == .bin .add .W64 (.reg .r13)
    (.reg .rbx) && loadSym w663.S4.mem 0 200 8 == .bin .add .W64 (.reg .r13) (.reg .rbx) && writesWithin w663.S4 [(0,
    24, 32), (0, 200, 208), (0, 328, 336)] && w663.S4.regions == [1424, 24]) = true := by
  decide +kernel

theorem w671_ok : (keeps w671.S0 [.rax, .rbx, .rcx, .rdx, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w671.S0.reg .rsi == some (.load 0 128 8) && w671.S0.reg .rbp == some (.bin .add .W64 (.lit 80) (.reg .rbp)) &&
    w671.S0.reg .rsp == some (.ptr 0 32) && loadSym w671.S0.mem 0 88 8 == .bin .add .W64 (.lit 18446744073709551456)
    (.load 0 88 8) && loadSym w671.S0.mem 0 72 8 == .bin .add .W64 (.lit 160) (.load 0 72 8) && loadSym w671.S0.mem 0 40
    8 == .bin .add .W64 (.lit 48) (.load 0 40 8) && writesWithin w671.S0 [(0, 40, 48), (0, 72, 80), (0, 88, 96)] &&
    w671.S0.regions == [1424, 24] && keeps w671.S1 [.rdx, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w671.S1.reg
    .rax == some (.lit 192153584101141162) && w671.S1.reg .rbx == some (.load 0 64 8) && w671.S1.reg .rcx == some (.load
    0 120 8) && w671.S1.reg .rsi == some (.load 0 128 8) && w671.S1.reg .rbp == some (.bin .add .W64 (.load 0 896 8)
    (.bin .add .W64 (.load 0 120 8) (.load 0 800 8))) && w671.S1.reg .rsp == some (.ptr 0 32) && w671.S1.reg .r14 ==
    some (.load 0 80 8) && loadSym w671.S1.mem 0 712 8 == .load 0 800 8 && loadSym w671.S1.mem 0 704 8 == .load 0 120 8
    && loadSym w671.S1.mem 0 696 8 == .un .tzcnt .W64 (.load 1 16 8) && loadSym w671.S1.mem 0 96 8 == .bin .add .W64
    (.lit 2) (.load 0 96 8) && loadSym w671.S1.mem 0 88 8 == .bin .add .W64 (.lit 18446744073709551456) (.load 0 88 8)
    && loadSym w671.S1.mem 0 72 8 == .bin .add .W64 (.lit 160) (.load 0 72 8) && loadSym w671.S1.mem 0 40 8 == .bin .add
    .W64 (.lit 48) (.load 0 40 8) && writesWithin w671.S1 [(0, 40, 48), (0, 72, 80), (0, 88, 104), (0, 696, 720)] &&
    w671.S1.regions == [1424, 24] && keeps w671.S2 [.r8, .r9, .r10, .r11, .r12] && w671.S2.reg .rax == some (.ptr 0 680)
    && w671.S2.reg .rbx == some (.load 0 64 8) && w671.S2.reg .rcx == some (.load 0 120 8) && w671.S2.reg .rdx == some
    (.ptr 0 416) && w671.S2.reg .rdi == some (.bin .add .W64 (.load 0 896 8) (.bin .add .W64 (.load 0 120 8) (.load 0
    800 8))) && w671.S2.reg .rbp == some (.bin .add .W64 (.load 0 896 8) (.bin .add .W64 (.load 0 120 8) (.load 0 800
    8))) && w671.S2.reg .rsp == some (.ptr 0 24) && w671.S2.reg .r14 == some (.load 0 80 8) && w671.S2.reg .r15 == some
    (.lit 8) && loadSym w671.S2.mem 0 24 8 == .retAddr && loadSym w671.S2.mem 0 496 8 == .lit 8 && loadSym w671.S2.mem 0
    488 8 == .load 0 80 8 && loadSym w671.S2.mem 0 480 8 == .ptr 0 680 && loadSym w671.S2.mem 0 472 8 == .load 0 64 8 &&
    loadSym w671.S2.mem 0 464 8 == .ptr 0 712 && loadSym w671.S2.mem 0 456 8 == .ptr 0 696 && loadSym w671.S2.mem 0 448
    8 == .load 0 216 8 && loadSym w671.S2.mem 0 440 8 == .load 0 120 8 && loadSym w671.S2.mem 0 432 8 == .load 0 128 8
    && loadSym w671.S2.mem 0 424 8 == .ptr 0 224 && loadSym w671.S2.mem 0 416 8 == .ptr 0 704 && loadSym w671.S2.mem 0
    944 8 == .lit 8 && loadSym w671.S2.mem 0 936 8 == .lit 0 && loadSym w671.S2.mem 0 712 8 == .load 0 800 8 && loadSym
    w671.S2.mem 0 704 8 == .load 0 120 8 && loadSym w671.S2.mem 0 696 8 == .un .tzcnt .W64 (.load 1 16 8) && loadSym
    w671.S2.mem 0 96 8 == .bin .add .W64 (.lit 2) (.load 0 96 8) && loadSym w671.S2.mem 0 88 8 == .bin .add .W64 (.lit
    18446744073709551456) (.load 0 88 8) && loadSym w671.S2.mem 0 72 8 == .bin .add .W64 (.lit 160) (.load 0 72 8) &&
    loadSym w671.S2.mem 0 40 8 == .bin .add .W64 (.lit 48) (.load 0 40 8) && writesWithin w671.S2 [(0, 24, 32), (0, 40,
    48), (0, 72, 80), (0, 88, 104), (0, 416, 504), (0, 696, 720), (0, 936, 952)] && w671.S2.regions == [1424, 24] &&
    keeps w671.S3 [.rdx, .r8, .r9, .r10, .r11, .r12, .r15]) = true := by
  decide +kernel

theorem w671_ok_2 : (w671.S3.reg .rax == some (.bin .shl .W64 (.bin .add .W64 (.load 0 896 8) (.bin .add .W64 (.load 0
    120 8) (.load 0 800 8))) (.lit 4)) && w671.S3.reg .rbx == some (.load 0 64 8) && w671.S3.reg .rcx == some (.load 0
    120 8) && w671.S3.reg .rsi == some (.lit 8) && w671.S3.reg .rbp == some (.bin .add .W64 (.load 0 896 8) (.bin .add
    .W64 (.load 0 120 8) (.load 0 800 8))) && w671.S3.reg .rsp == some (.ptr 0 24) && w671.S3.reg .r14 == some (.load 0
    80 8) && loadSym w671.S3.mem 0 24 8 == .retAddr && loadSym w671.S3.mem 0 712 8 == .load 0 800 8 && loadSym
    w671.S3.mem 0 704 8 == .load 0 120 8 && loadSym w671.S3.mem 0 696 8 == .un .tzcnt .W64 (.load 1 16 8) && loadSym
    w671.S3.mem 0 96 8 == .bin .add .W64 (.lit 2) (.load 0 96 8) && loadSym w671.S3.mem 0 88 8 == .bin .add .W64 (.lit
    18446744073709551456) (.load 0 88 8) && loadSym w671.S3.mem 0 72 8 == .bin .add .W64 (.lit 160) (.load 0 72 8) &&
    loadSym w671.S3.mem 0 40 8 == .bin .add .W64 (.lit 48) (.load 0 40 8) && writesWithin w671.S3 [(0, 24, 32), (0, 40,
    48), (0, 72, 80), (0, 88, 104), (0, 696, 720)] && w671.S3.regions == [1424, 24]) = true := by
  decide +kernel

theorem w712_ok : (keeps w712.S0 [.rbx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w712.S0.reg .rax == some (.reg .rbp) && w712.S0.reg .rcx == some (.load 0 120 8) &&
    w712.S0.reg .rsi == some (.load 0 128 8) && w712.S0.reg .rsp == some (.ptr 0 32) &&
    w712.S0.reg .r15 == some (.reg .rax) && w712.S0.mem == [] && w712.S0.regions == [1424] &&
    keeps w712.S1 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] && w712.S1.reg .rax == some (.ptr 0 680) &&
    w712.S1.reg .rcx == some (.load 0 120 8) && w712.S1.reg .rdx == some (.ptr 0 416) &&
    w712.S1.reg .rdi == some (.reg .rbp) && w712.S1.reg .rsp == some (.ptr 0 24) &&
    w712.S1.reg .r15 == some (.reg .rax) && loadSym w712.S1.mem 0 24 8 == .retAddr &&
    loadSym w712.S1.mem 0 496 8 == .reg .rax && loadSym w712.S1.mem 0 488 8 == .reg .r14 &&
    loadSym w712.S1.mem 0 480 8 == .ptr 0 680 && loadSym w712.S1.mem 0 472 8 == .reg .rbx &&
    loadSym w712.S1.mem 0 464 8 == .ptr 0 712 && loadSym w712.S1.mem 0 456 8 == .ptr 0 696 &&
    loadSym w712.S1.mem 0 448 8 == .load 0 216 8 && loadSym w712.S1.mem 0 440 8 == .load 0 120 8 &&
    loadSym w712.S1.mem 0 432 8 == .load 0 128 8 && loadSym w712.S1.mem 0 424 8 == .ptr 0 224 &&
    loadSym w712.S1.mem 0 416 8 == .ptr 0 704 && loadSym w712.S1.mem 0 944 8 == .reg .rax &&
    loadSym w712.S1.mem 0 936 8 == .reg .rbp && writesWithin w712.S1 [(0, 24, 32), (0, 416, 504), (0, 936, 952)] &&
    w712.S1.regions == [1424]) = true := by
  decide +kernel

theorem w758_ok : (csOk w758.S0 && keeps w758.S0 [.rcx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w758.S0.reg .rax == some (.bin .add .W64 (.reg .r15) (.lit 18446744073709551568)) &&
w758.S0.reg .rdx == some (.bin .add .W64 (.reg .r15) (.bin .shl .W64 (.bin .add .W64 (.reg .rbp) (.bin .mul .W64 (.reg
      .rbp) (.lit 2))) (.lit 4))) && w758.S0.reg .rsp == some (.ptr 0 32) &&
    loadSym w758.S0.mem 0 952 8 == .reg .rbp && writesWithin w758.S0 [(0, 952, 960)] &&
    w758.S0.regions == [1424]) = true := by
  decide +kernel

theorem w764_ok : (csOk w764.S0 && keeps w764.S0 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w764.S0.reg .rax == some (.lit 0) && w764.S0.reg .rdi == some (.lit 128) &&
    w764.S0.reg .rsp == some (.ptr 0 24) && loadSym w764.S0.mem 0 24 8 == .retAddr &&
    loadSym w764.S0.mem 0 176 8 == .lit 0 && loadSym w764.S0.mem 0 168 8 == .lit 8 &&
    loadSym w764.S0.mem 0 160 8 == .lit 0 && loadSym w764.S0.mem 0 72 8 == .reg .r15 &&
    loadSym w764.S0.mem 0 56 8 == .reg .rdx &&
    writesWithin w764.S0 [(0, 24, 32), (0, 56, 64), (0, 72, 80), (0, 160, 184)] &&
    w764.S0.regions == [1424, 80, 32] &&
    keeps w764.S1 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w764.S1.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 48)) &&
    w764.S1.reg .rcx == some (.bin .add .W64 (.reg .rax) (.lit 48)) && w764.S1.reg .rsp == some (.ptr 0 32) &&
    w764.S1.reg .r13 == some (.bin .add .W64 (.lit 18446744073709551568) (.reg .r13)) && w764.S1.mem == [] &&
    w764.S1.regions == [1424, 80, 32] && keeps w764.S2 [.rbx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w764.S2.reg .rax == some (.load 1 72 8) && w764.S2.reg .rcx == some (.bin .add .W64 (.reg .rax) (.lit 48)) &&
    w764.S2.reg .rdx == some (.load 0 112 8) && w764.S2.reg .rdi == some (.ptr 0 936) &&
    w764.S2.reg .rsp == some (.ptr 0 24) &&
    w764.S2.reg .r13 == some (.bin .add .W64 (.lit 18446744073709551568) (.reg .r13)) &&
    loadSym w764.S2.mem 0 24 8 == .retAddr && loadSym w764.S2.mem 2 0 8 == .lit 18446744073709551615 &&
    loadSym w764.S2.mem 2 16 8 == .load 1 64 8 && loadSym w764.S2.mem 2 8 8 == .load 1 56 8 &&
    loadSym w764.S2.mem 2 24 8 == .load 1 72 8 && writesWithin w764.S2 [(0, 24, 32), (2, 0, 32)] &&
    w764.S2.regions == [1424, 80, 32]) = true := by
  decide +kernel

theorem w780_ok : (csOk w780.S0 && keeps w780.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w780.S0.reg .rdi == some (.ptr 0 288) && w780.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w780.S0.mem 0 24 8 == .retAddr && writesWithin w780.S0 [(0, 24, 32)] && w780.S0.regions == [1424] &&
    csOk w780.S1 && keeps w780.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w780.S1.reg .rdi == some (.load 0 320 8) && w780.S1.reg .rsp == some (.ptr 0 24) &&
    loadSym w780.S1.mem 0 24 8 == .retAddr && writesWithin w780.S1 [(0, 24, 32)] && w780.S1.regions == [1424] &&
    csOk w780.S2 && keeps w780.S2 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w780.S2.reg .rdi == some (.load 0 232 8) && w780.S2.reg .rsp == some (.ptr 0 24) &&
    loadSym w780.S2.mem 0 24 8 == .retAddr && writesWithin w780.S2 [(0, 24, 32)] &&
    w780.S2.regions == [1424]) = true := by
  decide +kernel

theorem w784_ok : (csOk w784.S0 && keeps w784.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w784.S0.reg .rdi == some (.ptr 0 288) && w784.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w784.S0.mem 0 24 8 == .retAddr && writesWithin w784.S0 [(0, 24, 32)] && w784.S0.regions == [1424] &&
    csOk w784.S1 && keeps w784.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w784.S1.reg .rdi == some (.load 0 320 8) && w784.S1.reg .rsp == some (.ptr 0 24) &&
    loadSym w784.S1.mem 0 24 8 == .retAddr && writesWithin w784.S1 [(0, 24, 32)] &&
    w784.S1.regions == [1424]) = true := by
  decide +kernel

theorem w794_ok : (csOk w794.S0 && keeps w794.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w794.S0.reg .rsp == some (.ptr 0 32) && w794.S0.mem == [] && w794.S0.regions == [1424] &&
    keeps w794.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w794.S1.reg .rdi == some (.load 0 752 8) && w794.S1.reg .rsp == some (.ptr 0 24) &&
    w794.S1.reg .r13 == some (.reg .rax) && loadSym w794.S1.mem 0 24 8 == .retAddr &&
    writesWithin w794.S1 [(0, 24, 32)] && w794.S1.regions == [1424]) = true := by
  decide +kernel

theorem w799_ok : (keeps w799.S0 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w799.S0.reg .rbx == some (.reg .rax) && w799.S0.reg .rdi == some (.load 0 776 8) &&
    w799.S0.reg .rsp == some (.ptr 0 24) && loadSym w799.S0.mem 0 24 8 == .retAddr &&
    writesWithin w799.S0 [(0, 24, 32)] && w799.S0.regions == [1424]) = true := by
  decide +kernel

theorem w802_ok : (keeps w802.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w802.S0.reg .rdi == some (.load 0 800 8) && w802.S0.reg .rsp == some (.ptr 0 24) &&
    w802.S0.reg .r14 == some (.reg .rax) && loadSym w802.S0.mem 0 24 8 == .retAddr &&
    writesWithin w802.S0 [(0, 24, 32)] && w802.S0.regions == [1424]) = true := by
  decide +kernel

theorem w805_ok : (keeps w805.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w805.S0.reg .rdi == some (.load 0 848 8) && w805.S0.reg .rbp == some (.reg .rax) &&
    w805.S0.reg .rsp == some (.ptr 0 24) && loadSym w805.S0.mem 0 24 8 == .retAddr &&
    writesWithin w805.S0 [(0, 24, 32)] && w805.S0.regions == [1424]) = true := by
  decide +kernel

theorem w808_ok : (csOk w808.S0 && keeps w808.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w808.S0.reg .rdi == some (.load 0 872 8) && w808.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w808.S0.mem 0 24 8 == .retAddr && loadSym w808.S0.mem 0 40 8 == .reg .rax &&
    writesWithin w808.S0 [(0, 24, 32), (0, 40, 48)] && w808.S0.regions == [1424]) = true := by
  decide +kernel

theorem w811_ok : (csOk w811.S0 && keeps w811.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w811.S0.reg .rdi == some (.load 0 896 8) && w811.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w811.S0.mem 0 24 8 == .retAddr && loadSym w811.S0.mem 0 48 8 == .reg .rax &&
    writesWithin w811.S0 [(0, 24, 32), (0, 48, 56)] && w811.S0.regions == [1424]) = true := by
  decide +kernel

theorem w814_ok : (csOk w814.S0 && keeps w814.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w814.S0.reg .rdi == some (.load 0 120 8) && w814.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w814.S0.mem 0 24 8 == .retAddr && loadSym w814.S0.mem 0 88 8 == .reg .rax &&
    writesWithin w814.S0 [(0, 24, 32), (0, 88, 96)] && w814.S0.regions == [1424]) = true := by
  decide +kernel

theorem w817_ok : (keeps w817.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w817.S0.reg .rdi == some (.lit 0) && w817.S0.reg .rsp == some (.ptr 0 24) && w817.S0.reg .r15 == some (.lit 0) &&
    loadSym w817.S0.mem 0 24 8 == .retAddr && loadSym w817.S0.mem 0 144 8 == .reg .rax &&
    writesWithin w817.S0 [(0, 24, 32), (0, 144, 152)] && w817.S0.regions == [1424]) = true := by
  decide +kernel

theorem w821_ok : (keeps w821.S0 [.rbx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w821.S0.reg .rax == some (.lit 8) && w821.S0.reg .rcx == some (.ptr 0 1176) &&
    w821.S0.reg .rdx == some (.lit 4) &&
    w821.S0.reg .rsi == some (.un .trunc .W32 (.label ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.4")) &&
    w821.S0.reg .rdi == some (.ptr 0 160) && w821.S0.reg .rbp == some (.ptr 0 160) &&
    w821.S0.reg .rsp == some (.ptr 0 24) && loadSym w821.S0.mem 0 24 8 == .retAddr &&
    loadSym w821.S0.mem 0 1192 8 == .lit 8 && loadSym w821.S0.mem 0 1184 8 == .reg .r13 &&
    loadSym w821.S0.mem 0 1176 8 == .lit 8 && loadSym w821.S0.mem 1 120 8 == .reg .r15 &&
    loadSym w821.S0.mem 1 112 8 == .reg .rax && loadSym w821.S0.mem 1 104 8 == .reg .r15 &&
    loadSym w821.S0.mem 1 96 8 == .load 0 144 8 && loadSym w821.S0.mem 1 88 8 == .reg .r15 &&
    loadSym w821.S0.mem 1 80 8 == .load 0 88 8 && loadSym w821.S0.mem 1 72 8 == .reg .r15 &&
    loadSym w821.S0.mem 1 64 8 == .load 0 48 8 && loadSym w821.S0.mem 1 56 8 == .reg .r15 &&
    loadSym w821.S0.mem 1 48 8 == .load 0 40 8 && loadSym w821.S0.mem 1 40 8 == .reg .r15 &&
    loadSym w821.S0.mem 1 32 8 == .reg .rbp && loadSym w821.S0.mem 1 24 8 == .reg .r15 &&
    loadSym w821.S0.mem 1 16 8 == .reg .r14 && loadSym w821.S0.mem 1 8 8 == .reg .r15 &&
    loadSym w821.S0.mem 1 0 8 == .reg .rbx && writesWithin w821.S0 [(0, 24, 32), (0, 1176, 1200), (1, 0, 128)] &&
    w821.S0.regions == [1424, 128]) = true := by
  decide +kernel

theorem w851_ok : (keeps w851.S0 [.rbx, .rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w851.S0.reg .rax == some (.load 0 216 8) &&
    w851.S0.reg .rsi == some (.bin .add .W64 (.load 0 216 8) (.lit 128)) && w851.S0.reg .rdi == some (.ptr 0 416) &&
    w851.S0.reg .rbp == some (.ptr 0 160) && w851.S0.reg .rsp == some (.ptr 0 24) &&
    w851.S0.reg .r13 == some (.ptr 0 416) && loadSym w851.S0.mem 0 24 8 == .retAddr &&
    writesWithin w851.S0 [(0, 24, 32)] && w851.S0.regions == [1424]) = true := by
  decide +kernel

theorem w856_ok : (keeps w856.S0 [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w856.S0.reg .rbx == some (.ptr 0 960) && w856.S0.reg .rsi == some (.ptr 0 416) &&
    w856.S0.reg .rdi == some (.ptr 0 960) && w856.S0.reg .rbp == some (.ptr 0 160) &&
    w856.S0.reg .rsp == some (.ptr 0 24) && w856.S0.reg .r13 == some (.ptr 0 416) &&
    loadSym w856.S0.mem 0 24 8 == .retAddr && writesWithin w856.S0 [(0, 24, 32)] &&
    w856.S0.regions == [1424]) = true := by
  decide +kernel

theorem w860_ok : (keeps w860.S0 [.rax, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w860.S0.reg .rbx == some (.ptr 0 960) && w860.S0.reg .rcx == some (.ptr 0 960) &&
    w860.S0.reg .rdx == some (.lit 7) &&
    w860.S0.reg .rsi == some (.un .trunc .W32 (.label ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.5")) &&
    w860.S0.reg .rdi == some (.ptr 0 160) && w860.S0.reg .rbp == some (.ptr 0 160) &&
    w860.S0.reg .rsp == some (.ptr 0 24) && w860.S0.reg .r13 == some (.ptr 0 416) &&
    loadSym w860.S0.mem 0 24 8 == .retAddr && writesWithin w860.S0 [(0, 24, 32)] &&
    w860.S0.regions == [1424]) = true := by
  decide +kernel

theorem w865_ok : (keeps w865.S0 [.rax, .rbx, .rcx, .rdx, .rdi, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w865.S0.reg .rsi == some (.load 1 720 8) && w865.S0.reg .rbp == some (.ptr 0 160) &&
    w865.S0.reg .rsp == some (.ptr 0 32) && w865.S0.reg .r13 == some (.ptr 0 416) &&
    w865.S0.reg .r15 == some (.bin .add .W64 (.lit 96) (.reg .r15)) && w865.S0.mem == [] &&
    w865.S0.regions == [1424, 728] && keeps w865.S1 [.rax, .rbx, .rcx, .rdx, .rdi, .r8, .r9, .r10, .r11, .r12] &&
    w865.S1.reg .rsi == some (.load 1 720 8) && w865.S1.reg .rbp == some (.ptr 0 160) &&
    w865.S1.reg .rsp == some (.ptr 0 32) && w865.S1.reg .r13 == some (.ptr 0 416) &&
    w865.S1.reg .r14 == some (.lit 0) && w865.S1.reg .r15 == some (.bin .add .W64 (.lit 96) (.reg .r15)) &&
    w865.S1.mem == [] && w865.S1.regions == [1424, 728] &&
    keeps w865.S2 [.rax, .rbx, .rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w865.S2.reg .rsi == some (.load 1 720 8) && w865.S2.reg .rdi == some (.ptr 0 416) &&
    w865.S2.reg .rbp == some (.ptr 0 160) && w865.S2.reg .rsp == some (.ptr 0 24) &&
    w865.S2.reg .r13 == some (.ptr 0 416) && loadSym w865.S2.mem 0 24 8 == .retAddr &&
    writesWithin w865.S2 [(0, 24, 32)] && w865.S2.regions == [1424, 728]) = true := by
  decide +kernel

theorem w871_ok : (keeps w871.S0 [.rax, .rbx, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w871.S0.reg .rcx == some (.ptr 0 416) && w871.S0.reg .rdx == some (.lit 13) &&
    w871.S0.reg .rsi == some (.un .trunc .W32 (.label ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.17")) &&
    w871.S0.reg .rdi == some (.ptr 0 160) && w871.S0.reg .rbp == some (.ptr 0 160) &&
    w871.S0.reg .rsp == some (.ptr 0 24) && w871.S0.reg .r13 == some (.ptr 0 416) &&
    loadSym w871.S0.mem 0 24 8 == .retAddr && writesWithin w871.S0 [(0, 24, 32)] &&
    w871.S0.regions == [1424]) = true := by
  decide +kernel

theorem w876_ok : (keeps w876.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12] &&
    w876.S0.reg .rbp == some (.ptr 0 160) && w876.S0.reg .rsp == some (.ptr 0 32) &&
    w876.S0.reg .r13 == some (.ptr 0 416) && w876.S0.reg .r14 == some (.load 1 720 8) &&
    w876.S0.reg .r15 == some (.bin .add .W64 (.lit 96) (.reg .r15)) && w876.S0.mem == [] &&
    w876.S0.regions == [1424, 728] &&
    keeps w876.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12] &&
    w876.S1.reg .rbp == some (.ptr 0 160) && w876.S1.reg .rsp == some (.ptr 0 32) &&
    w876.S1.reg .r13 == some (.ptr 0 416) && w876.S1.reg .r14 == some (.lit 0) &&
    w876.S1.reg .r15 == some (.bin .add .W64 (.lit 96) (.reg .r15)) && w876.S1.mem == [] &&
    w876.S1.regions == [1424, 728] &&
    keeps w876.S2 [.rax, .rbx, .rcx, .rdx, .rdi, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w876.S2.reg .rsi == some (.load 1 712 8) && w876.S2.reg .rbp == some (.ptr 0 160) &&
    w876.S2.reg .rsp == some (.ptr 0 32) && w876.S2.reg .r13 == some (.ptr 0 416) &&
    w876.S2.reg .r14 == some (.bin .shl .W64 (.load 1 720 8) (.lit 6)) && w876.S2.mem == [] &&
    w876.S2.regions == [1424, 728]) = true := by
  decide +kernel

theorem w881_ok : (keeps w881.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w881.S0.reg .rbx == some (.bin .add .W64 (.reg .rsi) (.lit 64)) && w881.S0.reg .rdi == some (.ptr 0 416) &&
    w881.S0.reg .rbp == some (.ptr 0 160) && w881.S0.reg .rsp == some (.ptr 0 24) &&
    w881.S0.reg .r13 == some (.ptr 0 416) && loadSym w881.S0.mem 0 24 8 == .retAddr &&
    writesWithin w881.S0 [(0, 24, 32)] && w881.S0.regions == [1424]) = true := by
  decide +kernel

theorem w885_ok : (keeps w885.S0 [.rax, .rbx, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w885.S0.reg .rcx == some (.ptr 0 416) && w885.S0.reg .rdx == some (.lit 6) &&
    w885.S0.reg .rsi == some (.un .trunc .W32 (.label ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.22")) &&
    w885.S0.reg .rdi == some (.ptr 0 160) && w885.S0.reg .rbp == some (.ptr 0 160) &&
    w885.S0.reg .rsp == some (.ptr 0 24) && w885.S0.reg .r13 == some (.ptr 0 416) &&
    loadSym w885.S0.mem 0 24 8 == .retAddr && writesWithin w885.S0 [(0, 24, 32)] &&
    w885.S0.regions == [1424]) = true := by
  decide +kernel

theorem w890_ok : (keeps w890.S0 [.rax, .rbx, .rcx, .rdx, .rdi, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w890.S0.reg .rsi == some (.reg .rbx) && w890.S0.reg .rbp == some (.ptr 0 160) &&
    w890.S0.reg .rsp == some (.ptr 0 32) && w890.S0.reg .r13 == some (.ptr 0 416) &&
    w890.S0.reg .r14 == some (.bin .add .W64 (.lit 18446744073709551552) (.reg .r14)) && w890.S0.mem == [] &&
    w890.S0.regions == [1424] && keeps w890.S1 [.rax, .rbx, .rcx, .rdx, .rdi, .r8, .r9, .r10, .r11, .r12] &&
    w890.S1.reg .rsi == some (.reg .rbx) && w890.S1.reg .rbp == some (.ptr 0 160) &&
    w890.S1.reg .rsp == some (.ptr 0 32) && w890.S1.reg .r13 == some (.ptr 0 416) &&
    w890.S1.reg .r14 == some (.bin .add .W64 (.lit 18446744073709551552) (.reg .r14)) &&
    w890.S1.reg .r15 == some (.bin .add .W64 (.lit 96) (.reg .r15)) && w890.S1.mem == [] &&
    w890.S1.regions == [1424] && keeps w890.S2 [.rax, .rbx, .rcx, .rdx, .rdi, .r8, .r9, .r10, .r11, .r12] &&
    w890.S2.reg .rsi == some (.reg .rbx) && w890.S2.reg .rbp == some (.ptr 0 160) &&
    w890.S2.reg .rsp == some (.ptr 0 32) && w890.S2.reg .r13 == some (.ptr 0 416) &&
    w890.S2.reg .r14 == some (.lit 0) && w890.S2.reg .r15 == some (.bin .add .W64 (.lit 96) (.reg .r15)) &&
    w890.S2.mem == [] && w890.S2.regions == [1424]) = true := by
  decide +kernel

theorem w900_ok : (keeps w900.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12] &&
    w900.S0.reg .rbp == some (.ptr 0 160) && w900.S0.reg .rsp == some (.ptr 0 32) &&
    w900.S0.reg .r13 == some (.ptr 0 416) && w900.S0.reg .r14 == some (.bin .add .W64 (.lit 96) (.reg .r14)) &&
    w900.S0.reg .r15 == some (.load 1 744 8) && w900.S0.mem == [] && w900.S0.regions == [1424, 752] &&
    keeps w900.S1 [.rbx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12] && w900.S1.reg .rax == some (.lit 2) &&
    w900.S1.reg .rcx == some (.ptr 0 496) && w900.S1.reg .rdi == some (.load 0 56 8) &&
    w900.S1.reg .rbp == some (.lit 0) && w900.S1.reg .rsp == some (.ptr 0 32) &&
    w900.S1.reg .r13 == some (.ptr 0 416) &&
w900.S1.reg .r14 == some (.bin .add .W64 (.load 0 72 8) (.bin .shl .W64 (.bin .add .W64 (.load 0 120 8) (.bin .mul
      .W64 (.load 0 120 8) (.lit 2))) (.lit 4))) && w900.S1.reg .r15 == some (.lit 0) &&
loadSym w900.S1.mem 0 144 8 == .bin .add .W64 (.load 0 72 8) (.bin .shl .W64 (.bin .add .W64 (.load 0 120 8) (.bin
      .mul .W64 (.load 0 120 8) (.lit 2))) (.lit 4)) && loadSym w900.S1.mem 0 520 8 == .lit 12 &&
    loadSym w900.S1.mem 0 512 8 == .label ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.7" &&
    loadSym w900.S1.mem 0 504 8 == .lit 9 &&
    loadSym w900.S1.mem 0 496 8 == .label ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.6" &&
    loadSym w900.S1.mem 0 488 8 == .lit 2 && loadSym w900.S1.mem 0 480 8 == .lit 0 &&
    loadSym w900.S1.mem 0 440 8 == .lit 2 && loadSym w900.S1.mem 0 424 8 == .ptr 0 928 &&
    loadSym w900.S1.mem 0 536 8 == .lit 0 && loadSym w900.S1.mem 0 528 8 == .lit 0 &&
    loadSym w900.S1.mem 0 472 8 == .lit 0 && loadSym w900.S1.mem 0 464 8 == .lit 0 &&
    loadSym w900.S1.mem 0 456 8 == .load 0 688 8 && loadSym w900.S1.mem 0 448 8 == .load 0 680 8 &&
    writesWithin w900.S1 [(0, 144, 152), (0, 424, 432), (0, 440, 544)] && w900.S1.regions == [1424, 752] &&
    keeps w900.S2 [.rax, .rbx, .rcx, .rdx, .rdi, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w900.S2.reg .rsi == some (.load 1 736 8) && w900.S2.reg .rbp == some (.ptr 0 160) &&
    w900.S2.reg .rsp == some (.ptr 0 32) && w900.S2.reg .r13 == some (.ptr 0 416) &&
    w900.S2.reg .r15 == some (.bin .shl .W64 (.load 1 744 8) (.lit 6)) && w900.S2.mem == [] &&
    w900.S2.regions == [1424, 752]) = true := by
  decide +kernel

theorem w906_ok : (keeps w906.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w906.S0.reg .rbx == some (.bin .add .W64 (.reg .rsi) (.lit 64)) && w906.S0.reg .rdi == some (.ptr 0 416) &&
    w906.S0.reg .rbp == some (.ptr 0 160) && w906.S0.reg .rsp == some (.ptr 0 24) &&
    w906.S0.reg .r13 == some (.ptr 0 416) && loadSym w906.S0.mem 0 24 8 == .retAddr &&
    writesWithin w906.S0 [(0, 24, 32)] && w906.S0.regions == [1424]) = true := by
  decide +kernel

theorem w910_ok : (keeps w910.S0 [.rax, .rbx, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w910.S0.reg .rcx == some (.ptr 0 416) && w910.S0.reg .rdx == some (.lit 10) &&
    w910.S0.reg .rsi == some (.un .trunc .W32 (.label ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.21")) &&
    w910.S0.reg .rdi == some (.ptr 0 160) && w910.S0.reg .rbp == some (.ptr 0 160) &&
    w910.S0.reg .rsp == some (.ptr 0 24) && w910.S0.reg .r13 == some (.ptr 0 416) &&
    loadSym w910.S0.mem 0 24 8 == .retAddr && writesWithin w910.S0 [(0, 24, 32)] &&
    w910.S0.regions == [1424]) = true := by
  decide +kernel

theorem w915_ok : (keeps w915.S0 [.rax, .rbx, .rcx, .rdx, .rdi, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w915.S0.reg .rsi == some (.reg .rbx) && w915.S0.reg .rbp == some (.ptr 0 160) &&
    w915.S0.reg .rsp == some (.ptr 0 32) && w915.S0.reg .r13 == some (.ptr 0 416) &&
    w915.S0.reg .r15 == some (.bin .add .W64 (.lit 18446744073709551552) (.reg .r15)) && w915.S0.mem == [] &&
    w915.S0.regions == [1424] && keeps w915.S1 [.rax, .rbx, .rcx, .rdx, .rdi, .r8, .r9, .r10, .r11, .r12] &&
    w915.S1.reg .rsi == some (.reg .rbx) && w915.S1.reg .rbp == some (.ptr 0 160) &&
    w915.S1.reg .rsp == some (.ptr 0 32) && w915.S1.reg .r13 == some (.ptr 0 416) &&
    w915.S1.reg .r14 == some (.bin .add .W64 (.lit 96) (.reg .r14)) &&
    w915.S1.reg .r15 == some (.bin .add .W64 (.lit 18446744073709551552) (.reg .r15)) && w915.S1.mem == [] &&
    w915.S1.regions == [1424] && keeps w915.S2 [.rbx, .rdx, .r8, .r9, .r10, .r11, .r12] &&
    w915.S2.reg .rax == some (.lit 2) && w915.S2.reg .rcx == some (.ptr 0 496) &&
    w915.S2.reg .rsi == some (.reg .rbx) && w915.S2.reg .rdi == some (.load 0 56 8) &&
    w915.S2.reg .rbp == some (.lit 0) && w915.S2.reg .rsp == some (.ptr 0 32) &&
    w915.S2.reg .r13 == some (.ptr 0 416) &&
w915.S2.reg .r14 == some (.bin .add .W64 (.load 0 72 8) (.bin .shl .W64 (.bin .add .W64 (.load 0 120 8) (.bin .mul
      .W64 (.load 0 120 8) (.lit 2))) (.lit 4))) && w915.S2.reg .r15 == some (.lit 0) &&
loadSym w915.S2.mem 0 144 8 == .bin .add .W64 (.load 0 72 8) (.bin .shl .W64 (.bin .add .W64 (.load 0 120 8) (.bin
      .mul .W64 (.load 0 120 8) (.lit 2))) (.lit 4)) && loadSym w915.S2.mem 0 520 8 == .lit 12 &&
    loadSym w915.S2.mem 0 512 8 == .label ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.7" &&
    loadSym w915.S2.mem 0 504 8 == .lit 9 &&
    loadSym w915.S2.mem 0 496 8 == .label ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.6" &&
    loadSym w915.S2.mem 0 488 8 == .lit 2 && loadSym w915.S2.mem 0 480 8 == .lit 0 &&
    loadSym w915.S2.mem 0 440 8 == .lit 2 && loadSym w915.S2.mem 0 424 8 == .ptr 0 928 &&
    loadSym w915.S2.mem 0 536 8 == .lit 0 && loadSym w915.S2.mem 0 528 8 == .lit 0 &&
    loadSym w915.S2.mem 0 472 8 == .lit 0 && loadSym w915.S2.mem 0 464 8 == .lit 0 &&
    loadSym w915.S2.mem 0 456 8 == .load 0 688 8 && loadSym w915.S2.mem 0 448 8 == .load 0 680 8 &&
    writesWithin w915.S2 [(0, 144, 152), (0, 424, 432), (0, 440, 544)] && w915.S2.regions == [1424]) = true := by
  decide +kernel

theorem w946_ok : (keeps w946.S0 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w946.S0.reg .rax == some (.reg .r15) && w946.S0.reg .rcx == some (.load 2 16 8) &&
    w946.S0.reg .rdx == some (.bin .add .W64 (.lit 800) (.bin .add .W64 (.ptr 0 32) (.reg .rbp))) &&
    w946.S0.reg .rsp == some (.ptr 0 32) && w946.S0.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) &&
    loadSym w946.S0.mem 0 480 8 == .bin .add .W64 (.reg .r15) (.lit 1) &&
    loadSym w946.S0.mem 0 432 8 == .bin .add .W64 (.reg .r15) (.lit 1) &&
    loadSym w946.S0.mem 0 416 8 == .bin .add .W64 (.lit 800) (.bin .add .W64 (.ptr 0 32) (.reg .rbp)) &&
    writesWithin w946.S0 [(0, 416, 424), (0, 432, 440), (0, 480, 488)] &&
    w946.S0.regions == [1424, 424, 24, 16, 16, 792] &&
    keeps w946.S1 [.rbx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w946.S1.reg .rax == some (.reg .r15) && w946.S1.reg .rcx == some (.load 2 16 8) &&
    w946.S1.reg .rdx == some (.bin .add .W64 (.lit 800) (.bin .add .W64 (.ptr 0 32) (.reg .rbp))) &&
    w946.S1.reg .rbp == some (.bin .add .W64 (.lit 96) (.reg .rbp)) && w946.S1.reg .rsp == some (.ptr 0 32) &&
    w946.S1.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) &&
    loadSym w946.S1.mem 0 480 8 == .bin .add .W64 (.reg .r15) (.lit 1) &&
    loadSym w946.S1.mem 0 432 8 == .bin .add .W64 (.reg .r15) (.lit 1) &&
    loadSym w946.S1.mem 0 416 8 == .bin .add .W64 (.lit 800) (.bin .add .W64 (.ptr 0 32) (.reg .rbp)) &&
    writesWithin w946.S1 [(0, 416, 424), (0, 432, 440), (0, 480, 488)] &&
    w946.S1.regions == [1424, 424, 24, 16, 16, 792] &&
    keeps w946.S2 [.rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w946.S2.reg .rax == some (.bin .shr .W64 (.load 0 96 8) (.lit 1)) && w946.S2.reg .rbx == some (.lit 0) &&
    w946.S2.reg .rcx == some (.load 0 896 8) &&
    w946.S2.reg .rdx == some (.bin .add .W64 (.lit 800) (.bin .add .W64 (.ptr 0 32) (.reg .rbp))) &&
    w946.S2.reg .rbp == some (.bin .add .W64 (.lit 96) (.reg .rbp)) && w946.S2.reg .rsp == some (.ptr 0 32) &&
    w946.S2.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) &&
    loadSym w946.S2.mem 0 264 8 == .bin .shr .W64 (.load 0 96 8) (.lit 1) &&
    loadSym w946.S2.mem 0 728 8 == .load 0 896 8 && loadSym w946.S2.mem 0 720 8 == .load 0 800 8 &&
    loadSym w946.S2.mem 0 480 8 == .bin .add .W64 (.reg .r15) (.lit 1) &&
    loadSym w946.S2.mem 0 432 8 == .bin .add .W64 (.reg .r15) (.lit 1) &&
    loadSym w946.S2.mem 0 416 8 == .bin .add .W64 (.lit 800) (.bin .add .W64 (.ptr 0 32) (.reg .rbp)) &&
    writesWithin w946.S2 [(0, 264, 272), (0, 416, 424), (0, 432, 440), (0, 480, 488), (0, 720, 736)] &&
    w946.S2.regions == [1424, 424, 24, 16, 16, 792] &&
    keeps w946.S3 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] && w946.S3.reg .rax == some (.load 5 784 8) &&
    w946.S3.reg .rcx == some (.bin .add .W64 (.load 5 784 8) (.bin .mul .W64 (.load 2 16 8) (.lit 8))) &&
    w946.S3.reg .rdx == some (.ptr 0 496) && w946.S3.reg .rsi == some (.load 4 0 8) &&
    w946.S3.reg .rsp == some (.ptr 0 32) && w946.S3.reg .r13 == some (.load 4 8 8) &&
    w946.S3.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) &&
    loadSym w946.S3.mem 0 40 8 == .bin .add .W64 (.load 5 784 8) (.bin .mul .W64 (.load 2 16 8) (.lit 8)) &&
    loadSym w946.S3.mem 0 480 8 == .bin .add .W64 (.reg .r15) (.lit 1) &&
    loadSym w946.S3.mem 0 432 8 == .bin .add .W64 (.reg .r15) (.lit 1) &&
    loadSym w946.S3.mem 0 416 8 == .bin .add .W64 (.lit 800) (.bin .add .W64 (.ptr 0 32) (.reg .rbp)) &&
    writesWithin w946.S3 [(0, 40, 48), (0, 416, 424), (0, 432, 440), (0, 480, 488)] &&
    w946.S3.regions == [1424, 424, 24, 16, 16, 792]) = true := by
  decide +kernel

theorem w967_ok : (keeps w967.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w967.S0.reg .rbp == some (.ptr 0 256) && w967.S0.reg .rsp == some (.ptr 0 32) &&
    w967.S0.reg .r14 == some (.reg .rdi) && w967.S0.mem == [] && w967.S0.regions == [1424] &&
    keeps w967.S1 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w967.S1.reg .rax == some (.bin .shr .W64 (.load 0 96 8) (.lit 1)) && w967.S1.reg .rbx == some (.lit 0) &&
    w967.S1.reg .rcx == some (.load 0 896 8) && w967.S1.reg .rbp == some (.ptr 0 256) &&
    w967.S1.reg .rsp == some (.ptr 0 32) && w967.S1.reg .r14 == some (.reg .rdi) &&
    loadSym w967.S1.mem 0 264 8 == .bin .shr .W64 (.load 0 96 8) (.lit 1) &&
    loadSym w967.S1.mem 0 728 8 == .load 0 896 8 && loadSym w967.S1.mem 0 720 8 == .load 0 800 8 &&
    writesWithin w967.S1 [(0, 264, 272), (0, 720, 736)] && w967.S1.regions == [1424] &&
    keeps w967.S2 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w967.S2.reg .rbx == some (.reg .r14) && w967.S2.reg .rcx == some (.bin .add .W64 (.reg .rax) (.lit 8)) &&
    w967.S2.reg .rbp == some (.ptr 0 160) && w967.S2.reg .rsp == some (.ptr 0 32) && w967.S2.mem == [] &&
    w967.S2.regions == [1424]) = true := by
  decide +kernel

theorem w972_ok : (keeps w972.S0 [.rax, .rbx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w972.S0.reg .rcx == some (.load 2 0 8) && w972.S0.reg .rdx == some (.reg .r13) &&
    w972.S0.reg .rdi == some (.ptr 0 160) && w972.S0.reg .rbp == some (.ptr 0 160) &&
    w972.S0.reg .rsp == some (.ptr 0 24) && w972.S0.reg .r14 == some (.bin .add .W64 (.reg .rbx) (.lit 48)) &&
    loadSym w972.S0.mem 0 24 8 == .retAddr && loadSym w972.S0.mem 0 48 8 == .reg .rsi &&
    loadSym w972.S0.mem 0 88 8 == .reg .rcx && writesWithin w972.S0 [(0, 24, 32), (0, 48, 56), (0, 88, 96)] &&
    w972.S0.regions == [1424, 8, 8] &&
    keeps w972.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w972.S1.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 48)) && w972.S1.reg .rbp == some (.ptr 0 256) &&
    w972.S1.reg .rsp == some (.ptr 0 32) && w972.S1.reg .r14 == some (.reg .rdi) && w972.S1.mem == [] &&
    w972.S1.regions == [1424, 8, 8] && keeps w972.S2 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w972.S2.reg .rax == some (.bin .shr .W64 (.load 0 96 8) (.lit 1)) && w972.S2.reg .rbx == some (.lit 0) &&
    w972.S2.reg .rcx == some (.load 0 896 8) && w972.S2.reg .rbp == some (.ptr 0 256) &&
    w972.S2.reg .rsp == some (.ptr 0 32) && w972.S2.reg .r14 == some (.reg .rdi) &&
    loadSym w972.S2.mem 0 264 8 == .bin .shr .W64 (.load 0 96 8) (.lit 1) &&
    loadSym w972.S2.mem 0 728 8 == .load 0 896 8 && loadSym w972.S2.mem 0 720 8 == .load 0 800 8 &&
    writesWithin w972.S2 [(0, 264, 272), (0, 720, 736)] && w972.S2.regions == [1424, 8, 8] &&
    keeps w972.S3 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w972.S3.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 48)) && w972.S3.reg .rbp == some (.ptr 0 160) &&
    w972.S3.reg .rsp == some (.ptr 0 32) && w972.S3.reg .r14 == some (.bin .add .W64 (.reg .rbx) (.lit 48)) &&
    w972.S3.mem == [] && w972.S3.regions == [1424, 8, 8]) = true := by
  decide +kernel

theorem w987_ok : (keeps w987.S0 [.rax, .rbx, .rcx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w987.S0.reg .rdx == some (.load 1 40 8) && w987.S0.reg .rsi == some (.load 1 32 8) &&
    w987.S0.reg .rdi == some (.ptr 0 160) && w987.S0.reg .rbp == some (.ptr 0 160) &&
    w987.S0.reg .rsp == some (.ptr 0 24) && loadSym w987.S0.mem 0 24 8 == .retAddr &&
    writesWithin w987.S0 [(0, 24, 32)] && w987.S0.regions == [1424, 48]) = true := by
  decide +kernel

theorem w991_ok : (keeps w991.S0 [.rbx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w991.S0.reg .rax == some (.load 0 88 8) && w991.S0.reg .rcx == some (.load 0 88 8) &&
    w991.S0.reg .rsi == some (.load 0 48 8) && w991.S0.reg .rdi == some (.load 0 56 8) &&
    w991.S0.reg .rbp == some (.ptr 0 160) && w991.S0.reg .rsp == some (.ptr 0 32) && w991.S0.mem == [] &&
    w991.S0.regions == [1424] && keeps w991.S1 [.rbx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w991.S1.reg .rax == some (.load 0 88 8) && w991.S1.reg .rcx == some (.load 0 88 8) &&
    w991.S1.reg .rsi == some (.load 0 48 8) && w991.S1.reg .rdi == some (.load 0 56 8) &&
    w991.S1.reg .rbp == some (.ptr 0 256) && w991.S1.reg .rsp == some (.ptr 0 32) && w991.S1.mem == [] &&
    w991.S1.regions == [1424] && keeps w991.S2 [.rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w991.S2.reg .rax == some (.bin .shr .W64 (.load 0 96 8) (.lit 1)) && w991.S2.reg .rbx == some (.lit 0) &&
    w991.S2.reg .rcx == some (.load 0 896 8) && w991.S2.reg .rsi == some (.load 0 48 8) &&
    w991.S2.reg .rdi == some (.load 0 56 8) && w991.S2.reg .rbp == some (.ptr 0 256) &&
    w991.S2.reg .rsp == some (.ptr 0 32) && loadSym w991.S2.mem 0 264 8 == .bin .shr .W64 (.load 0 96 8) (.lit 1) &&
    loadSym w991.S2.mem 0 728 8 == .load 0 896 8 && loadSym w991.S2.mem 0 720 8 == .load 0 800 8 &&
    writesWithin w991.S2 [(0, 264, 272), (0, 720, 736)] && w991.S2.regions == [1424]) = true := by
  decide +kernel

theorem w1012_ok : (csOk w1012.S0 && keeps w1012.S0 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w1012.S0.reg .rax == some (.load 0 72 8) && w1012.S0.reg .rcx == some (.load 0 144 8) &&
    w1012.S0.reg .rsp == some (.ptr 0 32) && w1012.S0.mem == [] && w1012.S0.regions == [1424]) = true := by
  decide +kernel

theorem w1015_ok : (csOk w1015.S0 && keeps w1015.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w1015.S0.reg .rdi == some (.ptr 0 936) && w1015.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w1015.S0.mem 0 24 8 == .retAddr && writesWithin w1015.S0 [(0, 24, 32)] &&
    w1015.S0.regions == [1424, 8] && csOk w1015.S1 && keeps w1015.S1 [.rcx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w1015.S1.reg .rax == some (.bin .add .W64 (.lit 48) (.reg .rax)) && w1015.S1.reg .rdx == some (.reg .rax) &&
    w1015.S1.reg .rsp == some (.ptr 0 32) && w1015.S1.mem == [] && w1015.S1.regions == [1424, 8] && csOk w1015.S2 &&
    keeps w1015.S2 [.rcx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w1015.S2.reg .rax == some (.bin .add .W64 (.lit 48) (.reg .rax)) && w1015.S2.reg .rdx == some (.reg .rax) &&
    w1015.S2.reg .rsp == some (.ptr 0 32) && loadSym w1015.S2.mem 0 72 8 == .bin .add .W64 (.lit 48) (.reg .rax) &&
    loadSym w1015.S2.mem 0 56 8 == .reg .rax && writesWithin w1015.S2 [(0, 56, 64), (0, 72, 80)] &&
    w1015.S2.regions == [1424, 8] &&
    keeps w1015.S3 [.rbx, .rcx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1015.S3.reg .rax == some (.bin .add .W64 (.lit 48) (.reg .rax)) && w1015.S3.reg .rdx == some (.reg .rax) &&
    w1015.S3.reg .rdi == some (.lit 32) && w1015.S3.reg .rsp == some (.ptr 0 24) &&
w1015.S3.reg .r15 == some (.bin .add .W64 (.load 0 344 8) (.bin .shl .W64 (.bin .add .W64 (.reg .rbx) (.bin .mul .W64
      (.reg .rbx) (.lit 2))) (.lit 4))) && loadSym w1015.S3.mem 0 24 8 == .retAddr &&
    loadSym w1015.S3.mem 0 72 8 == .bin .add .W64 (.lit 48) (.reg .rax) &&
    loadSym w1015.S3.mem 0 56 8 == .reg .rax && writesWithin w1015.S3 [(0, 24, 32), (0, 56, 64), (0, 72, 80)] &&
    w1015.S3.regions == [1424, 8]) = true := by
  decide +kernel

theorem w1032_ok : (csOk w1032.S0 && keeps w1032.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w1032.S0.reg .rsp == some (.ptr 0 32) && w1032.S0.mem == [] && w1032.S0.regions == [1424, 24] &&
    keeps w1032.S1 [.rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1032.S1.reg .rax == some (.bin .add .W64 (.reg .rbx) (.lit 1)) && w1032.S1.reg .rdi == some (.load 1 16 8) &&
    w1032.S1.reg .rsp == some (.ptr 0 24) && w1032.S1.reg .r14 == some (.reg .rax) &&
    loadSym w1032.S1.mem 0 24 8 == .retAddr && loadSym w1032.S1.mem 0 248 8 == .bin .add .W64 (.reg .rbx) (.lit 1) &&
    loadSym w1032.S1.mem 0 256 8 == .reg .rbx && writesWithin w1032.S1 [(0, 24, 32), (0, 248, 264)] &&
    w1032.S1.regions == [1424, 24]) = true := by
  decide +kernel

theorem w1040_ok : (keeps w1040.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1040.S0.reg .rdi == some (.load 1 40 8) && w1040.S0.reg .rsp == some (.ptr 0 24) &&
    w1040.S0.reg .r13 == some (.reg .rax) && loadSym w1040.S0.mem 0 24 8 == .retAddr &&
    loadSym w1040.S0.mem 0 88 8 == .reg .r15 && writesWithin w1040.S0 [(0, 24, 32), (0, 88, 96)] &&
    w1040.S0.regions == [1424, 48]) = true := by
  decide +kernel

theorem w1044_ok : (keeps w1044.S0 [.rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1044.S0.reg .rax == some (.lit 2) && w1044.S0.reg .rbx == some (.lit 0) &&
    w1044.S0.reg .rcx == some (.ptr 0 416) && w1044.S0.reg .rdx == some (.lit 10) &&
    w1044.S0.reg .rsi == some (.un .trunc .W32 (.label ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.13")) &&
    w1044.S0.reg .rdi == some (.ptr 0 160) && w1044.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w1044.S0.mem 0 24 8 == .retAddr && loadSym w1044.S0.mem 0 432 8 == .lit 2 &&
    loadSym w1044.S0.mem 0 424 8 == .reg .r14 && loadSym w1044.S0.mem 0 416 8 == .lit 2 &&
    loadSym w1044.S0.mem 1 24 8 == .lit 0 && loadSym w1044.S0.mem 1 16 8 == .reg .rax &&
    loadSym w1044.S0.mem 1 8 8 == .lit 0 && loadSym w1044.S0.mem 1 0 8 == .reg .r13 &&
    writesWithin w1044.S0 [(0, 24, 32), (0, 416, 440), (1, 0, 32)] && w1044.S0.regions == [1424, 32]) = true := by
  decide +kernel

theorem w1058_ok : (csOk w1058.S0 && keeps w1058.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w1058.S0.reg .rax == some (.lit 0) && w1058.S0.reg .rsp == some (.ptr 0 32) && w1058.S0.mem == [] &&
    w1058.S0.regions == [1424]) = true := by
  decide +kernel

theorem w1059_ok : (keeps w1059.S0 [.rax, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w1059.S0.reg .rbx
    == some (.load 2 16 8) && w1059.S0.reg .rcx == some (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit
    2))) && w1059.S0.reg .rdx == some (.bin .add .W64 (.load 1 688 8) (.load 2 16 8)) && w1059.S0.reg .rsp == some (.ptr
    0 32) && w1059.S0.reg .r14 == some (.load 1 688 8) && loadSym w1059.S0.mem 0 48 8 == .reg .rbx && writesWithin
    w1059.S0 [(0, 48, 56)] && w1059.S0.regions == [1424, 696, 24, 800, 88] && keeps w1059.S1 [.rax, .rsi, .rdi, .rbp,
    .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w1059.S1.reg .rbx == some (.load 2 16 8) && w1059.S1.reg .rcx == some
    (.bin .shl .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 5)) && w1059.S1.reg .rdx ==
    some (.bin .add .W64 (.load 1 688 8) (.load 2 16 8)) && w1059.S1.reg .rsp == some (.ptr 0 32) && w1059.S1.reg .r14
    == some (.load 1 688 8) && loadSym w1059.S1.mem 0 48 8 == .reg .rbx && writesWithin w1059.S1 [(0, 48, 56)] &&
    w1059.S1.regions == [1424, 696, 24, 800, 88] && keeps w1059.S2 [.rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15]
    && w1059.S2.reg .rax == some (.lit 1) && w1059.S2.reg .rbx == some (.bin .merge .W8 (.load 2 16 8) (.lit 1)) &&
    w1059.S2.reg .rcx == some (.bin .add .W64 (.lit 704) (.bin .add .W64 (.ptr 0 32) (.bin .shl .W64 (.bin .add .W64
    (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 5)))) && w1059.S2.reg .rdx == some (.bin .add .W64 (.load 1
    688 8) (.load 2 16 8)) && w1059.S2.reg .rbp == some (.load 4 80 8) && w1059.S2.reg .rsp == some (.ptr 0 32) &&
    w1059.S2.reg .r14 == some (.load 1 688 8) && loadSym w1059.S2.mem 1 688 8 == .bin .add .W64 (.load 1 688 8) (.load 2
    16 8) && loadSym w1059.S2.mem 0 48 8 == .reg .rbx && writesWithin w1059.S2 [(0, 48, 56), (1, 688, 696)] &&
    w1059.S2.regions == [1424, 696, 24, 800, 88] && keeps w1059.S3 [.rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r15]
    && w1059.S3.reg .rax == some (.lit 1) && w1059.S3.reg .rbx == some (.load 0 256 8) && w1059.S3.reg .rcx == some
    (.bin .add .W64 (.lit 704) (.bin .add .W64 (.ptr 0 32) (.bin .shl .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64
    (.reg .rax) (.lit 2))) (.lit 5)))) && w1059.S3.reg .rdx == some (.bin .add .W64 (.load 1 688 8) (.load 2 16 8)) &&
    w1059.S3.reg .rbp == some (.load 4 80 8) && w1059.S3.reg .rsp == some (.ptr 0 32) && w1059.S3.reg .r14 == some
    (.load 1 688 8) && loadSym w1059.S3.mem 1 688 8 == .bin .add .W64 (.load 1 688 8) (.load 2 16 8) && loadSym
    w1059.S3.mem 0 48 8 == .reg .rbx && writesWithin w1059.S3 [(0, 48, 56), (1, 688, 696)] && w1059.S3.regions == [1424,
    696, 24, 800, 88] && keeps w1059.S4 [.r8, .r9, .r10, .r11, .r12] && w1059.S4.reg .rax == some (.load 0 104 8) &&
    w1059.S4.reg .rbx == some (.load 0 256 8) && w1059.S4.reg .rcx == some (.bin .add .W64 (.lit 704) (.bin .add .W64
    (.ptr 0 32) (.bin .shl .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 5)))) &&
    w1059.S4.reg .rdx == some (.bin .add .W64 (.load 1 688 8) (.load 2 16 8)) && w1059.S4.reg .rdi == some (.ptr 0 416)
    && w1059.S4.reg .rbp == some (.load 4 80 8) && w1059.S4.reg .rsp == some (.ptr 0 24) && w1059.S4.reg .r13 == some
    (.bin .add .W64 (.load 0 256 8) (.load 0 256 8)) && w1059.S4.reg .r14 == some (.ptr 0 416) && w1059.S4.reg .r15 ==
    some (.bin .add .W64 (.bin .add .W64 (.load 0 256 8) (.load 0 256 8)) (.bin .mul .W64 (.bin .add .W64 (.load 0 256
    8) (.load 0 256 8)) (.lit 4))) && loadSym w1059.S4.mem 0 24 8 == .retAddr && loadSym w1059.S4.mem 1 688 8 == .bin
    .add .W64 (.load 1 688 8) (.load 2 16 8) && loadSym w1059.S4.mem 0 48 8 == .reg .rbx && writesWithin w1059.S4 [(0,
    24, 32), (0, 48, 56), (1, 688, 696)] && w1059.S4.regions == [1424, 696, 24, 800, 88] && keeps w1059.S5 [.r8, .r9,
    .r10, .r11, .r12] && w1059.S5.reg .rax == some (.bin .add .W64 (.load 4 80 8) (.bin .mul .W64 (.load 1 688 8) (.lit
    8)))) = true := by
  decide +kernel

theorem w1059_ok_2 : (w1059.S5.reg .rbx == some (.load 2 16 8) && w1059.S5.reg .rcx == some (.bin .add .W64 (.lit 704)
    (.bin .add .W64 (.ptr 0 32) (.bin .shl .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit
    5)))) && w1059.S5.reg .rdx == some (.bin .add .W64 (.load 1 688 8) (.load 2 16 8)) && w1059.S5.reg .rsi == some
    (.load 2 16 8) && w1059.S5.reg .rdi == some (.ptr 0 416) && w1059.S5.reg .rbp == some (.load 4 80 8) && w1059.S5.reg
    .rsp == some (.ptr 0 24) && w1059.S5.reg .r13 == some (.load 2 16 8) && w1059.S5.reg .r14 == some (.load 1 688 8) &&
    w1059.S5.reg .r15 == some (.ptr 0 416) && loadSym w1059.S5.mem 0 24 8 == .retAddr && loadSym w1059.S5.mem 0 40 8 ==
    .bin .add .W64 (.load 4 80 8) (.bin .mul .W64 (.load 1 688 8) (.lit 8)) && loadSym w1059.S5.mem 1 688 8 == .bin .add
    .W64 (.load 1 688 8) (.load 2 16 8) && loadSym w1059.S5.mem 0 48 8 == .reg .rbx && writesWithin w1059.S5 [(0, 24,
    32), (0, 40, 56), (1, 688, 696)] && w1059.S5.regions == [1424, 696, 24, 800, 88]) = true := by
  decide +kernel

theorem w1085_ok : (keeps w1085.S0 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1085.S0.reg .rcx == some (.ptr 0 416) && w1085.S0.reg .rdx == some (.lit 13) &&
    w1085.S0.reg .rsi == some (.un .trunc .W32 (.label ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.17")) &&
    w1085.S0.reg .rdi == some (.ptr 0 160) && w1085.S0.reg .rsp == some (.ptr 0 24) &&
    w1085.S0.reg .r15 == some (.ptr 0 416) && loadSym w1085.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1085.S0 [(0, 24, 32)] && w1085.S0.regions == [1424]) = true := by
  decide +kernel

theorem w1090_ok : (keeps w1090.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
w1090.S0.reg .rax == some (.bin .add .W64 (.reg .rbp) (.bin .add .W64 (.bin .mul .W64 (.reg .r14) (.lit 8)) (.lit 8)))
      && w1090.S0.reg .rsp == some (.ptr 0 32) && w1090.S0.reg .r15 == some (.ptr 0 416) && w1090.S0.mem == [] &&
    w1090.S0.regions == [1424]) = true := by
  decide +kernel

theorem w1092_ok : (keeps w1092.S0 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
w1092.S0.reg .rcx == some (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.reg .r13) (.lit 2)) (.lit 1) (.lit 0))) &&
    w1092.S0.reg .rdx == some (.lit 10) &&
    w1092.S0.reg .rsi == some (.un .trunc .W32 (.label ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.18")) &&
    w1092.S0.reg .rdi == some (.ptr 0 160) && w1092.S0.reg .rsp == some (.ptr 0 24) &&
    w1092.S0.reg .r15 == some (.reg .r13) && loadSym w1092.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1092.S0 [(0, 24, 32)] && w1092.S0.regions == [1424, 16] &&
    keeps w1092.S1 [.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w1092.S1.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 8)) && w1092.S1.reg .rdx == some (.load 1 0 8) &&
    w1092.S1.reg .rsp == some (.ptr 0 32) &&
    w1092.S1.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 18446744073709551615)) &&
    w1092.S1.reg .r15 == some (.reg .r13) && w1092.S1.mem == [] && w1092.S1.regions == [1424, 16] &&
    keeps w1092.S2 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w1092.S2.reg .rax == some (.bin .add .W64 (.reg .rax) (.lit 8)) &&
w1092.S2.reg .rcx == some (.bin .merge .W8 (.lit 0) (.ite (.cmp .ult .W64 (.reg .r13) (.lit 2)) (.lit 1) (.lit 0))) &&
    w1092.S2.reg .rdx == some (.lit 10) &&
    w1092.S2.reg .rsi == some (.un .trunc .W32 (.label ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.18")) &&
    w1092.S2.reg .rdi == some (.ptr 0 160) && w1092.S2.reg .rsp == some (.ptr 0 24) &&
    w1092.S2.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 18446744073709551615)) &&
    w1092.S2.reg .r15 == some (.reg .r13) && loadSym w1092.S2.mem 0 24 8 == .retAddr &&
    writesWithin w1092.S2 [(0, 24, 32)] && w1092.S2.regions == [1424, 16]) = true := by
  decide +kernel

theorem w1109_ok : (keeps w1109.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1109.S0.reg .rbx == some (.bin .shl .W64 (.reg .rbx) (.lit 3)) && w1109.S0.reg .rbp == some (.lit 0) &&
    w1109.S0.reg .rsp == some (.ptr 0 32) && w1109.S0.reg .r13 == some (.lit 0) && w1109.S0.mem == [] &&
    w1109.S0.regions == [1424]) = true := by
  decide +kernel

theorem w1112_ok : (keeps w1112.S0 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1112.S0.reg .rax == some (.load 0 40 8) && w1112.S0.reg .rcx == some (.load 1 0 8) &&
    w1112.S0.reg .rdx == some (.lit 17) &&
    w1112.S0.reg .rsi == some (.un .trunc .W32 (.label ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.19")) &&
    w1112.S0.reg .rdi == some (.ptr 0 160) && w1112.S0.reg .rsp == some (.ptr 0 24) &&
    w1112.S0.reg .r14 == some (.load 1 0 8) && loadSym w1112.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1112.S0 [(0, 24, 32)] && w1112.S0.regions == [1424, 8] &&
    keeps w1112.S1 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1112.S1.reg .rax == some (.load 0 40 8) &&
    w1112.S1.reg .rcx == some (.bin .sub .W64 (.load 1 0 8) (.reg .r13)) && w1112.S1.reg .rdx == some (.lit 15) &&
    w1112.S1.reg .rsi == some (.un .trunc .W32 (.label ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.20")) &&
    w1112.S1.reg .rdi == some (.ptr 0 160) && w1112.S1.reg .rsp == some (.ptr 0 24) &&
    w1112.S1.reg .r14 == some (.load 1 0 8) && loadSym w1112.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1112.S1 [(0, 24, 32)] && w1112.S1.regions == [1424, 8]) = true := by
  decide +kernel

theorem w1123_ok : (keeps w1123.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w1123.S0.reg .rbp == some (.bin .add .W64 (.lit 8) (.reg .rbp)) && w1123.S0.reg .rsp == some (.ptr 0 32) &&
    w1123.S0.reg .r13 == some (.bin .add .W64 (.reg .r14) (.lit 1)) &&
    w1123.S0.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) && w1123.S0.mem == [] &&
    w1123.S0.regions == [1424] && keeps w1123.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w1123.S1.reg .rax == some (.lit 1) && w1123.S1.reg .rbx == some (.bin .merge .W8 (.reg .rbx) (.lit 1)) &&
    w1123.S1.reg .rbp == some (.bin .add .W64 (.lit 8) (.reg .rbp)) && w1123.S1.reg .rsp == some (.ptr 0 32) &&
    w1123.S1.reg .r13 == some (.bin .add .W64 (.reg .r14) (.lit 1)) &&
    w1123.S1.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) && w1123.S1.mem == [] &&
    w1123.S1.regions == [1424] && keeps w1123.S2 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w1123.S2.reg .rax == some (.lit 1) && w1123.S2.reg .rbx == some (.load 0 256 8) &&
    w1123.S2.reg .rbp == some (.bin .add .W64 (.lit 8) (.reg .rbp)) && w1123.S2.reg .rsp == some (.ptr 0 32) &&
    w1123.S2.reg .r13 == some (.bin .add .W64 (.reg .r14) (.lit 1)) &&
    w1123.S2.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) && w1123.S2.mem == [] &&
    w1123.S2.regions == [1424] && keeps w1123.S3 [.rcx, .rdx, .r8, .r9, .r10, .r11, .r12] &&
    w1123.S3.reg .rax == some (.load 0 104 8) && w1123.S3.reg .rbx == some (.load 0 256 8) &&
    w1123.S3.reg .rdi == some (.ptr 0 416) && w1123.S3.reg .rbp == some (.bin .add .W64 (.lit 8) (.reg .rbp)) &&
    w1123.S3.reg .rsp == some (.ptr 0 24) &&
    w1123.S3.reg .r13 == some (.bin .add .W64 (.load 0 256 8) (.load 0 256 8)) &&
    w1123.S3.reg .r14 == some (.ptr 0 416) &&
w1123.S3.reg .r15 == some (.bin .add .W64 (.bin .add .W64 (.load 0 256 8) (.load 0 256 8)) (.bin .mul .W64 (.bin .add
      .W64 (.load 0 256 8) (.load 0 256 8)) (.lit 4))) && loadSym w1123.S3.mem 0 24 8 == .retAddr &&
    writesWithin w1123.S3 [(0, 24, 32)] && w1123.S3.regions == [1424]) = true := by
  decide +kernel

theorem w1132_ok : (
    keeps w1132.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1132.S0.reg .rbp == some (.bin .add .W64 (.lit 8) (.reg .rbp)) && w1132.S0.reg .rsp == some (.ptr 0 32) &&
    w1132.S0.mem == [] && w1132.S0.regions == [1424] &&
    keeps w1132.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1132.S1.reg .rax == some (.lit 1) && w1132.S1.reg .rbx == some (.bin .merge .W8 (.reg .rbx) (.lit 1)) &&
    w1132.S1.reg .rbp == some (.bin .add .W64 (.lit 8) (.reg .rbp)) && w1132.S1.reg .rsp == some (.ptr 0 32) &&
    w1132.S1.mem == [] && w1132.S1.regions == [1424] &&
    keeps w1132.S2 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1132.S2.reg .rax == some (.lit 1) && w1132.S2.reg .rbx == some (.load 0 256 8) &&
    w1132.S2.reg .rbp == some (.bin .add .W64 (.lit 8) (.reg .rbp)) && w1132.S2.reg .rsp == some (.ptr 0 32) &&
    w1132.S2.mem == [] && w1132.S2.regions == [1424] && keeps w1132.S3 [.rcx, .rdx, .r8, .r9, .r10, .r11, .r12] &&
    w1132.S3.reg .rax == some (.load 0 104 8) && w1132.S3.reg .rbx == some (.load 0 256 8) &&
    w1132.S3.reg .rdi == some (.ptr 0 416) && w1132.S3.reg .rbp == some (.bin .add .W64 (.lit 8) (.reg .rbp)) &&
    w1132.S3.reg .rsp == some (.ptr 0 24) &&
    w1132.S3.reg .r13 == some (.bin .add .W64 (.load 0 256 8) (.load 0 256 8)) &&
    w1132.S3.reg .r14 == some (.ptr 0 416) &&
w1132.S3.reg .r15 == some (.bin .add .W64 (.bin .add .W64 (.load 0 256 8) (.load 0 256 8)) (.bin .mul .W64 (.bin .add
      .W64 (.load 0 256 8) (.load 0 256 8)) (.lit 4))) && loadSym w1132.S3.mem 0 24 8 == .retAddr &&
    writesWithin w1132.S3 [(0, 24, 32)] && w1132.S3.regions == [1424]) = true := by
  decide +kernel

theorem w1153_ok : (keeps w1153.S0 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1153.S0.reg .rcx == some (.ptr 0 416) && w1153.S0.reg .rdx == some (.lit 11) &&
    w1153.S0.reg .rsi == some (.un .trunc .W32 (.label ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.14")) &&
    w1153.S0.reg .rdi == some (.ptr 0 160) && w1153.S0.reg .rsp == some (.ptr 0 24) &&
    w1153.S0.reg .r14 == some (.ptr 0 416) && loadSym w1153.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1153.S0 [(0, 24, 32)] && w1153.S0.regions == [1424]) = true := by
  decide +kernel

theorem w1158_ok : (
    keeps w1158.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1158.S0.reg .rsp == some (.ptr 0 32) && w1158.S0.reg .r14 == some (.ptr 0 416) && w1158.S0.mem == [] &&
    w1158.S0.regions == [1424] && keeps w1158.S1 [.rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
w1158.S1.reg .rax == some (.bin .shl .W64 (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbx) (.lit 4))) (.lit 5))
      && w1158.S1.reg .rbx == some (.ptr 0 960) && w1158.S1.reg .rcx == some (.load 0 128 8) &&
w1158.S1.reg .rsi == some (.bin .add .W64 (.lit 48) (.bin .add .W64 (.load 0 128 8) (.bin .shl .W64 (.bin .add .W64
      (.reg .rbx) (.bin .mul .W64 (.reg .rbx) (.lit 4))) (.lit 5)))) && w1158.S1.reg .rdi == some (.ptr 0 960) &&
    w1158.S1.reg .rsp == some (.ptr 0 24) && w1158.S1.reg .r14 == some (.ptr 0 416) &&
    loadSym w1158.S1.mem 0 24 8 == .retAddr && writesWithin w1158.S1 [(0, 24, 32)] &&
    w1158.S1.regions == [1424]) = true := by
  decide +kernel

theorem w1168_ok : (keeps w1168.S0 [.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1168.S0.reg .rbx == some (.ptr 0 960) && w1168.S0.reg .rsi == some (.ptr 0 960) &&
    w1168.S0.reg .rdi == some (.ptr 0 416) && w1168.S0.reg .rsp == some (.ptr 0 24) &&
    w1168.S0.reg .r14 == some (.ptr 0 416) && loadSym w1168.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1168.S0 [(0, 24, 32)] && w1168.S0.regions == [1424]) = true := by
  decide +kernel

theorem w1171_ok : (keeps w1171.S0 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1171.S0.reg .rbx == some (.ptr 0 960) && w1171.S0.reg .rdi == some (.lit 32) &&
    w1171.S0.reg .rsp == some (.ptr 0 24) && w1171.S0.reg .r14 == some (.ptr 0 416) &&
    loadSym w1171.S0.mem 0 24 8 == .retAddr && writesWithin w1171.S0 [(0, 24, 32)] &&
    w1171.S0.regions == [1424]) = true := by
  decide +kernel

theorem w1173_ok : (keeps w1173.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1173.S0.reg .rbx == some (.ptr 0 960) && w1173.S0.reg .rsp == some (.ptr 0 32) &&
    w1173.S0.reg .r14 == some (.ptr 0 416) && w1173.S0.mem == [] && w1173.S0.regions == [1424, 32] &&
    keeps w1173.S1 [.rax, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w1173.S1.reg .rbx == some (.ptr 0 160) &&
    w1173.S1.reg .rcx == some (.ptr 0 368) && w1173.S1.reg .rdx == some (.lit 8) &&
    w1173.S1.reg .rsi == some (.un .trunc .W32 (.label ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.15")) &&
    w1173.S1.reg .rdi == some (.ptr 0 160) && w1173.S1.reg .rsp == some (.ptr 0 24) &&
    w1173.S1.reg .r14 == some (.ptr 0 416) && loadSym w1173.S1.mem 0 24 8 == .retAddr &&
    loadSym w1173.S1.mem 0 384 8 == .lit 2 && loadSym w1173.S1.mem 1 24 8 == .load 0 440 8 &&
    loadSym w1173.S1.mem 1 16 8 == .load 0 432 8 && loadSym w1173.S1.mem 1 8 8 == .load 0 424 8 &&
    loadSym w1173.S1.mem 1 0 8 == .load 0 416 8 && loadSym w1173.S1.mem 0 376 8 == .reg .rax &&
    loadSym w1173.S1.mem 0 368 8 == .lit 2 && writesWithin w1173.S1 [(0, 24, 32), (0, 368, 392), (1, 0, 32)] &&
    w1173.S1.regions == [1424, 32]) = true := by
  decide +kernel

theorem w1188_ok : (keeps w1188.S0 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1188.S0.reg .rbx == some (.ptr 0 160) && w1188.S0.reg .rdx == some (.load 1 40 8) &&
    w1188.S0.reg .rsi == some (.load 1 32 8) && w1188.S0.reg .rdi == some (.ptr 0 160) &&
    w1188.S0.reg .rsp == some (.ptr 0 24) && w1188.S0.reg .r14 == some (.load 0 56 8) &&
    loadSym w1188.S0.mem 0 24 8 == .retAddr && writesWithin w1188.S0 [(0, 24, 32)] &&
    w1188.S0.regions == [1424, 48]) = true := by
  decide +kernel

theorem w1193_ok : (keeps w1193.S0 [.rax, .rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1193.S0.reg .rbx == some (.ptr 0 160) && w1193.S0.reg .rcx == some (.load 1 8 8) &&
    w1193.S0.reg .rdx == some (.load 0 272 8) && w1193.S0.reg .rsi == some (.load 0 280 8) &&
    w1193.S0.reg .rdi == some (.ptr 0 544) && w1193.S0.reg .rsp == some (.ptr 0 24) &&
    w1193.S0.reg .r8 == some (.load 1 16 8) && loadSym w1193.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1193.S0 [(0, 24, 32)] && w1193.S0.regions == [1424, 24]) = true := by
  decide +kernel

theorem w1199_ok : (keeps w1199.S0 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w1199.S0.reg .rax == some (.bin .sub .W64 (.load 0 200 8) (.bin .mul .W64 (.reg .r13) (.load 0 560 8))) &&
    w1199.S0.reg .rbx == some (.ptr 0 160) && w1199.S0.reg .rsp == some (.ptr 0 32) &&
    w1199.S0.reg .r13 == some (.bin .mul .W64 (.reg .r13) (.load 0 560 8)) &&
    w1199.S0.reg .r14 == some (.load 0 560 8) && w1199.S0.mem == [] && w1199.S0.regions == [1424] &&
    keeps w1199.S1 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w1199.S1.reg .rax == some (.bin .sub .W64 (.load 0 200 8) (.bin .mul .W64 (.reg .r13) (.load 0 560 8))) &&
    w1199.S1.reg .rbx == some (.ptr 0 160) && w1199.S1.reg .rsp == some (.ptr 0 32) &&
    w1199.S1.reg .r13 == some (.bin .mul .W64 (.reg .r13) (.load 0 560 8)) &&
    w1199.S1.reg .r14 == some (.load 0 560 8) && w1199.S1.mem == [] && w1199.S1.regions == [1424] &&
    keeps w1199.S2 [.rcx, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w1199.S2.reg .rax == some (.bin .sub .W64 (.load 0 200 8) (.bin .mul .W64 (.reg .r13) (.load 0 560 8))) &&
    w1199.S2.reg .rbx == some (.ptr 0 160) && w1199.S2.reg .rdx == some (.bin .shl .W64 (.load 0 560 8) (.lit 4)) &&
    w1199.S2.reg .rsi == some (.load 0 552 8) &&
w1199.S2.reg .rdi == some (.bin .add .W64 (.load 0 320 8) (.bin .shl .W64 (.bin .mul .W64 (.reg .r13) (.load 0 560 8))
      (.lit 4))) && w1199.S2.reg .rbp == some (.load 0 552 8) && w1199.S2.reg .rsp == some (.ptr 0 24) &&
w1199.S2.reg .r13 == some (.bin .add .W64 (.load 0 320 8) (.bin .shl .W64 (.bin .mul .W64 (.reg .r13) (.load 0 560 8))
      (.lit 4))) && w1199.S2.reg .r14 == some (.load 0 560 8) && loadSym w1199.S2.mem 0 24 8 == .retAddr &&
    writesWithin w1199.S2 [(0, 24, 32)] && w1199.S2.regions == [1424]) = true := by
  decide +kernel

theorem w1214_ok : (keeps w1214.S0 [.rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w1214.S0.reg .rax == some (.load 1 16 8) && w1214.S0.reg .rbx == some (.ptr 0 160) &&
    w1214.S0.reg .rcx == some (.reg .r14) && w1214.S0.reg .rdx == some (.reg .rbp) &&
    w1214.S0.reg .rsi == some (.ptr 0 368) && w1214.S0.reg .rdi == some (.ptr 0 416) &&
    w1214.S0.reg .rsp == some (.ptr 0 24) && w1214.S0.reg .r13 == some (.lit 0) &&
    loadSym w1214.S0.mem 0 24 8 == .retAddr && loadSym w1214.S0.mem 1 16 8 == .lit 0 &&
    loadSym w1214.S0.mem 1 8 8 == .lit 8 && loadSym w1214.S0.mem 1 0 8 == .lit 0 &&
    loadSym w1214.S0.mem 0 376 8 == .load 1 8 8 && loadSym w1214.S0.mem 0 368 8 == .load 1 0 8 &&
    loadSym w1214.S0.mem 0 384 8 == .load 1 16 8 && writesWithin w1214.S0 [(0, 24, 32), (0, 368, 392), (1, 0, 24)] &&
    w1214.S0.regions == [1424, 24]) = true := by
  decide +kernel

theorem w1228_ok : (keeps w1228.S0 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1228.S0.reg .rax == some (.load 0 448 8) && w1228.S0.reg .rbx == some (.load 0 248 8) &&
    w1228.S0.reg .rsp == some (.ptr 0 32) && loadSym w1228.S0.mem 1 24 8 == .load 0 440 8 &&
    loadSym w1228.S0.mem 1 16 8 == .load 0 432 8 && loadSym w1228.S0.mem 1 8 8 == .load 0 424 8 &&
    loadSym w1228.S0.mem 1 0 8 == .load 0 416 8 && loadSym w1228.S0.mem 1 32 8 == .load 0 448 8 &&
    writesWithin w1228.S0 [(1, 0, 40)] && w1228.S0.regions == [1424, 40] &&
    keeps w1228.S1 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1228.S1.reg .rax == some (.load 0 448 8) &&
    w1228.S1.reg .rbx == some (.bin .add .W64 (.load 0 104 8) (.bin .mul .W64 (.reg .r15) (.lit 8))) &&
    w1228.S1.reg .rdi == some (.reg .rbp) && w1228.S1.reg .rsp == some (.ptr 0 24) &&
    loadSym w1228.S1.mem 0 24 8 == .retAddr && loadSym w1228.S1.mem 1 24 8 == .load 0 440 8 &&
    loadSym w1228.S1.mem 1 16 8 == .load 0 432 8 && loadSym w1228.S1.mem 1 8 8 == .load 0 424 8 &&
    loadSym w1228.S1.mem 1 0 8 == .load 0 416 8 && loadSym w1228.S1.mem 1 32 8 == .load 0 448 8 &&
    writesWithin w1228.S1 [(0, 24, 32), (1, 0, 40)] && w1228.S1.regions == [1424, 40] &&
    keeps w1228.S2 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1228.S2.reg .rax == some (.load 0 104 8) &&
    w1228.S2.reg .rbx == some (.bin .add .W64 (.load 0 104 8) (.bin .mul .W64 (.reg .r15) (.lit 8))) &&
    w1228.S2.reg .rdi == some (.load 1 8 8) && w1228.S2.reg .rsp == some (.ptr 0 24) &&
    loadSym w1228.S2.mem 0 24 8 == .retAddr && writesWithin w1228.S2 [(0, 24, 32)] &&
    w1228.S2.regions == [1424, 40]) = true := by
  decide +kernel

theorem w1234_ok : (keeps w1234.S0 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1234.S0.reg .rax == some (.load 0 448 8) && w1234.S0.reg .rbx == some (.load 0 248 8) &&
    w1234.S0.reg .rsp == some (.ptr 0 32) && loadSym w1234.S0.mem 1 24 8 == .load 0 440 8 &&
    loadSym w1234.S0.mem 1 16 8 == .load 0 432 8 && loadSym w1234.S0.mem 1 8 8 == .load 0 424 8 &&
    loadSym w1234.S0.mem 1 0 8 == .load 0 416 8 && loadSym w1234.S0.mem 1 32 8 == .load 0 448 8 &&
    writesWithin w1234.S0 [(1, 0, 40)] && w1234.S0.regions == [1424, 40] && csOk w1234.S1 &&
    keeps w1234.S1 [.rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1234.S1.reg .rax == some (.load 0 448 8) &&
    w1234.S1.reg .rdi == some (.reg .rbp) && w1234.S1.reg .rsp == some (.ptr 0 24) &&
    loadSym w1234.S1.mem 0 24 8 == .retAddr && loadSym w1234.S1.mem 1 24 8 == .load 0 440 8 &&
    loadSym w1234.S1.mem 1 16 8 == .load 0 432 8 && loadSym w1234.S1.mem 1 8 8 == .load 0 424 8 &&
    loadSym w1234.S1.mem 1 0 8 == .load 0 416 8 && loadSym w1234.S1.mem 1 32 8 == .load 0 448 8 &&
    writesWithin w1234.S1 [(0, 24, 32), (1, 0, 40)] && w1234.S1.regions == [1424, 40]) = true := by
  decide +kernel

theorem w1244_ok : (
    keeps w1244.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1244.S0.reg .rbx == some (.load 0 248 8) && w1244.S0.reg .rsp == some (.ptr 0 32) && w1244.S0.mem == [] &&
    w1244.S0.regions == [1424]) = true := by
  decide +kernel

theorem w1251_ok : (csOk w1251.S0 && keeps w1251.S0 [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11] &&
    w1251.S0.reg .rsi == some (.load 0 672 8) && w1251.S0.reg .rdi == some (.ptr 0 416) &&
    w1251.S0.reg .rsp == some (.ptr 0 24) && loadSym w1251.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1251.S0 [(0, 24, 32)] && w1251.S0.regions == [1424] &&
    keeps w1251.S1 [.rbx, .rbp, .r10, .r11, .r12, .r13, .r15] && w1251.S1.reg .rax == some (.ptr 0 416) &&
    w1251.S1.reg .rcx == some (.load 0 232 8) && w1251.S1.reg .rdx == some (.load 0 272 8) &&
    w1251.S1.reg .rsi == some (.load 0 280 8) && w1251.S1.reg .rdi == some (.ptr 0 1288) &&
    w1251.S1.reg .rsp == some (.ptr 0 8) && w1251.S1.reg .r8 == some (.load 0 240 8) &&
    w1251.S1.reg .r9 == some (.load 0 104 8) && w1251.S1.reg .r14 == some (.ptr 0 1288) &&
    loadSym w1251.S1.mem 0 8 8 == .retAddr && loadSym w1251.S1.mem 0 16 8 == .load 0 96 8 &&
    loadSym w1251.S1.mem 0 24 8 == .ptr 0 416 && loadSym w1251.S1.mem 0 424 8 == .load 0 320 8 &&
    loadSym w1251.S1.mem 0 416 8 == .load 0 312 8 && loadSym w1251.S1.mem 0 432 8 == .load 0 328 8 &&
    writesWithin w1251.S1 [(0, 8, 32), (0, 416, 440)] && w1251.S1.regions == [1424]) = true := by
  decide +kernel

theorem w1268_ok : (keeps w1268.S0 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w1268.S0.reg .rbx == some (.load 0 1296 8) && w1268.S0.reg .rdx == some (.load 0 1304 8) &&
    w1268.S0.reg .rsi == some (.load 0 1296 8) && w1268.S0.reg .rdi == some (.ptr 0 160) &&
    w1268.S0.reg .rsp == some (.ptr 0 24) && w1268.S0.reg .r14 == some (.load 0 1288 8) &&
    w1268.S0.reg .r15 == some (.load 0 1304 8) && loadSym w1268.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1268.S0 [(0, 24, 32)] && w1268.S0.regions == [1424]) = true := by
  decide +kernel

theorem w1276_ok : (csOk w1276.S0 && keeps w1276.S0 [.rdx, .r8, .r9, .r10, .r11] &&
    w1276.S0.reg .rax == some (.load 0 1344 8) && w1276.S0.reg .rcx == some (.ptr 0 1312) &&
    w1276.S0.reg .rsi == some (.reg .r15) && w1276.S0.reg .rdi == some (.reg .rbx) &&
    w1276.S0.reg .rsp == some (.ptr 0 24) && loadSym w1276.S0.mem 0 24 8 == .retAddr &&
    loadSym w1276.S0.mem 0 568 8 == .load 0 1336 8 && loadSym w1276.S0.mem 0 560 8 == .load 0 1328 8 &&
    loadSym w1276.S0.mem 0 552 8 == .load 0 1320 8 && loadSym w1276.S0.mem 0 544 8 == .load 0 1312 8 &&
    loadSym w1276.S0.mem 0 576 8 == .load 0 1344 8 && writesWithin w1276.S0 [(0, 24, 32), (0, 544, 584)] &&
    w1276.S0.regions == [1424]) = true := by
  decide +kernel

theorem w1285_ok : (csOk w1285.S0 && keeps w1285.S0 [.rax, .r8, .r9, .r10, .r11] &&
    w1285.S0.reg .rcx == some (.reg .r12) && w1285.S0.reg .rdx == some (.lit 7) &&
    w1285.S0.reg .rsi == some (.un .trunc .W32 (.label ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.12")) &&
    w1285.S0.reg .rdi == some (.ptr 0 160) && w1285.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w1285.S0.mem 0 24 8 == .retAddr && writesWithin w1285.S0 [(0, 24, 32)] && w1285.S0.regions == [1424] &&
    csOk w1285.S1 && keeps w1285.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w1285.S1.reg .rdi == some (.reg .rbx) && w1285.S1.reg .rsp == some (.ptr 0 24) &&
    loadSym w1285.S1.mem 0 24 8 == .retAddr && writesWithin w1285.S1 [(0, 24, 32)] &&
    w1285.S1.regions == [1424]) = true := by
  decide +kernel

theorem w1289_ok : (csOk w1289.S0 && keeps w1289.S0 [.rax, .r8, .r9, .r10, .r11] &&
    w1289.S0.reg .rcx == some (.reg .r12) && w1289.S0.reg .rdx == some (.lit 7) &&
    w1289.S0.reg .rsi == some (.un .trunc .W32 (.label ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.12")) &&
    w1289.S0.reg .rdi == some (.ptr 0 160) && w1289.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w1289.S0.mem 0 24 8 == .retAddr && writesWithin w1289.S0 [(0, 24, 32)] &&
    w1289.S0.regions == [1424]) = true := by
  decide +kernel

theorem w1294_ok : (csOk w1294.S0 && keeps w1294.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w1294.S0.reg .rsp == some (.ptr 0 32) && w1294.S0.mem == [] && w1294.S0.regions == [1424, 8] &&
    keeps w1294.S1 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1294.S1.reg .rax == some (.load 0 432 8) && w1294.S1.reg .rbx == some (.load 1 0 8) &&
    w1294.S1.reg .rdi == some (.lit 16) && w1294.S1.reg .rsp == some (.ptr 0 24) &&
    loadSym w1294.S1.mem 0 24 8 == .retAddr && loadSym w1294.S1.mem 0 968 8 == .load 0 424 8 &&
    loadSym w1294.S1.mem 0 960 8 == .load 0 416 8 && loadSym w1294.S1.mem 0 976 8 == .load 0 432 8 &&
    writesWithin w1294.S1 [(0, 24, 32), (0, 960, 984)] && w1294.S1.regions == [1424, 8]) = true := by
  decide +kernel

theorem w1304_ok : (csOk w1304.S0 && keeps w1304.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w1304.S0.reg .rsp == some (.ptr 0 32) && w1304.S0.mem == [] && w1304.S0.regions == [1424, 16] &&
    keeps w1304.S1 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1304.S1.reg .rcx == some (.ptr 0 416) && w1304.S1.reg .rdx == some (.lit 10) &&
    w1304.S1.reg .rsi == some (.un .trunc .W32 (.label ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.8")) &&
    w1304.S1.reg .rdi == some (.ptr 0 160) && w1304.S1.reg .rsp == some (.ptr 0 24) &&
    w1304.S1.reg .r14 == some (.lit 0) && loadSym w1304.S1.mem 0 24 8 == .retAddr &&
    loadSym w1304.S1.mem 0 432 8 == .lit 1 && loadSym w1304.S1.mem 0 424 8 == .reg .rax &&
    loadSym w1304.S1.mem 0 416 8 == .lit 1 && loadSym w1304.S1.mem 1 8 8 == .lit 0 &&
    loadSym w1304.S1.mem 1 0 8 == .reg .rbx && writesWithin w1304.S1 [(0, 24, 32), (0, 416, 440), (1, 0, 16)] &&
    w1304.S1.regions == [1424, 16]) = true := by
  decide +kernel

theorem w1318_ok : (csOk w1318.S0 && keeps w1318.S0 [.r8, .r9, .r10, .r11] &&
    w1318.S0.reg .rax == some (.load 0 976 8) && w1318.S0.reg .rcx == some (.reg .r12) &&
    w1318.S0.reg .rdx == some (.lit 7) &&
    w1318.S0.reg .rsi == some (.un .trunc .W32 (.label ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.12")) &&
    w1318.S0.reg .rdi == some (.ptr 0 160) && w1318.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w1318.S0.mem 0 24 8 == .retAddr && loadSym w1318.S0.mem 0 576 8 == .reg .r14 &&
    loadSym w1318.S0.mem 0 568 8 == .reg .rbx && loadSym w1318.S0.mem 0 560 8 == .load 0 976 8 &&
    loadSym w1318.S0.mem 0 552 8 == .load 0 968 8 && loadSym w1318.S0.mem 0 544 8 == .load 0 960 8 &&
    writesWithin w1318.S0 [(0, 24, 32), (0, 544, 584)] && w1318.S0.regions == [1424]) = true := by
  decide +kernel

theorem w1330_ok : (keeps w1330.S0 [.rbp, .r9, .r10, .r11, .r12, .r13] &&
    w1330.S0.reg .rax == some (.bin .merge .W8 (.load 0 616 8) (.un .trunc .W8 (.load 0 39 1))) &&
    w1330.S0.reg .rbx == some (.ptr 0 416) && w1330.S0.reg .rcx == some (.ptr 0 416) &&
    w1330.S0.reg .rdx == some (.ptr 0 368) && w1330.S0.reg .rsi == some (.load 0 216 8) &&
    w1330.S0.reg .rdi == some (.ptr 0 960) && w1330.S0.reg .rsp == some (.ptr 0 24) &&
    w1330.S0.reg .r8 == some (.ptr 0 544) && w1330.S0.reg .r14 == some (.load 0 216 8) &&
    w1330.S0.reg .r15 == some (.ptr 0 960) && loadSym w1330.S0.mem 0 24 8 == .retAddr &&
loadSym w1330.S0.mem 0 448 1 == .un (.bytes 0 1) .W64 (.un .trunc .W8 (.bin .merge .W8 (.load 0 616 8) (.un .trunc .W8
      (.load 0 39 1)))) && loadSym w1330.S0.mem 0 440 8 == .load 0 616 8 &&
    loadSym w1330.S0.mem 0 432 8 == .load 0 608 8 && loadSym w1330.S0.mem 0 424 8 == .load 0 600 8 &&
    loadSym w1330.S0.mem 0 420 4 == .load 0 187 4 &&
    loadSym w1330.S0.mem 0 416 1 == .un (.bytes 0 1) .W64 (.un .trunc .W8 (.load 0 208 8)) &&
    loadSym w1330.S0.mem 0 848 8 == .lit 0 && loadSym w1330.S0.mem 0 840 8 == .lit 1 &&
    loadSym w1330.S0.mem 0 832 8 == .lit 0 && loadSym w1330.S0.mem 0 408 8 == .load 0 848 8 &&
    loadSym w1330.S0.mem 0 400 8 == .load 0 840 8 && loadSym w1330.S0.mem 0 392 8 == .load 0 832 8 &&
    loadSym w1330.S0.mem 0 752 8 == .lit 0 && loadSym w1330.S0.mem 0 744 8 == .lit 1 &&
    loadSym w1330.S0.mem 0 736 8 == .lit 0 && loadSym w1330.S0.mem 0 376 8 == .load 0 744 8 &&
    loadSym w1330.S0.mem 0 368 8 == .load 0 736 8 && loadSym w1330.S0.mem 0 384 8 == .load 0 752 8 &&
    writesWithin w1330.S0 [(0, 24, 32), (0, 368, 449), (0, 736, 760), (0, 832, 856)] &&
    w1330.S0.regions == [1424]) = true := by
  decide +kernel

theorem w1370_ok : (keeps w1370.S0 [.rbp, .r10, .r11, .r12, .r13, .r14] && w1370.S0.reg .rax == some (.ptr 0 432) &&
    w1370.S0.reg .rbx == some (.ptr 0 432) && w1370.S0.reg .rcx == some (.load 0 176 8) &&
    w1370.S0.reg .rdx == some (.load 0 168 8) && w1370.S0.reg .rsi == some (.reg .r14) &&
    w1370.S0.reg .rdi == some (.ptr 0 416) && w1370.S0.reg .rsp == some (.ptr 0 24) &&
    w1370.S0.reg .r8 == some (.ptr 0 1248) && w1370.S0.reg .r9 == some (.load 0 1408 8) &&
    w1370.S0.reg .r15 == some (.ptr 0 416) && loadSym w1370.S0.mem 0 24 8 == .retAddr &&
    loadSym w1370.S0.mem 0 48 8 == .load 0 176 8 && loadSym w1370.S0.mem 0 40 8 == .load 0 168 8 &&
    loadSym w1370.S0.mem 0 1272 8 == .load 0 984 8 && loadSym w1370.S0.mem 0 1264 8 == .load 0 976 8 &&
    loadSym w1370.S0.mem 0 1256 8 == .load 0 968 8 && loadSym w1370.S0.mem 0 1248 8 == .load 0 960 8 &&
    loadSym w1370.S0.mem 0 440 8 == .load 0 984 8 && loadSym w1370.S0.mem 0 432 8 == .load 0 976 8 &&
    loadSym w1370.S0.mem 0 424 8 == .load 0 968 8 && loadSym w1370.S0.mem 0 416 8 == .load 0 960 8 &&
    writesWithin w1370.S0 [(0, 24, 32), (0, 40, 56), (0, 416, 448), (0, 1248, 1280)] && w1370.S0.regions == [1424] &&
    keeps w1370.S1 [.rbp, .r10, .r11, .r12, .r13, .r14] && w1370.S1.reg .rax == some (.ptr 0 432) &&
    w1370.S1.reg .rbx == some (.ptr 0 432) && w1370.S1.reg .rcx == some (.load 0 176 8) &&
    w1370.S1.reg .rdx == some (.load 0 168 8) && w1370.S1.reg .rsi == some (.reg .r14) &&
    w1370.S1.reg .rdi == some (.ptr 0 416) && w1370.S1.reg .rsp == some (.ptr 0 24) &&
    w1370.S1.reg .r8 == some (.ptr 0 1248) && w1370.S1.reg .r9 == some (.load 0 1408 8) &&
    w1370.S1.reg .r15 == some (.ptr 0 416) && loadSym w1370.S1.mem 0 24 8 == .retAddr &&
    loadSym w1370.S1.mem 0 48 8 == .load 0 176 8 && loadSym w1370.S1.mem 0 40 8 == .load 0 168 8 &&
    loadSym w1370.S1.mem 0 1272 8 == .load 0 440 8 && loadSym w1370.S1.mem 0 1264 8 == .load 0 432 8 &&
    loadSym w1370.S1.mem 0 1256 8 == .load 0 968 8 && loadSym w1370.S1.mem 0 1248 8 == .load 0 960 8 &&
    loadSym w1370.S1.mem 0 424 8 == .load 0 968 8 && loadSym w1370.S1.mem 0 416 8 == .load 0 960 8 &&
    writesWithin w1370.S1 [(0, 24, 32), (0, 40, 56), (0, 416, 432), (0, 1248, 1280)] &&
    w1370.S1.regions == [1424]) = true := by
  decide +kernel

theorem w1394_ok : (keeps w1394.S0 [.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1394.S0.reg .rbx == some (.ptr 0 432) && w1394.S0.reg .rsi == some (.ptr 0 416) &&
    w1394.S0.reg .rdi == some (.ptr 0 960) && w1394.S0.reg .rsp == some (.ptr 0 24) &&
    w1394.S0.reg .r12 == some (.ptr 0 960) && w1394.S0.reg .r15 == some (.ptr 0 416) &&
    loadSym w1394.S0.mem 0 24 8 == .retAddr && writesWithin w1394.S0 [(0, 24, 32)] &&
    w1394.S0.regions == [1424]) = true := by
  decide +kernel

theorem w1398_ok : (keeps w1398.S0 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w1398.S0.reg .rax == some (.lit 0) && w1398.S0.reg .rbx == some (.ptr 0 432) &&
    w1398.S0.reg .rcx == some (.load 0 112 8) && w1398.S0.reg .rsp == some (.ptr 0 32) &&
    w1398.S0.reg .r12 == some (.ptr 0 960) && w1398.S0.reg .r14 == some (.lit 0) &&
    w1398.S0.reg .r15 == some (.ptr 0 416) && loadSym w1398.S0.mem 1 0 8 == .lit 18446744073709551615 &&
    loadSym w1398.S0.mem 1 24 8 == .load 0 984 8 && loadSym w1398.S0.mem 1 16 8 == .load 0 976 8 &&
    loadSym w1398.S0.mem 1 8 8 == .load 0 968 8 && loadSym w1398.S0.mem 0 640 8 == .load 0 984 8 &&
    loadSym w1398.S0.mem 0 632 8 == .load 0 976 8 && loadSym w1398.S0.mem 0 624 8 == .load 0 968 8 &&
    writesWithin w1398.S0 [(0, 624, 648), (1, 0, 32)] && w1398.S0.regions == [1424, 144] &&
    keeps w1398.S1 [.rcx, .rbp, .r8, .r9, .r10, .r11] && w1398.S1.reg .rax == some (.load 0 392 8) &&
    w1398.S1.reg .rbx == some (.load 0 112 8) &&
    w1398.S1.reg .rdx == some (.bin .add .W64 (.load 0 376 8) (.bin .shl .W64 (.load 0 384 8) (.lit 6))) &&
    w1398.S1.reg .rsi == some (.load 0 376 8) && w1398.S1.reg .rdi == some (.ptr 0 1200) &&
    w1398.S1.reg .rsp == some (.ptr 0 24) && w1398.S1.reg .r12 == some (.load 0 376 8) &&
    w1398.S1.reg .r13 == some (.load 0 400 8) && w1398.S1.reg .r14 == some (.load 0 960 8) &&
    w1398.S1.reg .r15 == some (.load 0 408 8) && loadSym w1398.S1.mem 0 24 8 == .retAddr &&
    loadSym w1398.S1.mem 0 128 8 == .load 0 392 8 && loadSym w1398.S1.mem 0 88 8 == .load 0 368 8 &&
    loadSym w1398.S1.mem 1 128 8 == .load 0 976 8 && loadSym w1398.S1.mem 1 120 8 == .load 0 968 8 &&
    loadSym w1398.S1.mem 1 136 8 == .load 0 984 8 && loadSym w1398.S1.mem 0 1112 8 == .load 0 1016 8 &&
    loadSym w1398.S1.mem 0 1104 8 == .load 0 1008 8 && loadSym w1398.S1.mem 0 1096 8 == .load 0 1000 8 &&
    loadSym w1398.S1.mem 0 1088 8 == .load 0 992 8 && loadSym w1398.S1.mem 0 1144 8 == .load 0 1048 8 &&
    loadSym w1398.S1.mem 0 1136 8 == .load 0 1040 8 && loadSym w1398.S1.mem 0 1128 8 == .load 0 1032 8 &&
    loadSym w1398.S1.mem 0 1120 8 == .load 0 1024 8 && loadSym w1398.S1.mem 0 1168 8 == .load 0 1072 8 &&
    loadSym w1398.S1.mem 0 1160 8 == .load 0 1064 8 && loadSym w1398.S1.mem 0 1152 8 == .load 0 1056 8 &&
    loadSym w1398.S1.mem 0 640 8 == .load 0 984 8 && loadSym w1398.S1.mem 0 632 8 == .load 0 976 8 &&
    loadSym w1398.S1.mem 0 624 8 == .load 0 968 8 &&
    writesWithin w1398.S1 [(0, 24, 32), (0, 88, 96), (0, 128, 136), (0, 624, 648), (0, 1088, 1176), (1, 120, 144)] &&
    w1398.S1.regions == [1424, 144]) = true := by
  decide +kernel

theorem w1430_ok : (keeps w1430.S0 [.rax, .rbx, .rcx, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w1430.S0.reg .rdx == some (.bin .add .W64 (.reg .r13) (.bin .shl .W64 (.reg .r15) (.lit 6))) &&
    w1430.S0.reg .rsi == some (.reg .r13) && w1430.S0.reg .rdi == some (.ptr 0 1224) &&
    w1430.S0.reg .rbp == some (.ptr 0 1224) && w1430.S0.reg .rsp == some (.ptr 0 24) &&
    w1430.S0.reg .r15 == some (.bin .add .W64 (.reg .r13) (.bin .shl .W64 (.reg .r15) (.lit 6))) &&
    loadSym w1430.S0.mem 0 24 8 == .retAddr && writesWithin w1430.S0 [(0, 24, 32)] &&
    w1430.S0.regions == [1424]) = true := by
  decide +kernel

theorem w1437_ok : (keeps w1437.S0 [.rbx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] && w1437.S0.reg .rax ==
    some (.load 0 1168 8) && w1437.S0.reg .rcx == some (.ptr 0 1104) && w1437.S0.reg .rsi == some (.load 0 48 8) &&
    w1437.S0.reg .rdi == some (.load 0 40 8) && w1437.S0.reg .rbp == some (.ptr 0 1224) && w1437.S0.reg .rsp == some
    (.ptr 0 24) && loadSym w1437.S0.mem 0 24 8 == .retAddr && loadSym w1437.S0.mem 1 184 8 == .load 0 1128 8 && loadSym
    w1437.S0.mem 1 176 8 == .load 0 1120 8 && loadSym w1437.S0.mem 1 168 8 == .load 0 1112 8 && loadSym w1437.S0.mem 1
    160 8 == .load 0 1104 8 && loadSym w1437.S0.mem 1 216 8 == .load 0 1160 8 && loadSym w1437.S0.mem 1 208 8 == .load 0
    1152 8 && loadSym w1437.S0.mem 1 200 8 == .load 0 1144 8 && loadSym w1437.S0.mem 1 192 8 == .load 0 1136 8 &&
    loadSym w1437.S0.mem 1 224 8 == .load 0 1168 8 && loadSym w1437.S0.mem 1 152 8 == .load 0 1096 8 && loadSym
    w1437.S0.mem 1 144 8 == .load 0 1088 8 && loadSym w1437.S0.mem 1 112 8 == .reg .r14 && loadSym w1437.S0.mem 1 80 1
    == .un (.bytes 0 1) .W64 (.un .trunc .W8 (.bin .merge .W8 (.load 0 616 8) (.un .trunc .W8 (.load 0 39 1)))) &&
    loadSym w1437.S0.mem 1 72 8 == .load 0 616 8 && loadSym w1437.S0.mem 1 64 8 == .load 0 608 8 && loadSym w1437.S0.mem
    1 56 8 == .load 0 600 8 && loadSym w1437.S0.mem 1 48 1 == .un (.bytes 0 1) .W64 (.un .trunc .W8 (.load 0 208 8)) &&
    loadSym w1437.S0.mem 1 24 8 == .load 0 1224 8 && loadSym w1437.S0.mem 1 16 8 == .load 0 1216 8 && loadSym
    w1437.S0.mem 1 8 8 == .load 0 1208 8 && loadSym w1437.S0.mem 1 0 8 == .load 0 1200 8 && loadSym w1437.S0.mem 1 40 8
    == .load 0 1240 8 && loadSym w1437.S0.mem 1 32 8 == .load 0 1232 8 && loadSym w1437.S0.mem 1 104 8 == .load 0 560 8
    && loadSym w1437.S0.mem 1 96 8 == .load 0 552 8 && loadSym w1437.S0.mem 1 88 8 == .load 0 544 8 && loadSym
    w1437.S0.mem 1 49 4 == .load 0 184 4 && writesWithin w1437.S0 [(0, 24, 32), (1, 0, 81), (1, 88, 120), (1, 144, 232)]
    && w1437.S0.regions == [1424, 232] && keeps w1437.S1 [.rbx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14,
    .r15] && w1437.S1.reg .rax == some (.load 0 1168 8) && w1437.S1.reg .rcx == some (.ptr 0 1104) && w1437.S1.reg .rdi
    == some (.reg .r12) && w1437.S1.reg .rbp == some (.ptr 0 1224) && w1437.S1.reg .rsp == some (.ptr 0 24) && loadSym
    w1437.S1.mem 0 24 8 == .retAddr && loadSym w1437.S1.mem 1 184 8 == .load 0 1128 8 && loadSym w1437.S1.mem 1 176 8 ==
    .load 0 1120 8 && loadSym w1437.S1.mem 1 168 8 == .load 0 1112 8 && loadSym w1437.S1.mem 1 160 8 == .load 0 1104 8
    && loadSym w1437.S1.mem 1 216 8 == .load 0 1160 8 && loadSym w1437.S1.mem 1 208 8 == .load 0 1152 8 && loadSym
    w1437.S1.mem 1 200 8 == .load 0 1144 8 && loadSym w1437.S1.mem 1 192 8 == .load 0 1136 8 && loadSym w1437.S1.mem 1
    224 8 == .load 0 1168 8 && loadSym w1437.S1.mem 1 152 8 == .load 0 1096 8 && loadSym w1437.S1.mem 1 144 8 == .load 0
    1088 8 && loadSym w1437.S1.mem 1 112 8 == .reg .r14 && loadSym w1437.S1.mem 1 80 1 == .un (.bytes 0 1) .W64 (.un
    .trunc .W8 (.bin .merge .W8 (.load 0 616 8) (.un .trunc .W8 (.load 0 39 1)))) && loadSym w1437.S1.mem 1 72 8 ==
    .load 0 616 8 && loadSym w1437.S1.mem 1 64 8 == .load 0 608 8 && loadSym w1437.S1.mem 1 56 8 == .load 0 600 8) =
    true := by
  decide +kernel

theorem w1437_ok_2 : (loadSym w1437.S1.mem 1 48 1 == .un (.bytes 0 1) .W64 (.un .trunc .W8 (.load 0 208 8)) && loadSym
    w1437.S1.mem 1 24 8 == .load 0 1224 8 && loadSym w1437.S1.mem 1 16 8 == .load 0 1216 8 && loadSym w1437.S1.mem 1 8 8
    == .load 0 1208 8 && loadSym w1437.S1.mem 1 0 8 == .load 0 1200 8 && loadSym w1437.S1.mem 1 40 8 == .load 0 1240 8
    && loadSym w1437.S1.mem 1 32 8 == .load 0 1232 8 && loadSym w1437.S1.mem 1 104 8 == .load 0 560 8 && loadSym
    w1437.S1.mem 1 96 8 == .load 0 552 8 && loadSym w1437.S1.mem 1 88 8 == .load 0 544 8 && loadSym w1437.S1.mem 1 49 4
    == .load 0 184 4 && writesWithin w1437.S1 [(0, 24, 32), (1, 0, 81), (1, 88, 120), (1, 144, 232)] && w1437.S1.regions
    == [1424, 232] && keeps w1437.S2 [.rbx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] && w1437.S2.reg
    .rax == some (.load 0 1168 8) && w1437.S2.reg .rcx == some (.ptr 0 1104) && w1437.S2.reg .rdi == some (.reg .r13) &&
    w1437.S2.reg .rbp == some (.ptr 0 1224) && w1437.S2.reg .rsp == some (.ptr 0 24) && loadSym w1437.S2.mem 0 24 8 ==
    .retAddr && loadSym w1437.S2.mem 1 184 8 == .load 0 1128 8 && loadSym w1437.S2.mem 1 176 8 == .load 0 1120 8 &&
    loadSym w1437.S2.mem 1 168 8 == .load 0 1112 8 && loadSym w1437.S2.mem 1 160 8 == .load 0 1104 8 && loadSym
    w1437.S2.mem 1 216 8 == .load 0 1160 8 && loadSym w1437.S2.mem 1 208 8 == .load 0 1152 8 && loadSym w1437.S2.mem 1
    200 8 == .load 0 1144 8 && loadSym w1437.S2.mem 1 192 8 == .load 0 1136 8 && loadSym w1437.S2.mem 1 224 8 == .load 0
    1168 8 && loadSym w1437.S2.mem 1 152 8 == .load 0 1096 8 && loadSym w1437.S2.mem 1 144 8 == .load 0 1088 8 &&
    loadSym w1437.S2.mem 1 112 8 == .reg .r14 && loadSym w1437.S2.mem 1 80 1 == .un (.bytes 0 1) .W64 (.un .trunc .W8
    (.bin .merge .W8 (.load 0 616 8) (.un .trunc .W8 (.load 0 39 1)))) && loadSym w1437.S2.mem 1 72 8 == .load 0 616 8
    && loadSym w1437.S2.mem 1 64 8 == .load 0 608 8 && loadSym w1437.S2.mem 1 56 8 == .load 0 600 8 && loadSym
    w1437.S2.mem 1 48 1 == .un (.bytes 0 1) .W64 (.un .trunc .W8 (.load 0 208 8)) && loadSym w1437.S2.mem 1 24 8 ==
    .load 0 1224 8 && loadSym w1437.S2.mem 1 16 8 == .load 0 1216 8 && loadSym w1437.S2.mem 1 8 8 == .load 0 1208 8 &&
    loadSym w1437.S2.mem 1 0 8 == .load 0 1200 8 && loadSym w1437.S2.mem 1 40 8 == .load 0 1240 8 && loadSym
    w1437.S2.mem 1 32 8 == .load 0 1232 8 && loadSym w1437.S2.mem 1 104 8 == .load 0 560 8 && loadSym w1437.S2.mem 1 96
    8 == .load 0 552 8 && loadSym w1437.S2.mem 1 88 8 == .load 0 544 8 && loadSym w1437.S2.mem 1 49 4 == .load 0 184 4
    && writesWithin w1437.S2 [(0, 24, 32), (1, 0, 81), (1, 88, 120), (1, 144, 232)] && w1437.S2.regions == [1424, 232])
    = true := by
  decide +kernel

theorem w1474_ok : (keeps w1474.S0 [.rax, .rbx, .rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1474.S0.reg .rsi == some (.load 0 48 8) && w1474.S0.reg .rdi == some (.load 0 40 8) &&
    w1474.S0.reg .rbp == some (.ptr 0 1224) && w1474.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w1474.S0.mem 0 24 8 == .retAddr && writesWithin w1474.S0 [(0, 24, 32)] && w1474.S0.regions == [1424] &&
    keeps w1474.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1474.S1.reg .rdi == some (.reg .r12) && w1474.S1.reg .rbp == some (.ptr 0 1224) &&
    w1474.S1.reg .rsp == some (.ptr 0 24) && loadSym w1474.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1474.S1 [(0, 24, 32)] && w1474.S1.regions == [1424]) = true := by
  decide +kernel

theorem w1480_ok : (keeps w1480.S0 [.rax, .rbx, .rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1480.S0.reg .rsi == some (.load 0 48 8) && w1480.S0.reg .rdi == some (.load 0 40 8) &&
    w1480.S0.reg .rbp == some (.ptr 0 1224) && w1480.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w1480.S0.mem 0 24 8 == .retAddr && writesWithin w1480.S0 [(0, 24, 32)] &&
    w1480.S0.regions == [1424]) = true := by
  decide +kernel

theorem w1485_ok : (keeps w1485.S0 [.rbx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
w1485.S0.reg .rax == some (.bin .merge .W8 (.reg .rax) (.ite (.cmp .eq .W64 (.load 0 312 8) (.lit 0)) (.lit 1) (.lit
      0))) && w1485.S0.reg .rdi == some (.ptr 0 288) && w1485.S0.reg .rbp == some (.ptr 0 1224) &&
    w1485.S0.reg .rsp == some (.ptr 0 24) && loadSym w1485.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1485.S0 [(0, 24, 32)] && w1485.S0.regions == [1424] &&
    keeps w1485.S1 [.rbx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
w1485.S1.reg .rax == some (.bin .merge .W8 (.reg .rax) (.ite (.cmp .eq .W64 (.load 0 312 8) (.lit 0)) (.lit 1) (.lit
      0))) && w1485.S1.reg .rdi == some (.load 0 320 8) && w1485.S1.reg .rbp == some (.ptr 0 1224) &&
    w1485.S1.reg .rsp == some (.ptr 0 24) && loadSym w1485.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1485.S1 [(0, 24, 32)] && w1485.S1.regions == [1424] &&
    keeps w1485.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1485.S2.reg .rdi == some (.load 0 232 8) && w1485.S2.reg .rbp == some (.ptr 0 1224) &&
    w1485.S2.reg .rsp == some (.ptr 0 24) && loadSym w1485.S2.mem 0 24 8 == .retAddr &&
    writesWithin w1485.S2 [(0, 24, 32)] && w1485.S2.regions == [1424] &&
    keeps w1485.S3 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1485.S3.reg .rdi == some (.load 0 40 8) && w1485.S3.reg .rbp == some (.ptr 0 1224) &&
    w1485.S3.reg .rsp == some (.ptr 0 24) && loadSym w1485.S3.mem 0 24 8 == .retAddr &&
    writesWithin w1485.S3 [(0, 24, 32)] && w1485.S3.regions == [1424]) = true := by
  decide +kernel

theorem w1489_ok : (keeps w1489.S0 [.rbx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
w1489.S0.reg .rax == some (.bin .merge .W8 (.reg .rax) (.ite (.cmp .eq .W64 (.load 0 312 8) (.lit 0)) (.lit 1) (.lit
      0))) && w1489.S0.reg .rdi == some (.ptr 0 288) && w1489.S0.reg .rbp == some (.ptr 0 1224) &&
    w1489.S0.reg .rsp == some (.ptr 0 24) && loadSym w1489.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1489.S0 [(0, 24, 32)] && w1489.S0.regions == [1424] &&
    keeps w1489.S1 [.rbx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
w1489.S1.reg .rax == some (.bin .merge .W8 (.reg .rax) (.ite (.cmp .eq .W64 (.load 0 312 8) (.lit 0)) (.lit 1) (.lit
      0))) && w1489.S1.reg .rdi == some (.load 0 320 8) && w1489.S1.reg .rbp == some (.ptr 0 1224) &&
    w1489.S1.reg .rsp == some (.ptr 0 24) && loadSym w1489.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1489.S1 [(0, 24, 32)] && w1489.S1.regions == [1424] &&
    keeps w1489.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1489.S2.reg .rdi == some (.load 0 232 8) && w1489.S2.reg .rbp == some (.ptr 0 1224) &&
    w1489.S2.reg .rsp == some (.ptr 0 24) && loadSym w1489.S2.mem 0 24 8 == .retAddr &&
    writesWithin w1489.S2 [(0, 24, 32)] && w1489.S2.regions == [1424]) = true := by
  decide +kernel

theorem w1494_ok : (keeps w1494.S0 [.rbx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
w1494.S0.reg .rax == some (.bin .merge .W8 (.reg .rax) (.ite (.cmp .eq .W64 (.load 0 312 8) (.lit 0)) (.lit 1) (.lit
      0))) && w1494.S0.reg .rdi == some (.ptr 0 288) && w1494.S0.reg .rbp == some (.ptr 0 1224) &&
    w1494.S0.reg .rsp == some (.ptr 0 24) && loadSym w1494.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1494.S0 [(0, 24, 32)] && w1494.S0.regions == [1424] &&
    keeps w1494.S1 [.rbx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
w1494.S1.reg .rax == some (.bin .merge .W8 (.reg .rax) (.ite (.cmp .eq .W64 (.load 0 312 8) (.lit 0)) (.lit 1) (.lit
      0))) && w1494.S1.reg .rdi == some (.load 0 320 8) && w1494.S1.reg .rbp == some (.ptr 0 1224) &&
    w1494.S1.reg .rsp == some (.ptr 0 24) && loadSym w1494.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1494.S1 [(0, 24, 32)] && w1494.S1.regions == [1424]) = true := by
  decide +kernel

theorem w1503_ok : (keeps w1503.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1503.S0.reg .rdi == some (.ptr 0 288) && w1503.S0.reg .rbp == some (.ptr 0 1224) &&
    w1503.S0.reg .rsp == some (.ptr 0 24) && loadSym w1503.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1503.S0 [(0, 24, 32)] && w1503.S0.regions == [1424]) = true := by
  decide +kernel

theorem w1506_ok : (keeps w1506.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1506.S0.reg .rdi == some (.ptr 0 736) && w1506.S0.reg .rbp == some (.ptr 0 1224) &&
    w1506.S0.reg .rsp == some (.ptr 0 24) && loadSym w1506.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1506.S0 [(0, 24, 32)] && w1506.S0.regions == [1424]) = true := by
  decide +kernel

theorem w1508_ok : (keeps w1508.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1508.S0.reg .rdi == some (.ptr 0 336) && w1508.S0.reg .rbp == some (.ptr 0 1224) &&
    w1508.S0.reg .rsp == some (.ptr 0 24) && loadSym w1508.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1508.S0 [(0, 24, 32)] && w1508.S0.regions == [1424] &&
    keeps w1508.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1508.S1.reg .rdi == some (.load 0 592 8) && w1508.S1.reg .rbp == some (.ptr 0 1224) &&
    w1508.S1.reg .rsp == some (.ptr 0 24) && loadSym w1508.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1508.S1 [(0, 24, 32)] && w1508.S1.regions == [1424] &&
    keeps w1508.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1508.S2.reg .rdi == some (.load 0 136 8) && w1508.S2.reg .rbp == some (.ptr 0 1224) &&
    w1508.S2.reg .rsp == some (.ptr 0 24) && loadSym w1508.S2.mem 0 24 8 == .retAddr &&
    writesWithin w1508.S2 [(0, 24, 32)] && w1508.S2.regions == [1424]) = true := by
  decide +kernel

theorem w1512_ok : (keeps w1512.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1512.S0.reg .rdi == some (.ptr 0 336) && w1512.S0.reg .rbp == some (.ptr 0 1224) &&
    w1512.S0.reg .rsp == some (.ptr 0 24) && loadSym w1512.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1512.S0 [(0, 24, 32)] && w1512.S0.regions == [1424] &&
    keeps w1512.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1512.S1.reg .rdi == some (.load 0 592 8) && w1512.S1.reg .rbp == some (.ptr 0 1224) &&
    w1512.S1.reg .rsp == some (.ptr 0 24) && loadSym w1512.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1512.S1 [(0, 24, 32)] && w1512.S1.regions == [1424]) = true := by
  decide +kernel

theorem w1517_ok : (keeps w1517.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1517.S0.reg .rdi == some (.ptr 0 336) && w1517.S0.reg .rbp == some (.ptr 0 1224) &&
    w1517.S0.reg .rsp == some (.ptr 0 24) && loadSym w1517.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1517.S0 [(0, 24, 32)] && w1517.S0.regions == [1424]) = true := by
  decide +kernel

theorem w1520_ok : (keeps w1520.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w1520.S0.reg .rbx == some (.load 0 1352 8) && w1520.S0.reg .rbp == some (.load 0 1392 8) &&
    w1520.S0.reg .rsp == some (.ptr 0 1408) && w1520.S0.reg .r12 == some (.load 0 1360 8) &&
    w1520.S0.reg .r13 == some (.load 0 1368 8) && w1520.S0.reg .r14 == some (.load 0 1376 8) &&
    w1520.S0.reg .r15 == some (.load 0 1384 8) && w1520.S0.mem == [] && w1520.S0.regions == [1424, 16, 16] &&
    keeps w1520.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w1520.S1.reg .rdi == some (.load 2 8 8) && w1520.S1.reg .rbp == some (.ptr 0 1224) &&
    w1520.S1.reg .rsp == some (.ptr 0 24) && w1520.S1.reg .r14 == some (.load 0 80 8) &&
    w1520.S1.reg .r15 == some (.load 0 64 8) && loadSym w1520.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1520.S1 [(0, 24, 32)] && w1520.S1.regions == [1424, 16, 16] &&
    keeps w1520.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w1520.S2.reg .rdi == some (.load 1 8 8) && w1520.S2.reg .rbp == some (.ptr 0 1224) &&
    w1520.S2.reg .rsp == some (.ptr 0 24) && w1520.S2.reg .r14 == some (.load 0 80 8) &&
    w1520.S2.reg .r15 == some (.load 0 64 8) && loadSym w1520.S2.mem 0 24 8 == .retAddr &&
    writesWithin w1520.S2 [(0, 24, 32)] && w1520.S2.regions == [1424, 16, 16]) = true := by
  decide +kernel

theorem w1532_ok : (keeps w1532.S0 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w1532.S0.reg .rax == some (.lit 1) && w1532.S0.reg .rbx == some (.ptr 0 432) &&
    w1532.S0.reg .rsp == some (.ptr 0 32) && w1532.S0.reg .r12 == some (.ptr 0 960) &&
    w1532.S0.reg .r14 == some (.bin .merge .W8 (.reg .r14) (.lit 1)) && w1532.S0.reg .r15 == some (.ptr 0 416) &&
    w1532.S0.mem == [] && w1532.S0.regions == [1424, 344, 16] &&
    keeps w1532.S1 [.rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r13] && w1532.S1.reg .rax == some (.lit 1) &&
    w1532.S1.reg .rbx == some (.ptr 0 432) && w1532.S1.reg .rsi == some (.load 0 48 8) &&
    w1532.S1.reg .rdi == some (.load 0 40 8) && w1532.S1.reg .rsp == some (.ptr 0 24) &&
    w1532.S1.reg .r12 == some (.ptr 0 960) && w1532.S1.reg .r14 == some (.bin .merge .W8 (.reg .r14) (.lit 1)) &&
    w1532.S1.reg .r15 == some (.ptr 0 416) && loadSym w1532.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1532.S1 [(0, 24, 32)] && w1532.S1.regions == [1424, 344, 16] &&
    keeps w1532.S2 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13] && w1532.S2.reg .rax == some (.lit 1) &&
    w1532.S2.reg .rbx == some (.ptr 0 432) && w1532.S2.reg .rdi == some (.load 0 552 8) &&
    w1532.S2.reg .rsp == some (.ptr 0 24) && w1532.S2.reg .r12 == some (.ptr 0 960) &&
    w1532.S2.reg .r14 == some (.bin .merge .W8 (.reg .r14) (.lit 1)) && w1532.S2.reg .r15 == some (.ptr 0 416) &&
    loadSym w1532.S2.mem 0 24 8 == .retAddr && writesWithin w1532.S2 [(0, 24, 32)] &&
    w1532.S2.regions == [1424, 344, 16] &&
    keeps w1532.S3 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
w1532.S3.reg .rax == some (.bin .add .W64 (.lit 336) (.bin .add .W64 (.ptr 0 32) (.bin .mul .W64 (.bin .add .W64 (.reg
      .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 8)))) && w1532.S3.reg .rbx == some (.ptr 0 432) &&
    w1532.S3.reg .rdi == some (.load 2 8 8) && w1532.S3.reg .rsp == some (.ptr 0 24) &&
    w1532.S3.reg .r12 == some (.ptr 0 960) && w1532.S3.reg .r15 == some (.ptr 0 416) &&
    loadSym w1532.S3.mem 0 24 8 == .retAddr && writesWithin w1532.S3 [(0, 24, 32)] &&
    w1532.S3.regions == [1424, 344, 16]) = true := by
  decide +kernel

theorem w1540_ok : (keeps w1540.S0 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13] &&
    w1540.S0.reg .rax == some (.lit 1) && w1540.S0.reg .rbx == some (.ptr 0 432) &&
    w1540.S0.reg .rsp == some (.ptr 0 32) && w1540.S0.reg .r12 == some (.ptr 0 960) &&
    w1540.S0.reg .r14 == some (.bin .merge .W8 (.reg .r14) (.lit 1)) && w1540.S0.reg .r15 == some (.ptr 0 416) &&
    w1540.S0.mem == [] && w1540.S0.regions == [1424] &&
    keeps w1540.S1 [.rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r13] && w1540.S1.reg .rax == some (.lit 1) &&
    w1540.S1.reg .rbx == some (.ptr 0 432) && w1540.S1.reg .rsi == some (.load 0 48 8) &&
    w1540.S1.reg .rdi == some (.load 0 40 8) && w1540.S1.reg .rsp == some (.ptr 0 24) &&
    w1540.S1.reg .r12 == some (.ptr 0 960) && w1540.S1.reg .r14 == some (.bin .merge .W8 (.reg .r14) (.lit 1)) &&
    w1540.S1.reg .r15 == some (.ptr 0 416) && loadSym w1540.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1540.S1 [(0, 24, 32)] && w1540.S1.regions == [1424] &&
    keeps w1540.S2 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13] && w1540.S2.reg .rax == some (.lit 1) &&
    w1540.S2.reg .rbx == some (.ptr 0 432) && w1540.S2.reg .rdi == some (.load 0 552 8) &&
    w1540.S2.reg .rsp == some (.ptr 0 24) && w1540.S2.reg .r12 == some (.ptr 0 960) &&
    w1540.S2.reg .r14 == some (.bin .merge .W8 (.reg .r14) (.lit 1)) && w1540.S2.reg .r15 == some (.ptr 0 416) &&
    loadSym w1540.S2.mem 0 24 8 == .retAddr && writesWithin w1540.S2 [(0, 24, 32)] &&
    w1540.S2.regions == [1424]) = true := by
  decide +kernel

theorem w1549_ok : (keeps w1549.S0 [.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1549.S0.reg .rbx == some (.ptr 0 432) && w1549.S0.reg .rsi == some (.load 0 48 8) &&
    w1549.S0.reg .rdi == some (.load 0 40 8) && w1549.S0.reg .rsp == some (.ptr 0 24) &&
    w1549.S0.reg .r12 == some (.ptr 0 960) && w1549.S0.reg .r15 == some (.ptr 0 416) &&
    loadSym w1549.S0.mem 0 24 8 == .retAddr && writesWithin w1549.S0 [(0, 24, 32)] &&
    w1549.S0.regions == [1424]) = true := by
  decide +kernel

theorem w1553_ok : (keeps w1553.S0 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1553.S0.reg .rbx == some (.ptr 0 432) && w1553.S0.reg .rdi == some (.ptr 0 288) &&
    w1553.S0.reg .rsp == some (.ptr 0 24) && w1553.S0.reg .r12 == some (.ptr 0 960) &&
    w1553.S0.reg .r15 == some (.ptr 0 416) && loadSym w1553.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1553.S0 [(0, 24, 32)] && w1553.S0.regions == [1424] &&
    keeps w1553.S1 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1553.S1.reg .rbx == some (.ptr 0 432) && w1553.S1.reg .rdi == some (.ptr 0 288) &&
    w1553.S1.reg .rsp == some (.ptr 0 24) && w1553.S1.reg .r12 == some (.ptr 0 960) &&
    w1553.S1.reg .r15 == some (.ptr 0 416) && loadSym w1553.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1553.S1 [(0, 24, 32)] && w1553.S1.regions == [1424] &&
    keeps w1553.S2 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1553.S2.reg .rbx == some (.ptr 0 432) && w1553.S2.reg .rdi == some (.load 0 320 8) &&
    w1553.S2.reg .rsp == some (.ptr 0 24) && w1553.S2.reg .r12 == some (.ptr 0 960) &&
    w1553.S2.reg .r15 == some (.ptr 0 416) && loadSym w1553.S2.mem 0 24 8 == .retAddr &&
    writesWithin w1553.S2 [(0, 24, 32)] && w1553.S2.regions == [1424] &&
    keeps w1553.S3 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1553.S3.reg .rbx == some (.ptr 0 432) && w1553.S3.reg .rdi == some (.load 0 232 8) &&
    w1553.S3.reg .rsp == some (.ptr 0 24) && w1553.S3.reg .r12 == some (.ptr 0 960) &&
    w1553.S3.reg .r15 == some (.ptr 0 416) && loadSym w1553.S3.mem 0 24 8 == .retAddr &&
    writesWithin w1553.S3 [(0, 24, 32)] && w1553.S3.regions == [1424] &&
    keeps w1553.S4 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1553.S4.reg .rbx == some (.ptr 0 432) && w1553.S4.reg .rdi == some (.load 0 40 8) &&
    w1553.S4.reg .rsp == some (.ptr 0 24) && w1553.S4.reg .r12 == some (.ptr 0 960) &&
    w1553.S4.reg .r15 == some (.ptr 0 416) && loadSym w1553.S4.mem 0 24 8 == .retAddr &&
    writesWithin w1553.S4 [(0, 24, 32)] && w1553.S4.regions == [1424]) = true := by
  decide +kernel

theorem w1557_ok : (keeps w1557.S0 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1557.S0.reg .rbx == some (.ptr 0 432) && w1557.S0.reg .rdi == some (.ptr 0 288) &&
    w1557.S0.reg .rsp == some (.ptr 0 24) && w1557.S0.reg .r12 == some (.ptr 0 960) &&
    w1557.S0.reg .r15 == some (.ptr 0 416) && loadSym w1557.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1557.S0 [(0, 24, 32)] && w1557.S0.regions == [1424] &&
    keeps w1557.S1 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1557.S1.reg .rbx == some (.ptr 0 432) && w1557.S1.reg .rdi == some (.ptr 0 288) &&
    w1557.S1.reg .rsp == some (.ptr 0 24) && w1557.S1.reg .r12 == some (.ptr 0 960) &&
    w1557.S1.reg .r15 == some (.ptr 0 416) && loadSym w1557.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1557.S1 [(0, 24, 32)] && w1557.S1.regions == [1424] &&
    keeps w1557.S2 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1557.S2.reg .rbx == some (.ptr 0 432) && w1557.S2.reg .rdi == some (.load 0 320 8) &&
    w1557.S2.reg .rsp == some (.ptr 0 24) && w1557.S2.reg .r12 == some (.ptr 0 960) &&
    w1557.S2.reg .r15 == some (.ptr 0 416) && loadSym w1557.S2.mem 0 24 8 == .retAddr &&
    writesWithin w1557.S2 [(0, 24, 32)] && w1557.S2.regions == [1424] &&
    keeps w1557.S3 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1557.S3.reg .rbx == some (.ptr 0 432) && w1557.S3.reg .rdi == some (.load 0 232 8) &&
    w1557.S3.reg .rsp == some (.ptr 0 24) && w1557.S3.reg .r12 == some (.ptr 0 960) &&
    w1557.S3.reg .r15 == some (.ptr 0 416) && loadSym w1557.S3.mem 0 24 8 == .retAddr &&
    writesWithin w1557.S3 [(0, 24, 32)] && w1557.S3.regions == [1424]) = true := by
  decide +kernel

theorem w1562_ok : (keeps w1562.S0 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1562.S0.reg .rbx == some (.ptr 0 432) && w1562.S0.reg .rdi == some (.ptr 0 288) &&
    w1562.S0.reg .rsp == some (.ptr 0 24) && w1562.S0.reg .r12 == some (.ptr 0 960) &&
    w1562.S0.reg .r15 == some (.ptr 0 416) && loadSym w1562.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1562.S0 [(0, 24, 32)] && w1562.S0.regions == [1424] &&
    keeps w1562.S1 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1562.S1.reg .rbx == some (.ptr 0 432) && w1562.S1.reg .rdi == some (.ptr 0 288) &&
    w1562.S1.reg .rsp == some (.ptr 0 24) && w1562.S1.reg .r12 == some (.ptr 0 960) &&
    w1562.S1.reg .r15 == some (.ptr 0 416) && loadSym w1562.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1562.S1 [(0, 24, 32)] && w1562.S1.regions == [1424] &&
    keeps w1562.S2 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14] &&
    w1562.S2.reg .rbx == some (.ptr 0 432) && w1562.S2.reg .rdi == some (.load 0 320 8) &&
    w1562.S2.reg .rsp == some (.ptr 0 24) && w1562.S2.reg .r12 == some (.ptr 0 960) &&
    w1562.S2.reg .r15 == some (.ptr 0 416) && loadSym w1562.S2.mem 0 24 8 == .retAddr &&
    writesWithin w1562.S2 [(0, 24, 32)] && w1562.S2.regions == [1424]) = true := by
  decide +kernel

theorem w1570_ok : (csOk w1570.S0 && keeps w1570.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w1570.S0.reg .rdi == some (.ptr 0 288) && w1570.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w1570.S0.mem 0 24 8 == .retAddr && writesWithin w1570.S0 [(0, 24, 32)] &&
    w1570.S0.regions == [1424]) = true := by
  decide +kernel

theorem w1573_ok : (keeps w1573.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r14] &&
    w1573.S0.reg .rax == some (.lit 0) && w1573.S0.reg .rbx == some (.lit 0) &&
    w1573.S0.reg .rbp == some (.load 0 136 8) && w1573.S0.reg .rsp == some (.ptr 0 32) &&
    w1573.S0.reg .r12 == some (.load 0 152 8) && w1573.S0.reg .r13 == some (.load 0 192 8) &&
    w1573.S0.reg .r15 == some (.load 0 64 8) && w1573.S0.mem == [] && w1573.S0.regions == [1424]) = true := by
  decide +kernel

theorem w1580_ok : (keeps w1580.S0 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1580.S0.reg .rax == some (.lit 1) && w1580.S0.reg .rbx == some (.bin .merge .W8 (.reg .rbx) (.lit 1)) &&
    w1580.S0.reg .rsp == some (.ptr 0 32) && w1580.S0.reg .r14 == some (.bin .add .W64 (.lit 704) (.bin .add .W64 (.ptr
    0 32) (.bin .shl .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 5)))) && w1580.S0.mem
    == [] && w1580.S0.regions == [1424, 88] && keeps w1580.S1 [.rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15]
    && w1580.S1.reg .rax == some (.lit 1) && w1580.S1.reg .rbx == some (.load 0 344 8) && w1580.S1.reg .rsi == some
    (.load 0 352 8) && w1580.S1.reg .rdi == some (.load 0 344 8) && w1580.S1.reg .rsp == some (.ptr 0 24) &&
    w1580.S1.reg .r14 == some (.load 0 80 8) && loadSym w1580.S1.mem 0 24 8 == .retAddr && writesWithin w1580.S1 [(0,
    24, 32)] && w1580.S1.regions == [1424, 88] && keeps w1580.S2 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12,
    .r13, .r15] && w1580.S2.reg .rax == some (.lit 1) && w1580.S2.reg .rbx == some (.bin .merge .W8 (.reg .rbx) (.lit
    1)) && w1580.S2.reg .rdi == some (.load 0 592 8) && w1580.S2.reg .rsp == some (.ptr 0 24) && w1580.S2.reg .r14 ==
    some (.load 0 80 8) && loadSym w1580.S2.mem 0 24 8 == .retAddr && writesWithin w1580.S2 [(0, 24, 32)] &&
    w1580.S2.regions == [1424, 88] && keeps w1580.S3 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1580.S3.reg .rax == some (.lit 1) && w1580.S3.reg .rbx == some (.bin .merge .W8 (.reg .rbx) (.lit 1)) &&
    w1580.S3.reg .rdi == some (.reg .rbp) && w1580.S3.reg .rsp == some (.ptr 0 24) && w1580.S3.reg .r14 == some (.bin
    .add .W64 (.lit 704) (.bin .add .W64 (.ptr 0 32) (.bin .shl .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg
    .rax) (.lit 2))) (.lit 5)))) && loadSym w1580.S3.mem 0 24 8 == .retAddr && writesWithin w1580.S3 [(0, 24, 32)] &&
    w1580.S3.regions == [1424, 88] && keeps w1580.S4 [.rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13,
    .r15] && w1580.S4.reg .rax == some (.bin .shl .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit
    2))) (.lit 5)) && w1580.S4.reg .rdi == some (.load 1 80 8) && w1580.S4.reg .rsp == some (.ptr 0 24) && w1580.S4.reg
    .r14 == some (.bin .add .W64 (.lit 704) (.bin .add .W64 (.ptr 0 32) (.bin .shl .W64 (.bin .add .W64 (.reg .rax)
    (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 5)))) && loadSym w1580.S4.mem 0 24 8 == .retAddr && writesWithin
    w1580.S4 [(0, 24, 32)] && w1580.S4.regions == [1424, 88] && keeps w1580.S5 [.rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9,
    .r10, .r11, .r12, .r13, .r15] && w1580.S5.reg .rax == some (.bin .shl .W64 (.bin .add .W64 (.reg .rax) (.bin .mul
    .W64 (.reg .rax) (.lit 2))) (.lit 5)) && w1580.S5.reg .rdi == some (.load 1 56 8) && w1580.S5.reg .rsp == some (.ptr
    0 24) && w1580.S5.reg .r14 == some (.bin .add .W64 (.lit 704) (.bin .add .W64 (.ptr 0 32) (.bin .shl .W64 (.bin .add
    .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 5)))) && loadSym w1580.S5.mem 0 24 8 == .retAddr &&
    writesWithin w1580.S5 [(0, 24, 32)] && w1580.S5.regions == [1424, 88] && keeps w1580.S6 [.rbx, .rcx, .rdx, .rsi,
    .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] && w1580.S6.reg .rax == some (.bin .shl .W64 (.bin .add .W64 (.reg
    .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 5)) && w1580.S6.reg .rdi == some (.load 1 32 8) && w1580.S6.reg
    .rsp == some (.ptr 0 24) && w1580.S6.reg .r14 == some (.bin .add .W64 (.lit 704) (.bin .add .W64 (.ptr 0 32) (.bin
    .shl .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 5)))) && loadSym w1580.S6.mem 0
    24 8 == .retAddr && writesWithin w1580.S6 [(0, 24, 32)] && w1580.S6.regions == [1424, 88] && keeps w1580.S7 [.rbx,
    .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15]) = true := by
  decide +kernel

theorem w1580_ok_2 : (w1580.S7.reg .rax == some (.bin .shl .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax)
    (.lit 2))) (.lit 5)) && w1580.S7.reg .rdi == some (.load 1 8 8) && w1580.S7.reg .rsp == some (.ptr 0 24) &&
    w1580.S7.reg .r14 == some (.bin .add .W64 (.lit 704) (.bin .add .W64 (.ptr 0 32) (.bin .shl .W64 (.bin .add .W64
    (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 5)))) && loadSym w1580.S7.mem 0 24 8 == .retAddr &&
    writesWithin w1580.S7 [(0, 24, 32)] && w1580.S7.regions == [1424, 88]) = true := by
  decide +kernel

theorem w1590_ok : (keeps w1590.S0 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1590.S0.reg .rax == some (.lit 1) && w1590.S0.reg .rbx == some (.bin .merge .W8 (.reg .rbx) (.lit 1)) &&
    w1590.S0.reg .rsp == some (.ptr 0 32) && w1590.S0.mem == [] && w1590.S0.regions == [1424, 88] &&
    keeps w1590.S1 [.rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1590.S1.reg .rax == some (.lit 1) && w1590.S1.reg .rbx == some (.load 0 344 8) &&
    w1590.S1.reg .rsi == some (.load 0 352 8) && w1590.S1.reg .rdi == some (.load 0 344 8) &&
    w1590.S1.reg .rsp == some (.ptr 0 24) && w1590.S1.reg .r14 == some (.load 0 80 8) &&
    loadSym w1590.S1.mem 0 24 8 == .retAddr && writesWithin w1590.S1 [(0, 24, 32)] &&
    w1590.S1.regions == [1424, 88] &&
    keeps w1590.S2 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1590.S2.reg .rax == some (.lit 1) && w1590.S2.reg .rbx == some (.bin .merge .W8 (.reg .rbx) (.lit 1)) &&
    w1590.S2.reg .rdi == some (.load 0 592 8) && w1590.S2.reg .rsp == some (.ptr 0 24) &&
    w1590.S2.reg .r14 == some (.load 0 80 8) && loadSym w1590.S2.mem 0 24 8 == .retAddr &&
    writesWithin w1590.S2 [(0, 24, 32)] && w1590.S2.regions == [1424, 88] &&
    keeps w1590.S3 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1590.S3.reg .rax == some (.lit 1) && w1590.S3.reg .rbx == some (.bin .merge .W8 (.reg .rbx) (.lit 1)) &&
    w1590.S3.reg .rdi == some (.reg .rbp) && w1590.S3.reg .rsp == some (.ptr 0 24) &&
    loadSym w1590.S3.mem 0 24 8 == .retAddr && writesWithin w1590.S3 [(0, 24, 32)] &&
    w1590.S3.regions == [1424, 88] && csOk w1590.S4 &&
    keeps w1590.S4 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1590.S4.reg .rdi == some (.load 1 80 8) &&
    w1590.S4.reg .rsp == some (.ptr 0 24) && loadSym w1590.S4.mem 0 24 8 == .retAddr &&
    writesWithin w1590.S4 [(0, 24, 32)] && w1590.S4.regions == [1424, 88] && csOk w1590.S5 &&
    keeps w1590.S5 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1590.S5.reg .rdi == some (.load 1 56 8) &&
    w1590.S5.reg .rsp == some (.ptr 0 24) && loadSym w1590.S5.mem 0 24 8 == .retAddr &&
    writesWithin w1590.S5 [(0, 24, 32)] && w1590.S5.regions == [1424, 88] && csOk w1590.S6 &&
    keeps w1590.S6 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1590.S6.reg .rdi == some (.load 1 32 8) &&
    w1590.S6.reg .rsp == some (.ptr 0 24) && loadSym w1590.S6.mem 0 24 8 == .retAddr &&
    writesWithin w1590.S6 [(0, 24, 32)] && w1590.S6.regions == [1424, 88]) = true := by
  decide +kernel

theorem w1596_ok : (keeps w1596.S0 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1596.S0.reg .rax == some (.lit 1) && w1596.S0.reg .rbx == some (.bin .merge .W8 (.reg .rbx) (.lit 1)) &&
    w1596.S0.reg .rsp == some (.ptr 0 32) && w1596.S0.mem == [] && w1596.S0.regions == [1424, 88] &&
    keeps w1596.S1 [.rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1596.S1.reg .rax == some (.lit 1) && w1596.S1.reg .rbx == some (.load 0 344 8) &&
    w1596.S1.reg .rsi == some (.load 0 352 8) && w1596.S1.reg .rdi == some (.load 0 344 8) &&
    w1596.S1.reg .rsp == some (.ptr 0 24) && w1596.S1.reg .r14 == some (.load 0 80 8) &&
    loadSym w1596.S1.mem 0 24 8 == .retAddr && writesWithin w1596.S1 [(0, 24, 32)] &&
    w1596.S1.regions == [1424, 88] &&
    keeps w1596.S2 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1596.S2.reg .rax == some (.lit 1) && w1596.S2.reg .rbx == some (.bin .merge .W8 (.reg .rbx) (.lit 1)) &&
    w1596.S2.reg .rdi == some (.load 0 592 8) && w1596.S2.reg .rsp == some (.ptr 0 24) &&
    w1596.S2.reg .r14 == some (.load 0 80 8) && loadSym w1596.S2.mem 0 24 8 == .retAddr &&
    writesWithin w1596.S2 [(0, 24, 32)] && w1596.S2.regions == [1424, 88] &&
    keeps w1596.S3 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1596.S3.reg .rax == some (.lit 1) && w1596.S3.reg .rbx == some (.bin .merge .W8 (.reg .rbx) (.lit 1)) &&
    w1596.S3.reg .rdi == some (.reg .rbp) && w1596.S3.reg .rsp == some (.ptr 0 24) &&
    loadSym w1596.S3.mem 0 24 8 == .retAddr && writesWithin w1596.S3 [(0, 24, 32)] &&
    w1596.S3.regions == [1424, 88] && csOk w1596.S4 &&
    keeps w1596.S4 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1596.S4.reg .rdi == some (.load 1 80 8) &&
    w1596.S4.reg .rsp == some (.ptr 0 24) && loadSym w1596.S4.mem 0 24 8 == .retAddr &&
    writesWithin w1596.S4 [(0, 24, 32)] && w1596.S4.regions == [1424, 88] && csOk w1596.S5 &&
    keeps w1596.S5 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1596.S5.reg .rdi == some (.load 1 56 8) &&
    w1596.S5.reg .rsp == some (.ptr 0 24) && loadSym w1596.S5.mem 0 24 8 == .retAddr &&
    writesWithin w1596.S5 [(0, 24, 32)] && w1596.S5.regions == [1424, 88]) = true := by
  decide +kernel

theorem w1602_ok : (keeps w1602.S0 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1602.S0.reg .rax == some (.lit 1) && w1602.S0.reg .rbx == some (.bin .merge .W8 (.reg .rbx) (.lit 1)) &&
    w1602.S0.reg .rsp == some (.ptr 0 32) && w1602.S0.mem == [] && w1602.S0.regions == [1424, 88] &&
    keeps w1602.S1 [.rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1602.S1.reg .rax == some (.lit 1) && w1602.S1.reg .rbx == some (.load 0 344 8) &&
    w1602.S1.reg .rsi == some (.load 0 352 8) && w1602.S1.reg .rdi == some (.load 0 344 8) &&
    w1602.S1.reg .rsp == some (.ptr 0 24) && w1602.S1.reg .r14 == some (.load 0 80 8) &&
    loadSym w1602.S1.mem 0 24 8 == .retAddr && writesWithin w1602.S1 [(0, 24, 32)] &&
    w1602.S1.regions == [1424, 88] &&
    keeps w1602.S2 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1602.S2.reg .rax == some (.lit 1) && w1602.S2.reg .rbx == some (.bin .merge .W8 (.reg .rbx) (.lit 1)) &&
    w1602.S2.reg .rdi == some (.load 0 592 8) && w1602.S2.reg .rsp == some (.ptr 0 24) &&
    w1602.S2.reg .r14 == some (.load 0 80 8) && loadSym w1602.S2.mem 0 24 8 == .retAddr &&
    writesWithin w1602.S2 [(0, 24, 32)] && w1602.S2.regions == [1424, 88] &&
    keeps w1602.S3 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1602.S3.reg .rax == some (.lit 1) && w1602.S3.reg .rbx == some (.bin .merge .W8 (.reg .rbx) (.lit 1)) &&
    w1602.S3.reg .rdi == some (.reg .rbp) && w1602.S3.reg .rsp == some (.ptr 0 24) &&
    loadSym w1602.S3.mem 0 24 8 == .retAddr && writesWithin w1602.S3 [(0, 24, 32)] &&
    w1602.S3.regions == [1424, 88] && csOk w1602.S4 &&
    keeps w1602.S4 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w1602.S4.reg .rdi == some (.load 1 80 8) &&
    w1602.S4.reg .rsp == some (.ptr 0 24) && loadSym w1602.S4.mem 0 24 8 == .retAddr &&
    writesWithin w1602.S4 [(0, 24, 32)] && w1602.S4.regions == [1424, 88]) = true := by
  decide +kernel

theorem w1608_ok : (keeps w1608.S0 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1608.S0.reg .rax == some (.lit 1) && w1608.S0.reg .rbx == some (.bin .merge .W8 (.reg .rbx) (.lit 1)) &&
    w1608.S0.reg .rsp == some (.ptr 0 32) && w1608.S0.mem == [] && w1608.S0.regions == [1424] &&
    keeps w1608.S1 [.rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1608.S1.reg .rax == some (.lit 1) && w1608.S1.reg .rbx == some (.load 0 344 8) &&
    w1608.S1.reg .rsi == some (.load 0 352 8) && w1608.S1.reg .rdi == some (.load 0 344 8) &&
    w1608.S1.reg .rsp == some (.ptr 0 24) && w1608.S1.reg .r14 == some (.load 0 80 8) &&
    loadSym w1608.S1.mem 0 24 8 == .retAddr && writesWithin w1608.S1 [(0, 24, 32)] && w1608.S1.regions == [1424] &&
    keeps w1608.S2 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1608.S2.reg .rax == some (.lit 1) && w1608.S2.reg .rbx == some (.bin .merge .W8 (.reg .rbx) (.lit 1)) &&
    w1608.S2.reg .rdi == some (.load 0 592 8) && w1608.S2.reg .rsp == some (.ptr 0 24) &&
    w1608.S2.reg .r14 == some (.load 0 80 8) && loadSym w1608.S2.mem 0 24 8 == .retAddr &&
    writesWithin w1608.S2 [(0, 24, 32)] && w1608.S2.regions == [1424] &&
    keeps w1608.S3 [.rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1608.S3.reg .rax == some (.lit 1) && w1608.S3.reg .rbx == some (.bin .merge .W8 (.reg .rbx) (.lit 1)) &&
    w1608.S3.reg .rdi == some (.reg .rbp) && w1608.S3.reg .rsp == some (.ptr 0 24) &&
    loadSym w1608.S3.mem 0 24 8 == .retAddr && writesWithin w1608.S3 [(0, 24, 32)] &&
    w1608.S3.regions == [1424]) = true := by
  decide +kernel

theorem w1619_ok : (keeps w1619.S0 [.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1619.S0.reg .rbx == some (.load 0 344 8) && w1619.S0.reg .rsi == some (.load 0 352 8) &&
    w1619.S0.reg .rdi == some (.load 0 344 8) && w1619.S0.reg .rsp == some (.ptr 0 24) &&
    w1619.S0.reg .r14 == some (.load 0 80 8) && loadSym w1619.S0.mem 0 24 8 == .retAddr &&
    writesWithin w1619.S0 [(0, 24, 32)] && w1619.S0.regions == [1424] &&
    keeps w1619.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w1619.S1.reg .rdi == some (.load 0 592 8) && w1619.S1.reg .rsp == some (.ptr 0 24) &&
    w1619.S1.reg .r14 == some (.load 0 80 8) && loadSym w1619.S1.mem 0 24 8 == .retAddr &&
    writesWithin w1619.S1 [(0, 24, 32)] && w1619.S1.regions == [1424]) = true := by
  decide +kernel

theorem w1626_ok : (keeps w1626.S0 [.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w1626.S0.reg .rbx == some (.load 0 344 8) && w1626.S0.reg .rsi == some (.load 0 352 8) &&
    w1626.S0.reg .rdi == some (.load 0 344 8) && w1626.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w1626.S0.mem 0 24 8 == .retAddr && writesWithin w1626.S0 [(0, 24, 32)] &&
    w1626.S0.regions == [1424]) = true := by
  decide +kernel

end

end X86.Pilot.NodeAggWalks
