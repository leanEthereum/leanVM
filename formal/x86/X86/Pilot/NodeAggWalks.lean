module

public import X86.Spec.Kit
public import X86.Code.F.Node_aggregate_with_457a6d33
public meta import X86.Code.F.Node_aggregate_with_457a6d33
public meta import X86.Sym

/-!
# The walks of `Node_aggregate_with`, generated

Written by `scripts/walkgen.py Node_aggregate_with --cuts 28 --args-top 16`: the stack region taken 16 bytes past the
return address (the stack argument `log_inv_rate` at `RSP + 8` of the entry), the error exits' common tail (28) a
cut, so every error path ends there; checks of more than sixty conjuncts split (`wI_ok_2`, ...). Walk `wI` starts at
directive `I`; the cuts are the loop heads and the joins. Region 0 is the stack: 1424 bytes, the return address at
1400, RSP at its offset in each walk. Further regions are the aliases each walk's accesses need; `S81`'s two terms
for child `i` are one region (the generated draft had two overlapping ones), its facts (`w81_ok`) written by hand.
-/

namespace X86.Pilot.NodeAggWalks

open X86.Sym X86.Code.F.Node_aggregate_with_457a6d33

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry; regions 1 at `.reg .rdi`, 2 at `.reg .rsi`. -/
def S0 : SState := (((init [1424, 32, 128] [(.rsp, .ptr 0 1400)]).withAlign 0 4).withAlias (.reg .rdi) 1 0).withAlias
    (.reg .rsi) 2 0
/-- Walk `w28` from directive 28, `.LNode_aggregate_with_457a6d33_162:`; regions 1 at `.reg .r14`, 2 at `.reg .r15`. -/
def S28 : SState := (((init [1424, 16, 16] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r14) 1 0).withAlias
    (.reg .r15) 2 0
/-- Walk `w33` from directive 33, `.LNode_aggregate_with_457a6d33_164:`; regions 1 at `.reg .r15`. -/
def S33 : SState := ((init [1424, 16] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r15) 1 0
/-- Walk `w38` from directive 38, `.LNode_aggregate_with_457a6d33_166:`. -/
def S38 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w56` from directive 56, `.LNode_aggregate_with_457a6d33_4:`; regions 1 at `.reg .rcx`, 2 at `.reg .r13`. -/
def S56 : SState := (((init [1424, 112, 16] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .rcx) 1 0).withAlias
    (.reg .r13) 2 0
/-- Walk `w81` from directive 81, `.LNode_aggregate_with_457a6d33_9:`; regions 1 at `.bin .add .W64 (.reg .rdx) (.reg
.rax)`, 2 at `.bin .add .W64 (.reg .rdx) (.bin .shl .W64 (.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.reg
.r12) (.lit 4))) (.lit 5))`. -/
def S81 : SState := (((init [1424, 81] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .rdx)
    (.reg .rax)) 1 0).withAlias (.bin .add .W64 (.reg .rdx) (.bin .shl .W64 (.bin .add .W64 (.reg .r12) (.bin .mul
    .W64 (.reg .r12) (.lit 4))) (.lit 5))) 1 0
/-- Walk `w127` from directive 127, `testq %rax, %rax`. -/
def S127 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w141` from directive 141, `.LNode_aggregate_with_457a6d33_16:`. -/
def S141 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 736)]).withAlign 0 4
/-- Walk `w146` from directive 146, `vmovups 704(%rsp), %ymm0`; regions 1 at `.bin .add .W64 (.reg .r13) (.reg
.rbx)`. -/
def S146 : SState := ((init [1424, 48] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 736)]).withAlign 0 4).withAlias (.bin .add
    .W64 (.reg .r13) (.reg .rbx)) 1 0
/-- Walk `w174` from directive 174, `.LNode_aggregate_with_457a6d33_20:`; regions 1 at `.reg .r15`. -/
def S174 : SState := ((init [1424, 24] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 736)]).withAlign 0 4).withAlias (.reg .r15) 1
    0
/-- Walk `w180` from directive 180, `.LNode_aggregate_with_457a6d33_22:`; regions 1 at `.bin .add .W64 (.reg .rcx) (.reg
.r8)`. -/
def S180 : SState := ((init [1424, 24] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 736)]).withAlign 0 4).withAlias (.bin .add
    .W64 (.reg .rcx) (.reg .r8)) 1 0
/-- Walk `w187` from directive 187, `.LNode_aggregate_with_457a6d33_24:`. -/
def S187 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 736)]).withAlign 0 4
/-- Walk `w193` from directive 193, `.LNode_aggregate_with_457a6d33_28:`; regions 1 at `.reg .r13`. -/
def S193 : SState := ((init [1424, 16] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 736)]).withAlign 0 4).withAlias (.reg .r13) 1
    0
/-- Walk `w198` from directive 198, `.LNode_aggregate_with_457a6d33_30:`; regions 1 at `.bin .add .W64 (.reg .r9) (.reg
.r11)` -64, 2 at `.reg .r13`. -/
def S198 : SState := (((init [1424, 65, 16] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 736)]).withAlign 0 4).withAlias (.bin
    .add .W64 (.reg .r9) (.reg .r11)) 1 64).withAlias (.reg .r13) 2 0
/-- Walk `w227` from directive 227, `cmpq $0, 304(%rsp)`. -/
def S227 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 736)]).withAlign 0 4
/-- Walk `w231` from directive 231, `jmp .LNode_aggregate_with_457a6d33_162`. -/
def S231 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 736)]).withAlign 0 4
/-- Walk `w252` from directive 252, `movq %rbx, %rdx`. -/
def S252 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 736)]).withAlign 0 4
/-- Walk `w273` from directive 273, `movq %rbx, %rdi`; regions 1 at `.load 0 80 8`. -/
def S273 : SState := ((init [1424, 24] [(.r14, .ptr 0 960), (.rsp, .ptr 0 32), (.rbp, .ptr 0 736)]).withAlign 0
    4).withAlias (.load 0 80 8) 1 0
/-- Walk `w287` from directive 287, `.LNode_aggregate_with_457a6d33_43:`; regions 1 at `.reg .r15` -32, 2 at `.reg .rdx`, 3
at `.reg .r8`. -/
def S287 : SState := ((((init [1424, 64, 64, 24] [(.r14, .ptr 0 960), (.rax, .ptr 0 768), (.rcx, .ptr 0 432), (.rsp,
    .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r15) 1 32).withAlias (.reg .rdx) 2 0).withAlias (.reg .r8) 3 0
/-- Walk `w332` from directive 332, `movq %r14, %rcx`. -/
def S332 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w349` from directive 349, `movq 8(%r14), %rdi`. -/
def S349 : SState := (init [1424] [(.r14, .ptr 0 960), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w362` from directive 362, `.LNode_aggregate_with_457a6d33_51:`; regions 1 at `.reg .r15` -32, 2 at `.reg .rdx`. -/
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
/-- Walk `w504` from directive 504, `.LNode_aggregate_with_457a6d33_59:`; regions 1 at `.load 0 112 8`. -/
def S504 : SState := ((init [1424, 32] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 112 8) 1 0
/-- Walk `w511` from directive 511, `.LNode_aggregate_with_457a6d33_61:`; regions 1 at `.load 0 112 8`. -/
def S511 : SState := ((init [1424, 32] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 112 8) 1 0
/-- Walk `w516` from directive 516, `.LNode_aggregate_with_457a6d33_63:`; regions 1 at `.load 0 112 8`. -/
def S516 : SState := ((init [1424, 32] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 112 8) 1 0
/-- Walk `w521` from directive 521, `.LNode_aggregate_with_457a6d33_64:`; regions 1 at `.load 0 112 8`. -/
def S521 : SState := ((init [1424, 32] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 112 8) 1 0
/-- Walk `w551` from directive 551, `testq %rax, %rax`. -/
def S551 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w564` from directive 564, `.LNode_aggregate_with_457a6d33_76:`; regions 1 at `.bin .add .W64 (.reg .rsi) (.bin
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
/-- Walk `w600` from directive 600, `.LNode_aggregate_with_457a6d33_79:`; regions 1 at `.bin .add .W64 (.load 0 232 8)
(.bin .shl .W64 (.reg .rbx) (.lit 5))`, 2 at `.bin .add .W64 (.load 0 104 8) (.reg .rbp)`, 3 at `.bin .add
.W64 (.load 0 296 8) (.reg .rbp)`. -/
def S600 : SState := ((((init [1424, 32, 40, 80] [(.r14, .ptr 0 416), (.rsp, .ptr 0 32)]).withAlign 0 4).withAlias
    (.bin .add .W64 (.load 0 232 8) (.bin .shl .W64 (.reg .rbx) (.lit 5))) 1 0).withAlias (.bin .add .W64 (.load 0 104
    8) (.reg .rbp)) 2 0).withAlias (.bin .add .W64 (.load 0 296 8) (.reg .rbp)) 3 0
/-- Walk `w615` from directive 615, `movq 264(%rsp), %rax`; regions 1 at `.bin .add .W64 (.load 0 296 8) (.reg
.rbp)`. -/
def S615 : SState := ((init [1424, 80] [(.r14, .ptr 0 416), (.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add
    .W64 (.load 0 296 8) (.reg .rbp)) 1 0
/-- Walk `w631` from directive 631, `.LNode_aggregate_with_457a6d33_83:`; regions 1 at `.bin .add .W64 (.load 0 296 8)
(.reg .rbp)`. -/
def S631 : SState := ((init [1424, 80] [(.rbx, .ptr 0 312), (.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add
    .W64 (.load 0 296 8) (.reg .rbp)) 1 0
/-- Walk `w647` from directive 647, `.LNode_aggregate_with_457a6d33_85:`. -/
def S647 : SState := (init [1424] [(.rbx, .ptr 0 312), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w653` from directive 653, `movq 296(%rsp), %rbx`; regions 1 at `.load 0 216 8`. -/
def S653 : SState := ((init [1424, 24] [(.rbx, .ptr 0 312), (.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 216
    8) 1 0
/-- Walk `w663` from directive 663, `.LNode_aggregate_with_457a6d33_87:`; regions 1 at `.load 0 216 8`. -/
def S663 : SState := ((init [1424, 24] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 216 8) 1 0
/-- Walk `w671` from directive 671, `.LNode_aggregate_with_457a6d33_89:`; regions 1 at `.load 0 216 8`. -/
def S671 : SState := ((init [1424, 24] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.load 0 216 8) 1 0
/-- Walk `w712` from directive 712, `movq 96(%rsp), %rsi`. -/
def S712 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w758` from directive 758, `movq %rbp, 920(%rsp)`. -/
def S758 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w764` from directive 764, `.LNode_aggregate_with_457a6d33_96:`; regions 1 at `.reg .rax`, 2 at `.load 0 112 8`. -/
def S764 : SState := (((init [1424, 80, 32] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .rax) 1 0).withAlias
    (.load 0 112 8) 2 0
/-- Walk `w780` from directive 780, `cmpq $0, 192(%rsp)`. -/
def S780 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w784` from directive 784, `jmp .LNode_aggregate_with_457a6d33_194`. -/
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
/-- Walk `w860` from directive 860, `movl $.Lanon.d34707add1c3, %esi`. -/
def S860 : SState := (init [1424] [(.r13, .ptr 0 416), (.rbx, .ptr 0 960), (.rsp, .ptr 0 32), (.rbp, .ptr 0
    160)]).withAlign 0 4
/-- Walk `w865` from directive 865, `.LNode_aggregate_with_457a6d33_102:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.reg
.r15)`. -/
def S865 : SState := ((init [1424, 728] [(.r13, .ptr 0 416), (.rsp, .ptr 0 32), (.rbp, .ptr 0 160)]).withAlign 0
    4).withAlias (.bin .add .W64 (.ptr 0 32) (.reg .r15)) 1 0
/-- Walk `w871` from directive 871, `movl $.Lanon.bc467d9ab8a0, %esi`. -/
def S871 : SState := (init [1424] [(.r13, .ptr 0 416), (.rsp, .ptr 0 32), (.rbp, .ptr 0 160)]).withAlign 0 4
/-- Walk `w876` from directive 876, `movq 720(%rsp,%r15), %r14`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.reg
.r15)`. -/
def S876 : SState := ((init [1424, 728] [(.r13, .ptr 0 416), (.rsp, .ptr 0 32), (.rbp, .ptr 0 160)]).withAlign 0
    4).withAlias (.bin .add .W64 (.ptr 0 32) (.reg .r15)) 1 0
/-- Walk `w881` from directive 881, `.LNode_aggregate_with_457a6d33_182:`. -/
def S881 : SState := (init [1424] [(.r13, .ptr 0 416), (.rsp, .ptr 0 32), (.rbp, .ptr 0 160)]).withAlign 0 4
/-- Walk `w885` from directive 885, `movl $.Lanon.f3084665cd0b, %esi`. -/
def S885 : SState := (init [1424] [(.r13, .ptr 0 416), (.rsp, .ptr 0 32), (.rbp, .ptr 0 160)]).withAlign 0 4
/-- Walk `w890` from directive 890, `movq %rbx, %rsi`. -/
def S890 : SState := (init [1424] [(.r13, .ptr 0 416), (.rsp, .ptr 0 32), (.rbp, .ptr 0 160)]).withAlign 0 4
/-- Walk `w900` from directive 900, `.LNode_aggregate_with_457a6d33_106:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.reg
.r14)`. -/
def S900 : SState := ((init [1424, 752] [(.r13, .ptr 0 416), (.rsp, .ptr 0 32), (.rbp, .ptr 0 160)]).withAlign 0
    4).withAlias (.bin .add .W64 (.ptr 0 32) (.reg .r14)) 1 0
/-- Walk `w906` from directive 906, `.LNode_aggregate_with_457a6d33_108:`. -/
def S906 : SState := (init [1424] [(.r13, .ptr 0 416), (.rsp, .ptr 0 32), (.rbp, .ptr 0 160)]).withAlign 0 4
/-- Walk `w910` from directive 910, `movl $.Lanon.465fd791fff1, %esi`. -/
def S910 : SState := (init [1424] [(.r13, .ptr 0 416), (.rsp, .ptr 0 32), (.rbp, .ptr 0 160)]).withAlign 0 4
/-- Walk `w915` from directive 915, `movq %rbx, %rsi`. -/
def S915 : SState := (init [1424] [(.r13, .ptr 0 416), (.rsp, .ptr 0 32), (.rbp, .ptr 0 160)]).withAlign 0 4
/-- Walk `w946` from directive 946, `.LNode_aggregate_with_457a6d33_110:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.bin
.mul .W64 (.reg .r15) (.lit 8))`, 2 at `.load 1 416 8`, 3 at `.bin .add .W64 (.lit 800) (.bin .add .W64 (.ptr
0 32) (.reg .rbp))` -8, 4 at `.bin .add .W64 (.ptr 0 496) (.bin .shl .W64 (.reg .r15) (.lit 4))`, 5 at `.bin
.add .W64 (.ptr 0 32) (.reg .rbp)`. -/
def S946 : SState := ((((((init [1424, 424, 24, 16, 16, 792] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add
    .W64 (.ptr 0 32) (.bin .mul .W64 (.reg .r15) (.lit 8))) 1 0).withAlias (.load 1 416 8) 2 0).withAlias (.bin .add
    .W64 (.lit 800) (.bin .add .W64 (.ptr 0 32) (.reg .rbp))) 3 8).withAlias (.bin .add .W64 (.ptr 0 496) (.bin .shl
    .W64 (.reg .r15) (.lit 4))) 4 0).withAlias (.bin .add .W64 (.ptr 0 32) (.reg .rbp)) 5 0
/-- Walk `w967` from directive 967, `.LNode_aggregate_with_457a6d33_113:`. -/
def S967 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 160)]).withAlign 0 4
/-- Walk `w972` from directive 972, `.LNode_aggregate_with_457a6d33_177:`; regions 1 at `.reg .rbx`, 2 at `.reg .rax`. -/
def S972 : SState := (((init [1424, 8, 8] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 160)]).withAlign 0 4).withAlias (.reg
    .rbx) 1 0).withAlias (.reg .rax) 2 0
/-- Walk `w987` from directive 987, `movq 32(%rbx), %rsi`; regions 1 at `.reg .rbx`. -/
def S987 : SState := ((init [1424, 48] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 160)]).withAlign 0 4).withAlias (.reg .rbx) 1
    0
/-- Walk `w991` from directive 991, `movq 16(%rsp), %rsi`. -/
def S991 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 160)]).withAlign 0 4
/-- Walk `w1012` from directive 1012, `.LNode_aggregate_with_457a6d33_116:`. -/
def S1012 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1015` from directive 1015, `.LNode_aggregate_with_457a6d33_117:`; regions 1 at `.reg .rax`. -/
def S1015 : SState := ((init [1424, 8] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .rax) 1 0
/-- Walk `w1032` from directive 1032, `testq %rax, %rax`; regions 1 at `.reg .r15`. -/
def S1032 : SState := ((init [1424, 24] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r15) 1 0
/-- Walk `w1040` from directive 1040, `movq %rax, %r13`; regions 1 at `.reg .r15`. -/
def S1040 : SState := ((init [1424, 48] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r15) 1 0
/-- Walk `w1044` from directive 1044, `movq %r13, (%r14)`; regions 1 at `.reg .r14`. -/
def S1044 : SState := ((init [1424, 32] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r14) 1 0
/-- Walk `w1058` from directive 1058, `xorl %eax, %eax`. -/
def S1058 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1059` from directive 1059, `.LNode_aggregate_with_457a6d33_122:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.bin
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
/-- Walk `w1085` from directive 1085, `movl $.Lanon.bc467d9ab8a0, %esi`. -/
def S1085 : SState := (init [1424] [(.r15, .ptr 0 416), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1090` from directive 1090, `leaq 8(,%r14,8), %rax`. -/
def S1090 : SState := (init [1424] [(.r15, .ptr 0 416), (.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1092` from directive 1092, `.LNode_aggregate_with_457a6d33_168:`; regions 1 at `.reg .rax` -8. -/
def S1092 : SState := ((init [1424, 16] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .rax) 1 8
/-- Walk `w1109` from directive 1109, `shlq $3, %rbx`. -/
def S1109 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1112` from directive 1112, `.LNode_aggregate_with_457a6d33_171:`; regions 1 at `.bin .add .W64 (.load 0 40 8)
(.reg .rbp)`. -/
def S1112 : SState := ((init [1424, 8] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add .W64 (.load 0 40 8)
    (.reg .rbp)) 1 0
/-- Walk `w1123` from directive 1123, `incq %r14`. -/
def S1123 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1132` from directive 1132, `.LNode_aggregate_with_457a6d33_174:`. -/
def S1132 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1153` from directive 1153, `movl $.Lanon.1f5faf64d6c7, %esi`. -/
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
/-- Walk `w1234` from directive 1234, `.LNode_aggregate_with_457a6d33_133:`; regions 1 at `.reg .rbx`. -/
def S1234 : SState := ((init [1424, 40] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .rbx) 1 0
/-- Walk `w1244` from directive 1244, `.LNode_aggregate_with_457a6d33_135:`. -/
def S1244 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1251` from directive 1251, `cmpb $0, 6(%rsp)`. -/
def S1251 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1268` from directive 1268, `addq $16, %rsp`. -/
def S1268 : SState := (init [1424] [(.r14, .ptr 0 1288), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w1276` from directive 1276, `leaq 1280(%rsp), %rcx`. -/
def S1276 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1285` from directive 1285, `testq %r14, %r14`. -/
def S1285 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1289` from directive 1289, `jmp .LNode_aggregate_with_457a6d33_142`. -/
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
/-- Walk `w1474` from directive 1474, `.LNode_aggregate_with_457a6d33_147:`. -/
def S1474 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 1224)]).withAlign 0 4
/-- Walk `w1480` from directive 1480, `.LNode_aggregate_with_457a6d33_149:`. -/
def S1480 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 1224)]).withAlign 0 4
/-- Walk `w1485` from directive 1485, `cmpq $0, 128(%rsp)`. -/
def S1485 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 1224)]).withAlign 0 4
/-- Walk `w1489` from directive 1489, `.LNode_aggregate_with_457a6d33_151:`. -/
def S1489 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 1224)]).withAlign 0 4
/-- Walk `w1494` from directive 1494, `.LNode_aggregate_with_457a6d33_153:`. -/
def S1494 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 1224)]).withAlign 0 4
/-- Walk `w1503` from directive 1503, `.LNode_aggregate_with_457a6d33_154:`. -/
def S1503 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 1224)]).withAlign 0 4
/-- Walk `w1506` from directive 1506, `leaq 704(%rsp), %rdi`. -/
def S1506 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 1224)]).withAlign 0 4
/-- Walk `w1508` from directive 1508, `cmpq $0, 160(%rsp)`. -/
def S1508 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 1224)]).withAlign 0 4
/-- Walk `w1512` from directive 1512, `.LNode_aggregate_with_457a6d33_156:`. -/
def S1512 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 1224)]).withAlign 0 4
/-- Walk `w1517` from directive 1517, `.LNode_aggregate_with_457a6d33_158:`. -/
def S1517 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 1224)]).withAlign 0 4
/-- Walk `w1520` from directive 1520, `movq 32(%rsp), %r15`. -/
def S1520 : SState := (init [1424] [(.rsp, .ptr 0 32), (.rbp, .ptr 0 1224)]).withAlign 0 4
/-- Walk `w1532` from directive 1532, `.LNode_aggregate_with_457a6d33_184:`; regions 1 at `.bin .add .W64 (.ptr 0 32) (.bin
.mul .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 8))`, 2 at `.bin .add .W64
(.lit 336) (.bin .add .W64 (.ptr 0 32) (.bin .mul .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax)
(.lit 2))) (.lit 8)))`. -/
def S1532 : SState := (((init [1424, 344, 16] [(.r12, .ptr 0 960), (.r15, .ptr 0 416), (.rbx, .ptr 0 432), (.rsp, .ptr
    0 32)]).withAlign 0 4).withAlias (.bin .add .W64 (.ptr 0 32) (.bin .mul .W64 (.bin .add .W64 (.reg .rax) (.bin
    .mul .W64 (.reg .rax) (.lit 2))) (.lit 8))) 1 0).withAlias (.bin .add .W64 (.lit 336) (.bin .add .W64 (.ptr 0 32)
    (.bin .mul .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit 8)))) 2 0
/-- Walk `w1540` from directive 1540, `.LNode_aggregate_with_457a6d33_186:`. -/
def S1540 : SState := (init [1424] [(.r12, .ptr 0 960), (.r15, .ptr 0 416), (.rbx, .ptr 0 432), (.rsp, .ptr 0
    32)]).withAlign 0 4
/-- Walk `w1549` from directive 1549, `.LNode_aggregate_with_457a6d33_189:`. -/
def S1549 : SState := (init [1424] [(.r12, .ptr 0 960), (.r15, .ptr 0 416), (.rbx, .ptr 0 432), (.rsp, .ptr 0
    32)]).withAlign 0 4
/-- Walk `w1553` from directive 1553, `cmpq $0, 128(%rsp)`. -/
def S1553 : SState := (init [1424] [(.r12, .ptr 0 960), (.r15, .ptr 0 416), (.rbx, .ptr 0 432), (.rsp, .ptr 0
    32)]).withAlign 0 4
/-- Walk `w1557` from directive 1557, `.LNode_aggregate_with_457a6d33_191:`. -/
def S1557 : SState := (init [1424] [(.r12, .ptr 0 960), (.r15, .ptr 0 416), (.rbx, .ptr 0 432), (.rsp, .ptr 0
    32)]).withAlign 0 4
/-- Walk `w1562` from directive 1562, `.LNode_aggregate_with_457a6d33_193:`. -/
def S1562 : SState := (init [1424] [(.r12, .ptr 0 960), (.r15, .ptr 0 416), (.rbx, .ptr 0 432), (.rsp, .ptr 0
    32)]).withAlign 0 4
/-- Walk `w1570` from directive 1570, `.LNode_aggregate_with_457a6d33_196:`. -/
def S1570 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1573` from directive 1573, `.LNode_aggregate_with_457a6d33_197:`. -/
def S1573 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1580` from directive 1580, `.LNode_aggregate_with_457a6d33_198:`; regions 1 at `.bin .add .W64 (.lit 704) (.bin
.add .W64 (.ptr 0 32) (.bin .shl .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit
5)))`. -/
def S1580 : SState := ((init [1424, 88] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.bin .add .W64 (.lit 704) (.bin
    .add .W64 (.ptr 0 32) (.bin .shl .W64 (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .rax) (.lit 2))) (.lit
    5)))) 1 0
/-- Walk `w1590` from directive 1590, `.LNode_aggregate_with_457a6d33_200:`; regions 1 at `.reg .r14`. -/
def S1590 : SState := ((init [1424, 88] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r14) 1 0
/-- Walk `w1596` from directive 1596, `.LNode_aggregate_with_457a6d33_202:`; regions 1 at `.reg .r14`. -/
def S1596 : SState := ((init [1424, 88] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r14) 1 0
/-- Walk `w1602` from directive 1602, `.LNode_aggregate_with_457a6d33_204:`; regions 1 at `.reg .r14`. -/
def S1602 : SState := ((init [1424, 88] [(.rsp, .ptr 0 32)]).withAlign 0 4).withAlias (.reg .r14) 1 0
/-- Walk `w1608` from directive 1608, `.LNode_aggregate_with_457a6d33_206:`. -/
def S1608 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1619` from directive 1619, `.LNode_aggregate_with_457a6d33_209:`. -/
def S1619 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4
/-- Walk `w1626` from directive 1626, `.LNode_aggregate_with_457a6d33_211:`. -/
def S1626 : SState := (init [1424] [(.rsp, .ptr 0 32)]).withAlign 0 4

sym_walk w0 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 0 S0
sym_walk w28 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 28 S28
sym_walk w33 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 33 S33
sym_walk w38 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 38 S38
sym_walk w56 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 56 S56
sym_walk w81 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906, 946,
    967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 81 S81
sym_walk w127 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 127 S127
sym_walk w141 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 141 S141
sym_walk w146 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 146 S146
sym_walk w174 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 174 S174
sym_walk w180 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 180 S180
sym_walk w187 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 187 S187
sym_walk w193 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 193 S193
sym_walk w198 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 198 S198
sym_walk w227 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 227 S227
sym_walk w231 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 231 S231
sym_walk w252 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 252 S252
sym_walk w273 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 273 S273
sym_walk w287 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 287 S287
sym_walk w332 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 332 S332
sym_walk w349 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 349 S349
sym_walk w362 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 362 S362
sym_walk w398 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 398 S398
sym_walk w432 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 432 S432
sym_walk w487 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 487 S487
sym_walk w504 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 504 S504
sym_walk w511 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 511 S511
sym_walk w516 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 516 S516
sym_walk w521 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 521 S521
sym_walk w551 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 551 S551
sym_walk w564 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 564 S564
sym_walk w574 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 574 S574
sym_walk w579 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 579 S579
sym_walk w587 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 587 S587
sym_walk w595 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 595 S595
sym_walk w600 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 600 S600
sym_walk w615 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 615 S615
sym_walk w631 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 631 S631
sym_walk w647 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 647 S647
sym_walk w653 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 653 S653
sym_walk w663 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 663 S663
sym_walk w671 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 671 S671
sym_walk w712 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 712 S712
sym_walk w758 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 758 S758
sym_walk w764 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 764 S764
sym_walk w780 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 780 S780
sym_walk w784 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 784 S784
sym_walk w794 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 794 S794
sym_walk w799 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 799 S799
sym_walk w802 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 802 S802
sym_walk w805 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 805 S805
sym_walk w808 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 808 S808
sym_walk w811 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 811 S811
sym_walk w814 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 814 S814
sym_walk w817 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 817 S817
sym_walk w821 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 821 S821
sym_walk w851 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 851 S851
sym_walk w856 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 856 S856
sym_walk w860 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 860 S860
sym_walk w865 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 865 S865
sym_walk w871 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 871 S871
sym_walk w876 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 876 S876
sym_walk w881 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 881 S881
sym_walk w885 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 885 S885
sym_walk w890 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 890 S890
sym_walk w900 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 900 S900
sym_walk w906 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 906 S906
sym_walk w910 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 910 S910
sym_walk w915 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 915 S915
sym_walk w946 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 946 S946
sym_walk w967 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 967 S967
sym_walk w972 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 972 S972
sym_walk w987 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 987 S987
sym_walk w991 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 991 S991
sym_walk w1012 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1012 S1012
sym_walk w1015 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1015 S1015
sym_walk w1032 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1032 S1032
sym_walk w1040 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1040 S1040
sym_walk w1044 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1044 S1044
sym_walk w1058 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1058 S1058
sym_walk w1059 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1059 S1059
sym_walk w1085 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1085 S1085
sym_walk w1090 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1090 S1090
sym_walk w1092 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1092 S1092
sym_walk w1109 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1109 S1109
sym_walk w1112 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1112 S1112
sym_walk w1123 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1123 S1123
sym_walk w1132 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1132 S1132
sym_walk w1153 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1153 S1153
sym_walk w1158 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1158 S1158
sym_walk w1168 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1168 S1168
sym_walk w1171 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1171 S1171
sym_walk w1173 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1173 S1173
sym_walk w1188 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1188 S1188
sym_walk w1193 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1193 S1193
sym_walk w1199 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1199 S1199
sym_walk w1214 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1214 S1214
sym_walk w1228 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1228 S1228
sym_walk w1234 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1234 S1234
sym_walk w1244 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1244 S1244
sym_walk w1251 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1251 S1251
sym_walk w1268 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1268 S1268
sym_walk w1276 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1276 S1276
sym_walk w1285 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1285 S1285
sym_walk w1289 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1289 S1289
sym_walk w1294 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1294 S1294
sym_walk w1304 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1304 S1304
sym_walk w1318 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1318 S1318
sym_walk w1330 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1330 S1330
sym_walk w1370 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1370 S1370
sym_walk w1394 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1394 S1394
sym_walk w1398 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1398 S1398
sym_walk w1430 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1430 S1430
sym_walk w1437 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1437 S1437
sym_walk w1474 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1474 S1474
sym_walk w1480 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1480 S1480
sym_walk w1485 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1485 S1485
sym_walk w1489 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1489 S1489
sym_walk w1494 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1494 S1494
sym_walk w1503 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1503 S1503
sym_walk w1506 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1506 S1506
sym_walk w1508 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1508 S1508
sym_walk w1512 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1512 S1512
sym_walk w1517 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1517 S1517
sym_walk w1520 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1520 S1520
sym_walk w1532 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1532 S1532
sym_walk w1540 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1540 S1540
sym_walk w1549 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1549 S1549
sym_walk w1557 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1557 S1557
sym_walk w1562 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1562 S1562
sym_walk w1570 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1570 S1570
sym_walk w1573 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1573 S1573
sym_walk w1580 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1580 S1580
sym_walk w1590 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1590 S1590
sym_walk w1596 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1596 S1596
sym_walk w1602 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1602 S1602
sym_walk w1608 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1608 S1608
sym_walk w1619 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1619 S1619
sym_walk w1626 := run code jumps [28, 56, 81, 141, 174, 180, 187, 193, 198, 287, 362, 564, 764, 865, 881, 900, 906,
    946, 967, 972, 1012, 1015, 1059, 1092, 1112, 1532, 1580] 1626 S1626

theorem w81_s1 : writesWithin w81.S1 [] = true := by
  decide +kernel

/-- `w56`'s turn writes nothing. -/
theorem w56_s2 : writesWithin w56.S2 [] = true := by
  decide +kernel

theorem w141_ok : (keeps w141.S0 [.rax, .rbx, .rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w141.S0.reg .rsi == some (.reg .r15) && w141.S0.reg .rdi == some (.ptr 0 736) &&
    w141.S0.reg .rbp == some (.ptr 0 736) && w141.S0.reg .rsp == some (.ptr 0 24) &&
    loadSym w141.S0.mem 0 24 8 == .retAddr && writesWithin w141.S0 [(0, 24, 32)] &&
    w141.S0.regions == [1424]) = true := by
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

theorem w227_ok : (
    keeps w227.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w227.S0.reg .rbp == some (.ptr 0 736) && w227.S0.reg .rsp == some (.ptr 0 32) && w227.S0.mem == [] &&
    w227.S0.regions == [1424] &&
    keeps w227.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w227.S1.reg .rdi == some (.reg .rbx) && w227.S1.reg .rbp == some (.ptr 0 736) &&
    w227.S1.reg .rsp == some (.ptr 0 24) && loadSym w227.S1.mem 0 24 8 == .retAddr &&
    writesWithin w227.S1 [(0, 24, 32)] && w227.S1.regions == [1424]) = true := by
  decide +kernel

theorem w231_ok : (
    keeps w231.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w231.S0.reg .rbp == some (.ptr 0 736) && w231.S0.reg .rsp == some (.ptr 0 32) && w231.S0.mem == [] &&
    w231.S0.regions == [1424]) = true := by
  decide +kernel

end

end X86.Pilot.NodeAggWalks
