module

public import X86.Spec.Kit
public import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public meta import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public meta import X86.Sym
public import X86.Code.F.New_call_69122d05

/-!
# The walks of `Deferred_aggregate_deferred_claims` (`aggregate_deferred_claims`)

Written by `scripts/walkgen.py Deferred_aggregate_deferred_claims`: a draft for a pilot's walks module. Walk `wI`
starts at directive `I`; the cuts are the loop heads, the divisions, the frame's restores and joins. Region 0 is the
stack: 1032 bytes up to the return address's end, RSP at its offset in each walk. Further regions are the aliases each
walk's accesses need.
-/

namespace X86.Pilot.ADWalks

open X86.Sym X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry. -/
def S0 : SState := init [1032] [(.rsp, .ptr 0 1008)]
/-- Walk `w20` from directive 20, `vxorps %xmm1, %xmm1, %xmm1`. -/
def S20 : SState := init [1032] [(.r13, .ptr 0 496), (.rsp, .ptr 0 8)]
/-- Walk `w36` from directive 36, `vxorps %xmm0, %xmm0, %xmm0`. -/
def S36 : SState := init [1032] [(.r13, .ptr 0 496), (.rbx, .ptr 0 288), (.rsp, .ptr 0 8)]
/-- Walk `w48` from directive 48, `movq %r14, %rdi`. -/
def S48 : SState := init [1032] [(.r13, .ptr 0 496), (.rbx, .ptr 0 496), (.rsp, .ptr 0 8)]
/-- Walk `w50` from directive 50, `movl $1, %ecx`. -/
def S50 : SState := init [1032] [(.r13, .ptr 0 496), (.rbx, .ptr 0 496), (.rsp, .ptr 0 8)]
/-- Walk `w55` from directive 55, `movl $3, %ebx`. -/
def S55 : SState := init [1032] [(.r13, .ptr 0 496), (.rbx, .ptr 0 496), (.rsp, .ptr 0 8)]
/-- Walk `w56` from directive 56, `.LDeferred_aggregate_deferred_claims_4926358f_1:`. -/
def S56 : SState := init [1032] [(.r13, .ptr 0 496), (.rsp, .ptr 0 8)]
/-- Walk `w62` from directive 62, `decq %rbx`. -/
def S62 : SState := init [1032] [(.r13, .ptr 0 496), (.rsp, .ptr 0 8)]
/-- Walk `w77` from directive 77, `.LDeferred_aggregate_deferred_claims_4926358f_5:`; regions 1 at `.bin .add .W64 (.load 0
24 8) (.bin .shl .W64 (.reg .rax) (.lit 5))`. -/
def S77 : SState := (init [1032, 16] [(.r14, .ptr 0 496), (.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.load 0 24 8)
    (.bin .shl .W64 (.reg .rax) (.lit 5))) 1 0
/-- Walk `w93` from directive 93, `movq 16(%rbx,%r15), %rsi`; regions 1 at `.bin .add .W64 (.reg .rbx) (.reg
.r15)`. -/
def S93 : SState := (init [1032, 32] [(.r14, .ptr 0 496), (.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg .rbx)
    (.reg .r15)) 1 0
/-- Walk `w98` from directive 98, `cmpq %rbp, 1008(%rsp)`. -/
def S98 : SState := init [1032] [(.r14, .ptr 0 496), (.rsp, .ptr 0 8)]
/-- Walk `w110` from directive 110, `.LDeferred_aggregate_deferred_claims_4926358f_7:`; regions 1 at `.reg .rbx`. -/
def S110 : SState := (init [1032, 40] [(.r14, .ptr 0 496), (.rsp, .ptr 0 8)]).withAlias (.reg .rbx) 1 0
/-- Walk `w118` from directive 118, `.LDeferred_aggregate_deferred_claims_4926358f_9:`; regions 1 at `.reg .rax`. -/
def S118 : SState := (init [1032, 16] [(.r14, .ptr 0 496), (.rsp, .ptr 0 8)]).withAlias (.reg .rax) 1 0
/-- Walk `w125` from directive 125, `movq %r13, %rax`; regions 1 at `.reg .rbx`. -/
def S125 : SState := (init [1032, 40] [(.r14, .ptr 0 496), (.rsp, .ptr 0 8)]).withAlias (.reg .rbx) 1 0
/-- Walk `w135` from directive 135, `addq %r15, %r12`. -/
def S135 : SState := init [1032] [(.r14, .ptr 0 496), (.rsp, .ptr 0 8)]
/-- Walk `w145` from directive 145, `.LDeferred_aggregate_deferred_claims_4926358f_12:`. -/
def S145 : SState := init [1032] [(.r14, .ptr 0 496), (.rsp, .ptr 0 8)]
/-- Walk `w151` from directive 151, `incq %r12`. -/
def S151 : SState := init [1032] [(.r14, .ptr 0 496), (.rsp, .ptr 0 8)]
/-- Walk `w158` from directive 158, `.LDeferred_aggregate_deferred_claims_4926358f_14:`. -/
def S158 : SState := init [1032] [(.rsp, .ptr 0 8)]
/-- Walk `w168` from directive 168, `movq 200(%rbx), %rax`. -/
def S168 : SState := init [1032] [(.r13, .ptr 0 752), (.rbx, .ptr 0 520), (.rsp, .ptr 0 8)]
/-- Walk `w183` from directive 183, `movq 224(%r12), %rax`. -/
def S183 : SState := init [1032] [(.r12, .ptr 0 728), (.r13, .ptr 0 752), (.rbx, .ptr 0 520), (.rsp, .ptr 0 8)]
/-- Walk `w187` from directive 187, `.LDeferred_aggregate_deferred_claims_4926358f_15:`. -/
def S187 : SState := init [1032] [(.r13, .ptr 0 752), (.rsp, .ptr 0 8)]
/-- Walk `w196` from directive 196, `movq %rbx, %r14`. -/
def S196 : SState := init [1032] [(.r13, .ptr 0 752), (.rsp, .ptr 0 8)]
/-- Walk `w207` from directive 207, `leaq 512(%rsp), %r14`. -/
def S207 : SState := init [1032] [(.r12, .ptr 0 496), (.r13, .ptr 0 752), (.rsp, .ptr 0 8)]
/-- Walk `w210` from directive 210, `movq 24(%r12), %r13`. -/
def S210 : SState := init [1032] [(.r12, .ptr 0 496), (.r13, .ptr 0 752), (.r14, .ptr 0 520), (.rsp, .ptr 0 8)]
/-- Walk `w230` from directive 230, `movq 8(%r14), %rax`; regions 1 at `.bin .add .W64 (.load 0 248 8) (.bin .shl
.W64 (.load 0 256 8) (.lit 4))`, 2 at `.load 0 1024 8`. -/
def S230 : SState := ((init [1032, 16, 24] [(.r14, .ptr 0 240), (.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.load 0
    248 8) (.bin .shl .W64 (.load 0 256 8) (.lit 4))) 1 0).withAlias (.load 0 1024 8) 2 0
/-- Walk `w245` from directive 245, `leaq 256(%rsp), %r14`. -/
def S245 : SState := init [1032] [(.r14, .ptr 0 240), (.rsp, .ptr 0 8)]
/-- Walk `w252` from directive 252, `movq (%r14), %rax`. -/
def S252 : SState := init [1032] [(.r14, .ptr 0 264), (.rsp, .ptr 0 8)]
/-- Walk `w274` from directive 274, `.LDeferred_aggregate_deferred_claims_4926358f_18:`; regions 1 at `.bin .add .W64
(.load 0 48 8) (.reg .r13)`, 2 at `.reg .r15`. -/
def S274 : SState := ((init [1032, 24, 16] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.load 0 48 8) (.reg .r13)) 1
    0).withAlias (.reg .r15) 2 0
/-- Walk `w286` from directive 286, `cmpq 16(%rsp), %rbp`. -/
def S286 : SState := init [1032] [(.rsp, .ptr 0 8)]
/-- Walk `w302` from directive 302, `cmpq $0, 256(%rsp)`. -/
def S302 : SState := init [1032] [(.rsp, .ptr 0 8)]
/-- Walk `w306` from directive 306, `.LDeferred_aggregate_deferred_claims_4926358f_24:`. -/
def S306 : SState := init [1032] [(.rsp, .ptr 0 8)]
/-- Walk `w319` from directive 319, `.LDeferred_aggregate_deferred_claims_4926358f_27:`. -/
def S319 : SState := init [1032] [(.rsp, .ptr 0 8)]
/-- Walk `w326` from directive 326, `.LDeferred_aggregate_deferred_claims_4926358f_28:`. -/
def S326 : SState := init [1032] [(.r12, .ptr 0 64), (.r13, .ptr 0 112), (.r14, .ptr 0 240), (.rbx, .ptr 0 496),
    (.rsp, .ptr 0 8)]
/-- Walk `w333` from directive 333, `decq %r15`. -/
def S333 : SState := init [1032] [(.r12, .ptr 0 64), (.r13, .ptr 0 112), (.r14, .ptr 0 240), (.rbx, .ptr 0 496),
    (.rsp, .ptr 0 8)]
/-- Walk `w344` from directive 344, `movq 64(%rsp), %rsi`. -/
def S344 : SState := init [1032] [(.r13, .ptr 0 112), (.r14, .ptr 0 240), (.rbx, .ptr 0 496), (.rsp, .ptr 0 8)]
/-- Walk `w349` from directive 349, `movq 8(%r14), %rbx`. -/
def S349 : SState := init [1032] [(.r13, .ptr 0 112), (.r14, .ptr 0 264), (.rbx, .ptr 0 496), (.rsp, .ptr 0 8)]
/-- Walk `w356` from directive 356, `cmpq $0, (%r14)`. -/
def S356 : SState := init [1032] [(.r13, .ptr 0 112), (.r14, .ptr 0 264), (.rsp, .ptr 0 8)]
/-- Walk `w360` from directive 360, `.LDeferred_aggregate_deferred_claims_4926358f_32:`. -/
def S360 : SState := init [1032] [(.r13, .ptr 0 112), (.r14, .ptr 0 264), (.rsp, .ptr 0 8)]
/-- Walk `w378` from directive 378, `movq %rax, %r14`. -/
def S378 : SState := init [1032] [(.rsp, .ptr 0 8)]
/-- Walk `w398` from directive 398, `movq %rbx, %rdi`. -/
def S398 : SState := init [1032] [(.rsp, .ptr 0 8)]
/-- Walk `w421` from directive 421, `movq 144(%rsp), %rsi`. -/
def S421 : SState := init [1032] [(.rsp, .ptr 0 8)]
/-- Walk `w435` from directive 435, `.LDeferred_aggregate_deferred_claims_4926358f_41:`; regions 1 at `.reg .rcx`, 2 at
`.reg .rax`. -/
def S435 : SState := ((init [1032, 16, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .rcx) 1 0).withAlias (.reg .rax) 2 0
/-- Walk `w450` from directive 450, `movq %rbx, %rsi`. -/
def S450 : SState := init [1032] [(.rsp, .ptr 0 8)]
/-- Walk `w455` from directive 455, `movq 112(%rsp), %rax`. -/
def S455 : SState := init [1032] [(.rsp, .ptr 0 8)]
/-- Walk `w472` from directive 472, `.LDeferred_aggregate_deferred_claims_4926358f_47:`; regions 1 at `.bin .add .W64
(.load 0 48 8) (.reg .rbp)`, 2 at `.reg .r12` -8. -/
def S472 : SState := ((init [1032, 24, 16] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.load 0 48 8) (.reg .rbp)) 1
    0).withAlias (.reg .r12) 2 8
/-- Walk `w485` from directive 485, `movq 264(%rsp), %rbx`. -/
def S485 : SState := init [1032] [(.rsp, .ptr 0 8)]
/-- Walk `w493` from directive 493, `cmpq $0, 256(%rsp)`. -/
def S493 : SState := init [1032] [(.rsp, .ptr 0 8)]
/-- Walk `w497` from directive 497, `.LDeferred_aggregate_deferred_claims_4926358f_50:`. -/
def S497 : SState := init [1032] [(.rsp, .ptr 0 8)]
/-- Walk `w514` from directive 514, `.LDeferred_aggregate_deferred_claims_4926358f_53:`. -/
def S514 : SState := init [1032] [(.r12, .ptr 0 136), (.r13, .ptr 0 88), (.r14, .ptr 0 240), (.r15, .ptr 0 64), (.rbx,
    .ptr 0 496), (.rsp, .ptr 0 8)]
/-- Walk `w522` from directive 522, `movq %rbp, %rax`. -/
def S522 : SState := init [1032] [(.r12, .ptr 0 136), (.r13, .ptr 0 88), (.r14, .ptr 0 240), (.r15, .ptr 0 64), (.rbx,
    .ptr 0 496), (.rsp, .ptr 0 8)]
/-- Walk `w527` from directive 527, `.LDeferred_aggregate_deferred_claims_4926358f_55:`; regions 1 at `.load 0 144 8`. -/
def S527 : SState := (init [1032, 16] [(.rsp, .ptr 0 8)]).withAlias (.load 0 144 8) 1 0
/-- Walk `w542` from directive 542, `movl $16, %edi`. -/
def S542 : SState := init [1032] [(.rsp, .ptr 0 8)]
/-- Walk `w544` from directive 544, `testq %rax, %rax`; regions 1 at `.reg .rax`. -/
def S544 : SState := (init [1032, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .rax) 1 0
/-- Walk `w558` from directive 558, `movq 72(%rsp), %rax`; regions 1 at `.load 0 160 8`, 2 at `.reg .rbp`. -/
def S558 : SState := ((init [1032, 64, 16] [(.rbx, .ptr 0 192), (.rsp, .ptr 0 8)]).withAlias (.load 0 160 8) 1
    0).withAlias (.reg .rbp) 2 0
/-- Walk `w573` from directive 573, `.LDeferred_aggregate_deferred_claims_4926358f_59:`; regions 1 at `.reg .rbp`. -/
def S573 : SState := (init [1032, 16] [(.rbx, .ptr 0 192), (.rsp, .ptr 0 8)]).withAlias (.reg .rbp) 1 0
/-- Walk `w578` from directive 578, `.LDeferred_aggregate_deferred_claims_4926358f_61:`; regions 1 at `.reg .rbp`. -/
def S578 : SState := (init [1032, 16] [(.rbx, .ptr 0 192), (.rsp, .ptr 0 8)]).withAlias (.reg .rbp) 1 0
/-- Walk `w583` from directive 583, `.LDeferred_aggregate_deferred_claims_4926358f_63:`; regions 1 at `.reg .rbp`. -/
def S583 : SState := (init [1032, 16] [(.rbx, .ptr 0 192), (.rsp, .ptr 0 8)]).withAlias (.reg .rbp) 1 0
/-- Walk `w588` from directive 588, `.LDeferred_aggregate_deferred_claims_4926358f_65:`; regions 1 at `.reg .rbp`. -/
def S588 : SState := (init [1032, 16] [(.rbx, .ptr 0 192), (.rsp, .ptr 0 8)]).withAlias (.reg .rbp) 1 0
/-- Walk `w593` from directive 593, `.LDeferred_aggregate_deferred_claims_4926358f_67:`. -/
def S593 : SState := init [1032] [(.rbx, .ptr 0 192), (.rsp, .ptr 0 8)]

sym_walk w0 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 0 S0
sym_walk w20 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 20 S20
sym_walk w36 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 36 S36
sym_walk w48 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 48 S48
sym_walk w50 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 50 S50
sym_walk w55 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 55 S55
sym_walk w56 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 56 S56
sym_walk w62 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 62 S62
sym_walk w77 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 77 S77
sym_walk w93 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 93 S93
sym_walk w98 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 98 S98
sym_walk w110 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 110 S110
sym_walk w118 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 118 S118
sym_walk w125 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 125 S125
sym_walk w135 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 135 S135
sym_walk w145 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 145 S145
sym_walk w151 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 151 S151
sym_walk w158 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 158 S158
sym_walk w168 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 168 S168
sym_walk w183 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 183 S183
sym_walk w187 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 187 S187
sym_walk w196 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 196 S196
sym_walk w207 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 207 S207
sym_walk w210 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 210 S210
sym_walk w230 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 230 S230
sym_walk w245 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 245 S245
sym_walk w252 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 252 S252
sym_walk w274 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 274 S274
sym_walk w286 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 286 S286
sym_walk w302 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 302 S302
sym_walk w306 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 306 S306
sym_walk w319 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 319 S319
sym_walk w326 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 326 S326
sym_walk w333 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 333 S333
sym_walk w344 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 344 S344
sym_walk w349 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 349 S349
sym_walk w356 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 356 S356
sym_walk w360 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 360 S360
sym_walk w378 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 378 S378
sym_walk w398 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 398 S398
sym_walk w421 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 421 S421
sym_walk w435 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 435 S435
sym_walk w450 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 450 S450
sym_walk w455 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 455 S455
sym_walk w472 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 472 S472
sym_walk w485 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 485 S485
sym_walk w493 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 493 S493
sym_walk w497 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 497 S497
sym_walk w514 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 514 S514
sym_walk w522 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 522 S522
sym_walk w527 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 527 S527
sym_walk w542 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 542 S542
sym_walk w544 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 544 S544
/-- `w36` zeroes the rate (the state's first sixteen lanes). -/
theorem w36_lanes : ∀ j < 16, loadSym w36.S0.mem 0 (288 + 8 * j) 8 = .lit 0 := by
  decide +kernel

theorem w48_ok : (keeps w48.S0 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w48.S0.reg .rbx == some (.ptr 0 496) && w48.S0.reg .rdi == some (.reg .r14) &&
    w48.S0.reg .rsp == some (.ptr 0 0) && w48.S0.reg .r13 == some (.ptr 0 496) &&
    loadSym w48.S0.mem 0 0 8 == .retAddr && writesWithin w48.S0 [(0, 0, 8)] && w48.S0.regions == [1032]) = true := by
  decide +kernel

theorem w50_ok : (keeps w50.S0 [.rax, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w50.S0.reg .rbx == some (.ptr 0 496) && w50.S0.reg .rcx == some (.lit 1) && w50.S0.reg .rdx == some (.lit 0) &&
    w50.S0.reg .rsi == some (.reg .rax) && w50.S0.reg .rdi == some (.ptr 0 496) &&
    w50.S0.reg .rsp == some (.ptr 0 0) && w50.S0.reg .r13 == some (.ptr 0 496) &&
    loadSym w50.S0.mem 0 0 8 == .retAddr && writesWithin w50.S0 [(0, 0, 8)] && w50.S0.regions == [1032]) = true := by
  decide +kernel

theorem w55_ok : (keeps w55.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w55.S0.reg .rbx == some (.lit 3) && w55.S0.reg .rsp == some (.ptr 0 8) && w55.S0.reg .r13 == some (.ptr 0 496) &&
    w55.S0.mem == [] && w55.S0.regions == [1032]) = true := by
  decide +kernel

theorem w56_ok : (keeps w56.S0 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w56.S0.reg .rcx == some (.lit 1) && w56.S0.reg .rdx == some (.lit 0) && w56.S0.reg .rsi == some (.lit 0) &&
    w56.S0.reg .rdi == some (.ptr 0 496) && w56.S0.reg .rsp == some (.ptr 0 0) &&
    w56.S0.reg .r13 == some (.ptr 0 496) && loadSym w56.S0.mem 0 0 8 == .retAddr &&
    writesWithin w56.S0 [(0, 0, 8)] && w56.S0.regions == [1032]) = true := by
  decide +kernel

/-- The children's count, `min(public inputs, claims - claims / 2)`, as the entry computes it. -/
def cntS : Sym :=
  .ite (.cmp .ult .W64 (.reg .r14) (.bin .sub .W64 (.load 0 1016 8) (.bin .shr .W64 (.load 0 1016 8) (.lit 1))))
    (.reg .r14) (.bin .sub .W64 (.load 0 1016 8) (.bin .shr .W64 (.load 0 1016 8) (.lit 1)))

/-- The child's claims left, `min(nc - 2 i, 2)`, as `w77` computes it into R13. -/
def r13S : Sym :=
  .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.load 0 1016 8) (.bin .add .W64 (.reg .rax) (.reg .rax))) (.lit 2)))
    (.lit 2) (.bin .sub .W64 (.load 0 1016 8) (.bin .add .W64 (.reg .rax) (.reg .rax)))

/-- The child's first claim, `claims + 80 i`. -/
def clS : Sym :=
  .bin .add .W64 (.load 0 48 8) (.bin .shl .W64 (.bin .add .W64 (.load 0 16 8) (.bin .mul .W64 (.load 0 16 8) (.lit 4)))
    (.lit 4))

/-- The end of the child's claims, `claims + 80 i + 40 r13`, stored at the frame's base. -/
def endS : Sym :=
  .bin .add .W64 clS (.bin .mul .W64 (.un .trunc .W32 (.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .r13)
    (.lit 4)))) (.lit 8))

theorem w93_ok : (keeps w93.S0 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w93.S0.reg .rcx == some (.lit 1) && w93.S0.reg .rdx == some (.load 1 24 8) &&
    w93.S0.reg .rsi == some (.load 1 16 8) && w93.S0.reg .rdi == some (.ptr 0 496) &&
    w93.S0.reg .rsp == some (.ptr 0 0) && w93.S0.reg .r14 == some (.ptr 0 496) &&
    loadSym w93.S0.mem 0 0 8 == .retAddr && writesWithin w93.S0 [(0, 0, 8)] &&
    w93.S0.regions == [1032, 32]) = true := by
  decide +kernel

theorem w110_ok : (keeps w110.S0 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12] &&
    w110.S0.reg .rcx == some (.lit 1) && w110.S0.reg .rdx == some (.load 1 32 8) &&
    w110.S0.reg .rsi == some (.load 1 24 8) && w110.S0.reg .rdi == some (.ptr 0 496) &&
    w110.S0.reg .rsp == some (.ptr 0 0) && w110.S0.reg .r13 == some (.bin .add .W64 (.reg .rbx) (.lit 40)) &&
    w110.S0.reg .r14 == some (.ptr 0 496) && w110.S0.reg .r15 == some (.load 1 16 8) &&
    loadSym w110.S0.mem 0 0 8 == .retAddr && writesWithin w110.S0 [(0, 0, 8)] && w110.S0.regions == [1032, 40] &&
    keeps w110.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13] &&
    w110.S1.reg .rax == some (.load 1 8 8) &&
    w110.S1.reg .rbp == some (.bin .add .W64 (.load 1 8 8) (.bin .shl .W64 (.load 1 16 8) (.lit 4))) &&
    w110.S1.reg .rsp == some (.ptr 0 8) && w110.S1.reg .r14 == some (.ptr 0 496) &&
    w110.S1.reg .r15 == some (.load 1 16 8) && w110.S1.mem == [] && w110.S1.regions == [1032, 40]) = true := by
  decide +kernel

theorem w118_ok : (keeps w118.S0 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w118.S0.reg .rcx == some (.lit 1) && w118.S0.reg .rdx == some (.load 1 8 8) &&
    w118.S0.reg .rsi == some (.load 1 0 8) && w118.S0.reg .rdi == some (.ptr 0 496) &&
    w118.S0.reg .rsp == some (.ptr 0 0) && w118.S0.reg .r13 == some (.bin .add .W64 (.reg .rax) (.lit 16)) &&
    w118.S0.reg .r14 == some (.ptr 0 496) && loadSym w118.S0.mem 0 0 8 == .retAddr &&
    writesWithin w118.S0 [(0, 0, 8)] && w118.S0.regions == [1032, 16]) = true := by
  decide +kernel

theorem w125_ok : (keeps w125.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w125.S0.reg .rax == some (.reg .r13) && w125.S0.reg .rsp == some (.ptr 0 8) &&
    w125.S0.reg .r14 == some (.ptr 0 496) && w125.S0.mem == [] && w125.S0.regions == [1032, 40] &&
    keeps w125.S1 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] && w125.S1.reg .rax == some (.reg .r13) &&
    w125.S1.reg .rcx == some (.lit 1) && w125.S1.reg .rdx == some (.load 1 32 8) &&
    w125.S1.reg .rsi == some (.load 1 24 8) && w125.S1.reg .rdi == some (.ptr 0 496) &&
    w125.S1.reg .rsp == some (.ptr 0 0) && w125.S1.reg .r13 == some (.bin .add .W64 (.reg .rbx) (.lit 40)) &&
    w125.S1.reg .r14 == some (.ptr 0 496) && loadSym w125.S1.mem 0 0 8 == .retAddr &&
    writesWithin w125.S1 [(0, 0, 8)] && w125.S1.regions == [1032, 40]) = true := by
  decide +kernel

theorem w135_ok : (keeps w135.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w135.S0.reg .rbx == some (.reg .r13) && w135.S0.reg .rsp == some (.ptr 0 8) &&
    w135.S0.reg .r12 == some (.bin .add .W64 (.bin .add .W64 (.reg .r15) (.reg .r12)) (.lit 1)) &&
    w135.S0.reg .r14 == some (.ptr 0 496) && w135.S0.mem == [] && w135.S0.regions == [1032] &&
    keeps w135.S1 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w135.S1.reg .rax == some (.bin .add .W64 (.load 0 16 8) (.lit 1)) && w135.S1.reg .rbx == some (.reg .r13) &&
    w135.S1.reg .rsp == some (.ptr 0 8) && w135.S1.reg .r14 == some (.ptr 0 496) && w135.S1.mem == [] &&
    w135.S1.regions == [1032] && keeps w135.S2 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
w135.S2.reg .rax == some (.bin .and .W64 (.bin .add .W64 (.bin .add .W64 (.reg .r15) (.reg .r12)) (.lit 4)) (.lit
      18446744073709551612)) && w135.S2.reg .rbx == some (.reg .r13) && w135.S2.reg .rsp == some (.ptr 0 8) &&
    w135.S2.reg .r14 == some (.ptr 0 496) && w135.S2.mem == [] && w135.S2.regions == [1032]) = true := by
  decide +kernel

/-- The padding's count after the rounding, `(r15 + r12 + 1) - ((r15 + r12 + 4) & -4)`, as `w135` leaves it at 145. -/
theorem w135_r12 : (w135.S2.reg .r12 == some (.bin .sub .W64 (.bin .add .W64 (.bin .add .W64 (.reg .r15) (.reg .r12))
    (.lit 1)) (.bin .and .W64 (.bin .add .W64 (.bin .add .W64 (.reg .r15) (.reg .r12)) (.lit 4))
      (.lit 18446744073709551612)))) = true := by
  decide +kernel

theorem w145_ok : (keeps w145.S0 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w145.S0.reg .rcx == some (.lit 1) && w145.S0.reg .rdx == some (.lit 0) && w145.S0.reg .rsi == some (.lit 0) &&
    w145.S0.reg .rdi == some (.ptr 0 496) && w145.S0.reg .rsp == some (.ptr 0 0) &&
    w145.S0.reg .r14 == some (.ptr 0 496) && loadSym w145.S0.mem 0 0 8 == .retAddr &&
    writesWithin w145.S0 [(0, 0, 8)] && w145.S0.regions == [1032]) = true := by
  decide +kernel

theorem w151_ok : (keeps w151.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w151.S0.reg .rsp == some (.ptr 0 8) && w151.S0.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) &&
    w151.S0.reg .r14 == some (.ptr 0 496) && w151.S0.mem == [] && w151.S0.regions == [1032] &&
    keeps w151.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w151.S1.reg .rax == some (.bin .add .W64 (.load 0 16 8) (.lit 1)) && w151.S1.reg .rsp == some (.ptr 0 8) &&
    w151.S1.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) && w151.S1.reg .r14 == some (.ptr 0 496) &&
    w151.S1.mem == [] && w151.S1.regions == [1032]) = true := by
  decide +kernel

end

end X86.Pilot.ADWalks
