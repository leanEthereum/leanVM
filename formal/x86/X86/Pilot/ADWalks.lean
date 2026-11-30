module

public import X86.Spec.Kit
public import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym
public import X86.Code.F.New_call_20

/-!
# The walks of `Deferred_aggregate_deferred_claims` (`aggregate_deferred_claims`)

Written by `scripts/walkgen.py Deferred_aggregate_deferred_claims`: a draft for a pilot's walks module. Walk `wI`
starts at directive `I`; the cuts are the loop heads, the divisions, the frame's restores and joins. Region 0 is the
stack: 1032 bytes up to the return address's end, RSP at its offset in each walk. Further regions are the aliases each
walk's accesses need.
-/

namespace X86.Pilot.ADWalks

open X86.Sym X86.Code.F.Deferred_aggregate_deferred_claims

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
/-- Walk `w56` from directive 56, `.LDeferred_aggregate_deferred_claims_1:`. -/
def S56 : SState := init [1032] [(.r13, .ptr 0 496), (.rsp, .ptr 0 8)]
/-- Walk `w62` from directive 62, `decq %rbx`. -/
def S62 : SState := init [1032] [(.r13, .ptr 0 496), (.rsp, .ptr 0 8)]
/-- Walk `w77` from directive 77, `.LDeferred_aggregate_deferred_claims_5:`; regions 1 at `.bin .add .W64 (.load 0
24 8) (.bin .shl .W64 (.reg .rax) (.lit 5))`. -/
def S77 : SState := (init [1032, 16] [(.r14, .ptr 0 496), (.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.load 0 24 8)
    (.bin .shl .W64 (.reg .rax) (.lit 5))) 1 0
/-- Walk `w93` from directive 93, `movq 16(%rbx,%r15), %rsi`; regions 1 at `.bin .add .W64 (.reg .rbx) (.reg
.r15)`. -/
def S93 : SState := (init [1032, 32] [(.r14, .ptr 0 496), (.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.reg .rbx)
    (.reg .r15)) 1 0
/-- Walk `w98` from directive 98, `cmpq %rbp, 1008(%rsp)`. -/
def S98 : SState := init [1032] [(.r14, .ptr 0 496), (.rsp, .ptr 0 8)]
/-- Walk `w110` from directive 110, `.LDeferred_aggregate_deferred_claims_7:`; regions 1 at `.reg .rbx`. -/
def S110 : SState := (init [1032, 40] [(.r14, .ptr 0 496), (.rsp, .ptr 0 8)]).withAlias (.reg .rbx) 1 0
/-- Walk `w118` from directive 118, `.LDeferred_aggregate_deferred_claims_9:`; regions 1 at `.reg .rax`. -/
def S118 : SState := (init [1032, 16] [(.r14, .ptr 0 496), (.rsp, .ptr 0 8)]).withAlias (.reg .rax) 1 0
/-- Walk `w125` from directive 125, `movq %r13, %rax`; regions 1 at `.reg .rbx`. -/
def S125 : SState := (init [1032, 40] [(.r14, .ptr 0 496), (.rsp, .ptr 0 8)]).withAlias (.reg .rbx) 1 0
/-- Walk `w135` from directive 135, `addq %r15, %r12`. -/
def S135 : SState := init [1032] [(.r14, .ptr 0 496), (.rsp, .ptr 0 8)]
/-- Walk `w145` from directive 145, `.LDeferred_aggregate_deferred_claims_12:`. -/
def S145 : SState := init [1032] [(.r14, .ptr 0 496), (.rsp, .ptr 0 8)]
/-- Walk `w151` from directive 151, `incq %r12`. -/
def S151 : SState := init [1032] [(.r14, .ptr 0 496), (.rsp, .ptr 0 8)]
/-- Walk `w158` from directive 158, `.LDeferred_aggregate_deferred_claims_14:`. -/
def S158 : SState := init [1032] [(.rsp, .ptr 0 8)]
/-- Walk `w168` from directive 168, `movq 200(%rbx), %rax`. -/
def S168 : SState := init [1032] [(.r13, .ptr 0 752), (.rbx, .ptr 0 520), (.rsp, .ptr 0 8)]
/-- Walk `w183` from directive 183, `movq 224(%r12), %rax`. -/
def S183 : SState := init [1032] [(.r12, .ptr 0 728), (.r13, .ptr 0 752), (.rbx, .ptr 0 520), (.rsp, .ptr 0 8)]
/-- Walk `w187` from directive 187, `.LDeferred_aggregate_deferred_claims_15:`. -/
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
/-- Walk `w274` from directive 274, `.LDeferred_aggregate_deferred_claims_18:`; regions 1 at `.bin .add .W64
(.load 0 48 8) (.reg .r13)`, 2 at `.reg .r15`. -/
def S274 : SState := ((init [1032, 24, 16] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.load 0 48 8) (.reg .r13)) 1
    0).withAlias (.reg .r15) 2 0
/-- Walk `w286` from directive 286, `cmpq 16(%rsp), %rbp`. -/
def S286 : SState := init [1032] [(.rsp, .ptr 0 8)]
/-- Walk `w302` from directive 302, `cmpq $0, 256(%rsp)`. -/
def S302 : SState := init [1032] [(.rsp, .ptr 0 8)]
/-- Walk `w306` from directive 306, `.LDeferred_aggregate_deferred_claims_24:`. -/
def S306 : SState := init [1032] [(.rsp, .ptr 0 8)]
/-- Walk `w319` from directive 319, `.LDeferred_aggregate_deferred_claims_27:`. -/
def S319 : SState := init [1032] [(.rsp, .ptr 0 8)]
/-- Walk `w326` from directive 326, `.LDeferred_aggregate_deferred_claims_28:`. -/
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
/-- Walk `w360` from directive 360, `.LDeferred_aggregate_deferred_claims_32:`. -/
def S360 : SState := init [1032] [(.r13, .ptr 0 112), (.r14, .ptr 0 264), (.rsp, .ptr 0 8)]
/-- Walk `w378` from directive 378, `movq %rax, %r14`. -/
def S378 : SState := init [1032] [(.rsp, .ptr 0 8)]
/-- Walk `w398` from directive 398, `movq %rbx, %rdi`. -/
def S398 : SState := init [1032] [(.rsp, .ptr 0 8)]
/-- Walk `w421` from directive 421, `movq 144(%rsp), %rsi`. -/
def S421 : SState := init [1032] [(.rsp, .ptr 0 8)]
/-- Walk `w435` from directive 435, `.LDeferred_aggregate_deferred_claims_41:`; regions 1 at `.reg .rcx`, 2 at
`.reg .rax`. -/
def S435 : SState := ((init [1032, 16, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .rcx) 1 0).withAlias (.reg .rax) 2 0
/-- Walk `w450` from directive 450, `movq %rbx, %rsi`. -/
def S450 : SState := init [1032] [(.rsp, .ptr 0 8)]
/-- Walk `w455` from directive 455, `movq 112(%rsp), %rax`. -/
def S455 : SState := init [1032] [(.rsp, .ptr 0 8)]
/-- Walk `w472` from directive 472, `.LDeferred_aggregate_deferred_claims_47:`; regions 1 at `.bin .add .W64
(.load 0 48 8) (.reg .rbp)`, 2 at `.reg .r12` -8. -/
def S472 : SState := ((init [1032, 24, 16] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.load 0 48 8) (.reg .rbp)) 1
    0).withAlias (.reg .r12) 2 8
/-- Walk `w485` from directive 485, `movq 264(%rsp), %rbx`. -/
def S485 : SState := init [1032] [(.rsp, .ptr 0 8)]
/-- Walk `w493` from directive 493, `cmpq $0, 256(%rsp)`. -/
def S493 : SState := init [1032] [(.rsp, .ptr 0 8)]
/-- Walk `w497` from directive 497, `.LDeferred_aggregate_deferred_claims_50:`. -/
def S497 : SState := init [1032] [(.rsp, .ptr 0 8)]
/-- Walk `w514` from directive 514, `.LDeferred_aggregate_deferred_claims_53:`. -/
def S514 : SState := init [1032] [(.r12, .ptr 0 136), (.r13, .ptr 0 88), (.r14, .ptr 0 240), (.r15, .ptr 0 64), (.rbx,
    .ptr 0 496), (.rsp, .ptr 0 8)]
/-- Walk `w522` from directive 522, `movq %rbp, %rax`. -/
def S522 : SState := init [1032] [(.r12, .ptr 0 136), (.r13, .ptr 0 88), (.r14, .ptr 0 240), (.r15, .ptr 0 64), (.rbx,
    .ptr 0 496), (.rsp, .ptr 0 8)]
/-- Walk `w527` from directive 527, `.LDeferred_aggregate_deferred_claims_55:`; regions 1 at `.load 0 144 8`. -/
def S527 : SState := (init [1032, 16] [(.rsp, .ptr 0 8)]).withAlias (.load 0 144 8) 1 0
/-- Walk `w542` from directive 542, `movl $16, %edi`. -/
def S542 : SState := init [1032] [(.rsp, .ptr 0 8)]
/-- Walk `w544` from directive 544, `testq %rax, %rax`; regions 1 at `.reg .rax`. -/
def S544 : SState := (init [1032, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .rax) 1 0
/-- Walk `w558` from directive 558, `movq 72(%rsp), %rax`; regions 1 at `.load 0 160 8`, 2 at `.reg .rbp`. -/
def S558 : SState := ((init [1032, 64, 16] [(.rbx, .ptr 0 192), (.rsp, .ptr 0 8)]).withAlias (.load 0 160 8) 1
    0).withAlias (.reg .rbp) 2 0
/-- Walk `w573` from directive 573, `.LDeferred_aggregate_deferred_claims_59:`; regions 1 at `.reg .rbp`. -/
def S573 : SState := (init [1032, 16] [(.rbx, .ptr 0 192), (.rsp, .ptr 0 8)]).withAlias (.reg .rbp) 1 0
/-- Walk `w578` from directive 578, `.LDeferred_aggregate_deferred_claims_61:`; regions 1 at `.reg .rbp`. -/
def S578 : SState := (init [1032, 16] [(.rbx, .ptr 0 192), (.rsp, .ptr 0 8)]).withAlias (.reg .rbp) 1 0
/-- Walk `w583` from directive 583, `.LDeferred_aggregate_deferred_claims_63:`; regions 1 at `.reg .rbp`. -/
def S583 : SState := (init [1032, 16] [(.rbx, .ptr 0 192), (.rsp, .ptr 0 8)]).withAlias (.reg .rbp) 1 0
/-- Walk `w588` from directive 588, `.LDeferred_aggregate_deferred_claims_65:`; regions 1 at `.reg .rbp`. -/
def S588 : SState := (init [1032, 16] [(.rbx, .ptr 0 192), (.rsp, .ptr 0 8)]).withAlias (.reg .rbp) 1 0
/-- Walk `w593` from directive 593, `.LDeferred_aggregate_deferred_claims_67:`. -/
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
sym_walk w558 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 558 S558
sym_walk w573 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 573 S573
sym_walk w578 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 578 S578
sym_walk w583 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 583 S583
sym_walk w588 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 588 S588
sym_walk w593 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 326, 377, 435, 472, 514, 527] 593 S593

theorem w0_ok : (keeps w0.S0 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w0.S0.reg .rcx == some (.un .trunc .W32 (.label ".Lanon.d12256a0162cfca439d7922472b72cd2.1")) &&
    w0.S0.reg .rdx == some (.lit 31) &&
    w0.S0.reg .rsi == some (.un .trunc .W32 (.label ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.26")) &&
    w0.S0.reg .rdi == some (.ptr 0 496) && w0.S0.reg .rsp == some (.ptr 0 0) &&
    w0.S0.reg .r13 == some (.ptr 0 496) && w0.S0.reg .r14 == some (.reg .r8) &&
    loadSym w0.S0.mem 0 0 8 == .retAddr && loadSym w0.S0.mem 0 160 8 == .reg .rdi &&
    loadSym w0.S0.mem 0 176 8 == .reg .rsi && loadSym w0.S0.mem 0 40 8 == .reg .rdx &&
    loadSym w0.S0.mem 0 24 8 == .reg .rcx && loadSym w0.S0.mem 0 48 8 == .reg .r9 &&
    loadSym w0.S0.mem 0 960 8 == .reg .rbx && loadSym w0.S0.mem 0 968 8 == .reg .r12 &&
    loadSym w0.S0.mem 0 976 8 == .reg .r13 && loadSym w0.S0.mem 0 984 8 == .reg .r14 &&
    loadSym w0.S0.mem 0 992 8 == .reg .r15 && loadSym w0.S0.mem 0 1000 8 == .reg .rbp &&
    writesWithin w0.S0 [(0, 0, 8), (0, 24, 32), (0, 40, 56), (0, 160, 168), (0, 176, 184), (0, 960, 1008)] &&
    w0.S0.regions == [1032]) = true := by
  decide +kernel

theorem w20_ok : (keeps w20.S0 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w20.S0.reg .rbx == some (.ptr 0 288) && w20.S0.reg .rdi == some (.ptr 0 288) &&
    w20.S0.reg .rsp == some (.ptr 0 0) && w20.S0.reg .r13 == some (.ptr 0 496) && w20.S0.reg .r15 == some (.lit 0) &&
    loadSym w20.S0.mem 0 0 8 == .retAddr && loadSym w20.S0.mem 0 264 8 == .lit 0 &&
    writesWithin w20.S0 [(0, 0, 8), (0, 264, 272), (0, 288, 496), (0, 528, 560)] &&
    w20.S0.regions == [1032]) = true := by
  decide +kernel

/-- The state `w20` writes at 280 (offset 288): the hash's four words, then zeros. -/
theorem w20_lanes : ∀ j < 25, loadSym w20.S0.mem 0 (288 + 8 * j) 8 =
    if j < 4 then .load 0 (496 + 8 * j) 8 else .lit 0 := by
  decide +kernel

theorem w36_ok : (keeps w36.S0 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w36.S0.reg .rbx == some (.ptr 0 496) && w36.S0.reg .rdx == some (.lit 232) &&
    w36.S0.reg .rsi == some (.ptr 0 264) && w36.S0.reg .rdi == some (.ptr 0 496) &&
    w36.S0.reg .rsp == some (.ptr 0 0) && w36.S0.reg .r13 == some (.ptr 0 496) &&
    loadSym w36.S0.mem 0 0 8 == .retAddr && loadSym w36.S0.mem 0 488 8 == .reg .r15 &&
    writesWithin w36.S0 [(0, 0, 8), (0, 288, 416), (0, 488, 496)] && w36.S0.regions == [1032]) = true := by
  decide +kernel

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

theorem w62_ok : (keeps w62.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w62.S0.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w62.S0.reg .rsp == some (.ptr 0 8) &&
    w62.S0.reg .r13 == some (.ptr 0 496) && w62.S0.mem == [] && w62.S0.regions == [1032] &&
    keeps w62.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w62.S1.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w62.S1.reg .rsp == some (.ptr 0 8) &&
    w62.S1.reg .r13 == some (.ptr 0 496) && w62.S1.mem == [] && w62.S1.regions == [1032] &&
    keeps w62.S2 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w62.S2.reg .rax == some (.bin .shr .W64 (.load 0 1016 8) (.lit 1)) &&
    w62.S2.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w62.S2.reg .rsp == some (.ptr 0 8) &&
    w62.S2.reg .r13 == some (.ptr 0 496) && writesWithin w62.S2 [(0, 32, 40)] && w62.S2.regions == [1032] &&
    keeps w62.S3 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] && w62.S3.reg .rax == some (.lit 0) &&
    w62.S3.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) && w62.S3.reg .rsp == some (.ptr 0 8) &&
    w62.S3.reg .r13 == some (.ptr 0 496) && w62.S3.reg .r14 == some (.ptr 0 496) &&
    writesWithin w62.S3 [(0, 32, 40)] && w62.S3.regions == [1032]) = true := by
  decide +kernel

/-- The children's count, `min(public inputs, claims - claims / 2)`, as the entry computes it. -/
def cntS : Sym :=
  .ite (.cmp .ult .W64 (.reg .r14) (.bin .sub .W64 (.load 0 1016 8) (.bin .shr .W64 (.load 0 1016 8) (.lit 1))))
    (.reg .r14) (.bin .sub .W64 (.load 0 1016 8) (.bin .shr .W64 (.load 0 1016 8) (.lit 1)))

theorem w62_cnt : (loadSym w62.S2.mem 0 32 8 == cntS && loadSym w62.S3.mem 0 32 8 == cntS) = true := by
  decide +kernel

theorem w77_ok : (keeps w77.S0 [.rax, .r8, .r9, .r10, .r11] && w77.S0.reg .rbx == some (.load 0 24 8) &&
    w77.S0.reg .rcx == some (.lit 1) && w77.S0.reg .rdx == some (.load 1 8 8) &&
    w77.S0.reg .rsi == some (.load 1 0 8) && w77.S0.reg .rdi == some (.ptr 0 496) &&
    w77.S0.reg .rbp == some (.bin .add .W64 (.reg .rax) (.reg .rax)) && w77.S0.reg .rsp == some (.ptr 0 0) &&
    w77.S0.reg .r12 == some (.lit 2) && w77.S0.reg .r14 == some (.ptr 0 496) &&
    w77.S0.reg .r15 == some (.bin .shl .W64 (.reg .rax) (.lit 5)) && loadSym w77.S0.mem 0 0 8 == .retAddr &&
    loadSym w77.S0.mem 0 16 8 == .reg .rax && writesWithin w77.S0 [(0, 0, 8), (0, 16, 24)] &&
    w77.S0.regions == [1032, 16]) = true := by
  decide +kernel

/-- The child's claims left, `min(nc - 2 i, 2)`, as `w77` computes it into R13. -/
def r13S : Sym :=
  .ite (.not (.cmp .ult .W64 (.bin .sub .W64 (.load 0 1016 8) (.bin .add .W64 (.reg .rax) (.reg .rax))) (.lit 2)))
    (.lit 2) (.bin .sub .W64 (.load 0 1016 8) (.bin .add .W64 (.reg .rax) (.reg .rax)))

theorem w77_r13 : (w77.S0.reg .r13 == some r13S) = true := by
  decide +kernel

/-- The child's first claim, `claims + 80 i`. -/
def clS : Sym :=
  .bin .add .W64 (.load 0 48 8) (.bin .shl .W64 (.bin .add .W64 (.load 0 16 8) (.bin .mul .W64 (.load 0 16 8) (.lit 4)))
    (.lit 4))

/-- The end of the child's claims, `claims + 80 i + 40 r13`, stored at the frame's base. -/
def endS : Sym :=
  .bin .add .W64 clS (.bin .mul .W64 (.un .trunc .W32 (.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .r13)
    (.lit 4)))) (.lit 8))

theorem w98_cl : (w98.S2.reg .rbx == some clS && loadSym w98.S2.mem 0 8 8 == endS) = true := by
  decide +kernel

theorem w93_ok : (keeps w93.S0 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w93.S0.reg .rcx == some (.lit 1) && w93.S0.reg .rdx == some (.load 1 24 8) &&
    w93.S0.reg .rsi == some (.load 1 16 8) && w93.S0.reg .rdi == some (.ptr 0 496) &&
    w93.S0.reg .rsp == some (.ptr 0 0) && w93.S0.reg .r14 == some (.ptr 0 496) &&
    loadSym w93.S0.mem 0 0 8 == .retAddr && writesWithin w93.S0 [(0, 0, 8)] &&
    w93.S0.regions == [1032, 32]) = true := by
  decide +kernel

theorem w98_ok : (keeps w98.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w98.S0.reg .rax == some (.bin .add .W64 (.load 0 16 8) (.lit 1)) && w98.S0.reg .rsp == some (.ptr 0 8) &&
w98.S0.reg .r12 == some (.bin .sub .W64 (.reg .r12) (.bin .and .W64 (.bin .add .W64 (.reg .r12) (.lit 3)) (.lit
      18446744073709551612))) && w98.S0.reg .r14 == some (.ptr 0 496) && w98.S0.mem == [] &&
    w98.S0.regions == [1032] &&
    keeps w98.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w98.S1.reg .rax == some (.bin .and .W64 (.bin .add .W64 (.reg .r12) (.lit 3)) (.lit 18446744073709551612)) &&
    w98.S1.reg .rsp == some (.ptr 0 8) &&
w98.S1.reg .r12 == some (.bin .sub .W64 (.reg .r12) (.bin .and .W64 (.bin .add .W64 (.reg .r12) (.lit 3)) (.lit
      18446744073709551612))) && w98.S1.reg .r14 == some (.ptr 0 496) && w98.S1.mem == [] &&
    w98.S1.regions == [1032] && keeps w98.S2 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
w98.S2.reg .rbx == some (.bin .add .W64 (.load 0 48 8) (.bin .shl .W64 (.bin .add .W64 (.load 0 16 8) (.bin .mul .W64
      (.load 0 16 8) (.lit 4))) (.lit 4))) && w98.S2.reg .rsp == some (.ptr 0 8) &&
    w98.S2.reg .r12 == some (.lit 2) && w98.S2.reg .r14 == some (.ptr 0 496) && writesWithin w98.S2 [(0, 8, 16)] &&
    w98.S2.regions == [1032]) = true := by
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

theorem w158_ok : (keeps w158.S0 [.rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w158.S0.reg .rax == some (.un .tzcnt .W64 (.load 0 40 8)) && w158.S0.reg .rbx == some (.ptr 0 520) &&
    w158.S0.reg .rdx == some (.lit 200) && w158.S0.reg .rsi == some (.ptr 0 520) &&
    w158.S0.reg .rdi == some (.ptr 0 752) && w158.S0.reg .rsp == some (.ptr 0 0) &&
    w158.S0.reg .r13 == some (.ptr 0 752) &&
    loadSym w158.S0.mem 0 0 8 == .retAddr && loadSym w158.S0.mem 0 168 8 == .un .tzcnt .W64 (.load 0 40 8) &&
    writesWithin w158.S0 [(0, 0, 8), (0, 168, 176)] && w158.S0.regions == [1032]) = true := by
  decide +kernel

theorem w168_ok : (keeps w168.S0 [.rbp, .r8, .r9, .r10, .r11, .r15] && w168.S0.reg .rax == some (.load 0 720 8) &&
    w168.S0.reg .rbx == some (.ptr 0 520) && w168.S0.reg .rcx == some (.lit 4) &&
    w168.S0.reg .rdx == some (.lit 0) && w168.S0.reg .rsi == some (.lit 0) &&
    w168.S0.reg .rdi == some (.ptr 0 728) && w168.S0.reg .rsp == some (.ptr 0 0) &&
    w168.S0.reg .r12 == some (.ptr 0 728) && w168.S0.reg .r13 == some (.ptr 0 752) &&
    w168.S0.reg .r14 == some (.lit 0) && loadSym w168.S0.mem 0 0 8 == .retAddr &&
    loadSym w168.S0.mem 0 744 8 == .load 0 512 8 && loadSym w168.S0.mem 0 736 8 == .load 0 504 8 &&
    loadSym w168.S0.mem 0 728 8 == .load 0 496 8 && loadSym w168.S0.mem 0 952 8 == .load 0 720 8 &&
    writesWithin w168.S0 [(0, 0, 8), (0, 728, 752), (0, 952, 960)] && w168.S0.regions == [1032]) = true := by
  decide +kernel

theorem w183_ok : (keeps w183.S0 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w183.S0.reg .rax == some (.load 0 952 8) && w183.S0.reg .rbx == some (.lit 0) &&
    w183.S0.reg .rsp == some (.ptr 0 8) &&
    w183.S0.reg .r12 == some (.bin .add .W64 (.bin .mul .W64 (.load 0 952 8) (.lit 4)) (.lit 18446744073709551612)) &&
    w183.S0.reg .r13 == some (.ptr 0 752) && w183.S0.reg .r15 == some (.lit 18446744073709551615) &&
    w183.S0.mem == [] && w183.S0.regions == [1032]) = true := by
  decide +kernel

theorem w187_ok : (keeps w187.S0 [.rax, .rbp, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w187.S0.reg .rbx == some (.bin .add .W64 (.lit 64) (.reg .rbx)) &&
w187.S0.reg .rcx == some (.ite (.cmp .addC .W64 (.lit 64) (.reg .rbx)) (.reg .r15) (.bin .add .W64 (.lit 64) (.reg
      .rbx))) && w187.S0.reg .rdx == some (.reg .r14) && w187.S0.reg .rsi == some (.reg .r12) &&
    w187.S0.reg .rdi == some (.ptr 0 752) && w187.S0.reg .rsp == some (.ptr 0 0) &&
    w187.S0.reg .r8 == some (.lit 3) && w187.S0.reg .r13 == some (.ptr 0 752) &&
    loadSym w187.S0.mem 0 0 8 == .retAddr && writesWithin w187.S0 [(0, 0, 8)] &&
    w187.S0.regions == [1032]) = true := by
  decide +kernel

theorem w196_ok : (keeps w196.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w196.S0.reg .rsp == some (.ptr 0 8) && w196.S0.reg .r13 == some (.ptr 0 752) &&
    w196.S0.reg .r14 == some (.reg .rbx) && w196.S0.mem == [] && w196.S0.regions == [1032] &&
    keeps w196.S1 [.rax, .rbx, .r8, .r9, .r10, .r11] && w196.S1.reg .rcx == some (.lit 4) &&
    w196.S1.reg .rdx == some (.lit 0) && w196.S1.reg .rsi == some (.reg .rdx) &&
    w196.S1.reg .rdi == some (.ptr 0 496) && w196.S1.reg .rbp == some (.reg .rdx) &&
    w196.S1.reg .rsp == some (.ptr 0 0) && w196.S1.reg .r12 == some (.ptr 0 496) &&
    w196.S1.reg .r13 == some (.ptr 0 752) && w196.S1.reg .r14 == some (.reg .rbx) &&
    w196.S1.reg .r15 == some (.lit 0) && loadSym w196.S1.mem 0 0 8 == .retAddr && writesWithin w196.S1 [(0, 0, 8)] &&
    w196.S1.regions == [1032]) = true := by
  decide +kernel

theorem w207_ok : (keeps w207.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r15] &&
    w207.S0.reg .rdi == some (.ptr 0 520) && w207.S0.reg .rsp == some (.ptr 0 0) &&
    w207.S0.reg .r12 == some (.ptr 0 496) && w207.S0.reg .r13 == some (.ptr 0 752) &&
    w207.S0.reg .r14 == some (.ptr 0 520) && loadSym w207.S0.mem 0 0 8 == .retAddr &&
    writesWithin w207.S0 [(0, 0, 8)] && w207.S0.regions == [1032]) = true := by
  decide +kernel

theorem w210_ok : (keeps w210.S0 [.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r15] &&
    w210.S0.reg .rbx == some (.load 0 528 8) && w210.S0.reg .rsi == some (.lit 1) &&
    w210.S0.reg .rdi == some (.ptr 0 240) && w210.S0.reg .rsp == some (.ptr 0 0) &&
    w210.S0.reg .r12 == some (.lit 8) && w210.S0.reg .r13 == some (.load 0 520 8) &&
    w210.S0.reg .r14 == some (.ptr 0 240) && loadSym w210.S0.mem 0 0 8 == .retAddr &&
    loadSym w210.S0.mem 0 256 8 == .reg .r15 && loadSym w210.S0.mem 0 248 8 == .lit 8 &&
    loadSym w210.S0.mem 0 240 8 == .reg .r15 && loadSym w210.S0.mem 0 496 8 == .reg .r15 &&
    loadSym w210.S0.mem 0 512 8 == .load 0 528 8 && loadSym w210.S0.mem 0 504 8 == .load 0 520 8 &&
    loadSym w210.S0.mem 0 720 8 == .reg .r15 && loadSym w210.S0.mem 0 544 8 == .lit 0 &&
    loadSym w210.S0.mem 0 536 8 == .lit 0 && loadSym w210.S0.mem 0 528 8 == .lit 0 &&
    loadSym w210.S0.mem 0 520 8 == .lit 0 && loadSym w210.S0.mem 0 576 8 == .lit 0 &&
    loadSym w210.S0.mem 0 568 8 == .lit 0 && loadSym w210.S0.mem 0 560 8 == .lit 0 &&
    loadSym w210.S0.mem 0 552 8 == .lit 0 && loadSym w210.S0.mem 0 608 8 == .lit 0 &&
    loadSym w210.S0.mem 0 600 8 == .lit 0 && loadSym w210.S0.mem 0 592 8 == .lit 0 &&
    loadSym w210.S0.mem 0 584 8 == .lit 0 && loadSym w210.S0.mem 0 640 8 == .lit 0 &&
    loadSym w210.S0.mem 0 632 8 == .lit 0 && loadSym w210.S0.mem 0 624 8 == .lit 0 &&
    loadSym w210.S0.mem 0 616 8 == .lit 0 &&
    writesWithin w210.S0 [(0, 0, 8), (0, 240, 264), (0, 496, 648), (0, 720, 728)] &&
    w210.S0.regions == [1032]) = true := by
  decide +kernel

theorem w230_ok : (keeps w230.S0 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w230.S0.reg .rax == some (.load 0 1024 8) &&
    w230.S0.reg .rcx == some (.bin .add .W64 (.load 0 256 8) (.lit 1)) &&
    w230.S0.reg .rdx == some (.bin .shl .W64 (.load 0 256 8) (.lit 4)) && w230.S0.reg .rsi == some (.load 2 16 8) &&
    w230.S0.reg .rdi == some (.ptr 0 112) && w230.S0.reg .rsp == some (.ptr 0 0) &&
    w230.S0.reg .r14 == some (.ptr 0 240) && loadSym w230.S0.mem 0 0 8 == .retAddr &&
    loadSym w230.S0.mem 0 80 8 == .reg .r15 && loadSym w230.S0.mem 0 72 8 == .reg .r12 &&
    loadSym w230.S0.mem 0 64 8 == .reg .r15 &&
    loadSym w230.S0.mem 0 256 8 == .bin .add .W64 (.load 0 256 8) (.lit 1) &&
    loadSym w230.S0.mem 1 8 8 == .reg .r15 && loadSym w230.S0.mem 1 0 8 == .reg .rbp &&
    writesWithin w230.S0 [(0, 0, 8), (0, 64, 88), (0, 256, 264), (1, 0, 16)] &&
    w230.S0.regions == [1032, 16, 24]) = true := by
  decide +kernel

theorem w245_ok : (keeps w245.S0 [.rax, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w245.S0.reg .rbx == some (.load 0 1016 8) && w245.S0.reg .rcx == some (.load 0 1016 8) &&
    w245.S0.reg .rdx == some (.reg .rbx) && w245.S0.reg .rsi == some (.reg .r13) &&
    w245.S0.reg .rdi == some (.ptr 0 264) && w245.S0.reg .rsp == some (.ptr 0 0) &&
    w245.S0.reg .r14 == some (.ptr 0 264) && loadSym w245.S0.mem 0 0 8 == .retAddr &&
    writesWithin w245.S0 [(0, 0, 8)] && w245.S0.regions == [1032]) = true := by
  decide +kernel

theorem w252_ok : (keeps w252.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w252.S0.reg .rax == some (.load 0 272 8) && w252.S0.reg .rbx == some (.ptr 0 496) &&
    w252.S0.reg .rbp == some (.load 0 1024 8) && w252.S0.reg .rsp == some (.ptr 0 8) &&
    w252.S0.reg .r12 == some (.ptr 0 64) && w252.S0.reg .r13 == some (.ptr 0 112) &&
    w252.S0.reg .r14 == some (.ptr 0 240) && w252.S0.reg .r15 == some (.lit 10) &&
    loadSym w252.S0.mem 0 56 8 == .load 0 272 8 && loadSym w252.S0.mem 0 184 8 == .load 0 264 8 &&
    writesWithin w252.S0 [(0, 56, 64), (0, 184, 192)] && w252.S0.regions == [1032] &&
    keeps w252.S1 [.rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w252.S1.reg .rax == some (.load 0 272 8) && w252.S1.reg .rdi == some (.load 0 272 8) &&
    w252.S1.reg .rsp == some (.ptr 0 0) && w252.S1.reg .r14 == some (.ptr 0 264) &&
    loadSym w252.S1.mem 0 0 8 == .retAddr && loadSym w252.S1.mem 0 56 8 == .load 0 272 8 &&
    loadSym w252.S1.mem 0 184 8 == .load 0 264 8 && writesWithin w252.S1 [(0, 0, 8), (0, 56, 64), (0, 184, 192)] &&
    w252.S1.regions == [1032] && keeps w252.S2 [.rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12] &&
    w252.S2.reg .rax == some (.bin .add .W64 (.lit 1024) (.load 0 128 8)) && w252.S2.reg .rbp == some (.lit 0) &&
    w252.S2.reg .rsp == some (.ptr 0 8) && w252.S2.reg .r13 == some (.lit 0) &&
    w252.S2.reg .r14 == some (.bin .shl .W64 (.load 0 280 8) (.lit 4)) && w252.S2.reg .r15 == some (.load 0 272 8) &&
    loadSym w252.S2.mem 0 8 8 == .bin .add .W64 (.lit 1024) (.load 0 128 8) &&
    loadSym w252.S2.mem 0 24 8 == .load 0 128 8 && loadSym w252.S2.mem 0 16 8 == .load 0 120 8 &&
loadSym w252.S2.mem 0 32 8 == .bin .add .W64 (.bin .mul .W64 (.load 0 1016 8) (.lit 8)) (.bin .mul .W64 (.bin .mul
      .W64 (.load 0 1016 8) (.lit 8)) (.lit 4)) && loadSym w252.S2.mem 0 56 8 == .load 0 272 8 &&
    loadSym w252.S2.mem 0 184 8 == .load 0 264 8 && writesWithin w252.S2 [(0, 8, 40), (0, 56, 64), (0, 184, 192)] &&
    w252.S2.regions == [1032]) = true := by
  decide +kernel

theorem w274_ok : (keeps w274.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w274.S0.reg .rbx == some (.ptr 0 496) && w274.S0.reg .rbp == some (.load 0 1024 8) &&
    w274.S0.reg .rsp == some (.ptr 0 8) && w274.S0.reg .r12 == some (.ptr 0 64) &&
    w274.S0.reg .r13 == some (.ptr 0 112) && w274.S0.reg .r14 == some (.ptr 0 240) &&
    w274.S0.reg .r15 == some (.lit 10) && w274.S0.mem == [] && w274.S0.regions == [1032, 24, 16] && csOk w274.S1 &&
    keeps w274.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w274.S1.reg .rdi == some (.load 0 56 8) &&
    w274.S1.reg .rsp == some (.ptr 0 0) && loadSym w274.S1.mem 0 0 8 == .retAddr &&
    writesWithin w274.S1 [(0, 0, 8)] && w274.S1.regions == [1032, 24, 16] && csOk w274.S2 &&
    keeps w274.S2 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w274.S2.reg .rax == some (.load 0 48 8) &&
    w274.S2.reg .rsp == some (.ptr 0 8) && w274.S2.mem == [] && w274.S2.regions == [1032, 24, 16] &&
    keeps w274.S3 [.rcx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] && w274.S3.reg .rax == some (.load 0 48 8) &&
    w274.S3.reg .rbx == some (.load 2 0 8) && w274.S3.reg .rdx == some (.lit 10) &&
    w274.S3.reg .rsi == some (.load 1 8 8) && w274.S3.reg .rdi == some (.ptr 0 264) &&
    w274.S3.reg .rsp == some (.ptr 0 0) && w274.S3.reg .r12 == some (.load 2 8 8) &&
    loadSym w274.S3.mem 0 0 8 == .retAddr && writesWithin w274.S3 [(0, 0, 8)] &&
    w274.S3.regions == [1032, 24, 16]) = true := by
  decide +kernel

theorem w286_ok : (csOk w286.S0 && keeps w286.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w286.S0.reg .rsp == some (.ptr 0 8) && w286.S0.mem == [] && w286.S0.regions == [1032] && csOk w286.S1 &&
    keeps w286.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w286.S1.reg .rax == some (.bin .add .W64 (.lit 18446744073709550592) (.load 0 8 8)) &&
    w286.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym w286.S1.mem 0 8 8 == .bin .add .W64 (.lit 18446744073709550592) (.load 0 8 8) &&
    writesWithin w286.S1 [(0, 8, 16)] && w286.S1.regions == [1032] &&
    keeps w286.S2 [.rbp, .r10, .r11, .r12, .r13, .r14, .r15] && w286.S2.reg .rax == some (.load 0 272 8) &&
    w286.S2.reg .rbx == some (.load 0 272 8) && w286.S2.reg .rcx == some (.reg .r12) &&
    w286.S2.reg .rdx == some (.reg .rbx) && w286.S2.reg .rsi == some (.lit 1024) &&
    w286.S2.reg .rdi == some (.load 0 16 8) && w286.S2.reg .rsp == some (.ptr 0 0) &&
    w286.S2.reg .r8 == some (.load 0 272 8) && w286.S2.reg .r9 == some (.load 0 280 8) &&
    loadSym w286.S2.mem 0 0 8 == .retAddr &&
    loadSym w286.S2.mem 0 8 8 == .bin .add .W64 (.lit 18446744073709550592) (.load 0 8 8) &&
    writesWithin w286.S2 [(0, 0, 16)] && w286.S2.regions == [1032]) = true := by
  decide +kernel

theorem w302_ok : (keeps w302.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12] &&
    w302.S0.reg .rbp == some (.bin .add .W64 (.lit 1024) (.reg .rbp)) && w302.S0.reg .rsp == some (.ptr 0 8) &&
    w302.S0.reg .r13 == some (.bin .add .W64 (.lit 40) (.reg .r13)) &&
    w302.S0.reg .r14 == some (.bin .add .W64 (.lit 18446744073709551600) (.reg .r14)) &&
    w302.S0.reg .r15 == some (.bin .add .W64 (.lit 16) (.reg .r15)) &&
    loadSym w302.S0.mem 0 16 8 == .bin .add .W64 (.lit 16384) (.load 0 16 8) && writesWithin w302.S0 [(0, 16, 24)] &&
    w302.S0.regions == [1032] && keeps w302.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w302.S1.reg .rbx == some (.ptr 0 496) && w302.S1.reg .rbp == some (.load 0 1024 8) &&
    w302.S1.reg .rsp == some (.ptr 0 8) && w302.S1.reg .r12 == some (.ptr 0 64) &&
    w302.S1.reg .r13 == some (.ptr 0 112) && w302.S1.reg .r14 == some (.ptr 0 240) &&
    w302.S1.reg .r15 == some (.lit 10) && loadSym w302.S1.mem 0 16 8 == .bin .add .W64 (.lit 16384) (.load 0 16 8) &&
    writesWithin w302.S1 [(0, 16, 24)] && w302.S1.regions == [1032] &&
    keeps w302.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12] &&
    w302.S2.reg .rdi == some (.load 0 56 8) && w302.S2.reg .rbp == some (.bin .add .W64 (.lit 1024) (.reg .rbp)) &&
    w302.S2.reg .rsp == some (.ptr 0 0) && w302.S2.reg .r13 == some (.bin .add .W64 (.lit 40) (.reg .r13)) &&
    w302.S2.reg .r14 == some (.bin .add .W64 (.lit 18446744073709551600) (.reg .r14)) &&
    w302.S2.reg .r15 == some (.bin .add .W64 (.lit 16) (.reg .r15)) && loadSym w302.S2.mem 0 0 8 == .retAddr &&
    loadSym w302.S2.mem 0 16 8 == .bin .add .W64 (.lit 16384) (.load 0 16 8) &&
    writesWithin w302.S2 [(0, 0, 8), (0, 16, 24)] && w302.S2.regions == [1032] && csOk w302.S3 &&
    keeps w302.S3 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w302.S3.reg .rdi == some (.reg .rbx) &&
    w302.S3.reg .rsp == some (.ptr 0 0) && loadSym w302.S3.mem 0 0 8 == .retAddr &&
    writesWithin w302.S3 [(0, 0, 8)] && w302.S3.regions == [1032]) = true := by
  decide +kernel

theorem w306_ok : (keeps w306.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12] &&
    w306.S0.reg .rbp == some (.bin .add .W64 (.lit 1024) (.reg .rbp)) && w306.S0.reg .rsp == some (.ptr 0 8) &&
    w306.S0.reg .r13 == some (.bin .add .W64 (.lit 40) (.reg .r13)) &&
    w306.S0.reg .r14 == some (.bin .add .W64 (.lit 18446744073709551600) (.reg .r14)) &&
    w306.S0.reg .r15 == some (.bin .add .W64 (.lit 16) (.reg .r15)) &&
    loadSym w306.S0.mem 0 16 8 == .bin .add .W64 (.lit 16384) (.load 0 16 8) && writesWithin w306.S0 [(0, 16, 24)] &&
    w306.S0.regions == [1032] && keeps w306.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w306.S1.reg .rbx == some (.ptr 0 496) && w306.S1.reg .rbp == some (.load 0 1024 8) &&
    w306.S1.reg .rsp == some (.ptr 0 8) && w306.S1.reg .r12 == some (.ptr 0 64) &&
    w306.S1.reg .r13 == some (.ptr 0 112) && w306.S1.reg .r14 == some (.ptr 0 240) &&
    w306.S1.reg .r15 == some (.lit 10) && loadSym w306.S1.mem 0 16 8 == .bin .add .W64 (.lit 16384) (.load 0 16 8) &&
    writesWithin w306.S1 [(0, 16, 24)] && w306.S1.regions == [1032] &&
    keeps w306.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12] &&
    w306.S2.reg .rdi == some (.load 0 56 8) && w306.S2.reg .rbp == some (.bin .add .W64 (.lit 1024) (.reg .rbp)) &&
    w306.S2.reg .rsp == some (.ptr 0 0) && w306.S2.reg .r13 == some (.bin .add .W64 (.lit 40) (.reg .r13)) &&
    w306.S2.reg .r14 == some (.bin .add .W64 (.lit 18446744073709551600) (.reg .r14)) &&
    w306.S2.reg .r15 == some (.bin .add .W64 (.lit 16) (.reg .r15)) && loadSym w306.S2.mem 0 0 8 == .retAddr &&
    loadSym w306.S2.mem 0 16 8 == .bin .add .W64 (.lit 16384) (.load 0 16 8) &&
    writesWithin w306.S2 [(0, 0, 8), (0, 16, 24)] && w306.S2.regions == [1032]) = true := by
  decide +kernel

theorem w319_ok : (keeps w319.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w319.S0.reg .rbx == some (.ptr 0 496) && w319.S0.reg .rbp == some (.load 0 1024 8) &&
    w319.S0.reg .rsp == some (.ptr 0 8) && w319.S0.reg .r12 == some (.ptr 0 64) &&
    w319.S0.reg .r13 == some (.ptr 0 112) && w319.S0.reg .r14 == some (.ptr 0 240) &&
    w319.S0.reg .r15 == some (.lit 10) && w319.S0.mem == [] && w319.S0.regions == [1032]) = true := by
  decide +kernel

theorem w326_ok : (keeps w326.S0 [.rax, .rbp, .r9, .r10, .r11, .r15] && w326.S0.reg .rbx == some (.ptr 0 496) &&
    w326.S0.reg .rcx == some (.reg .rbp) && w326.S0.reg .rdx == some (.ptr 0 64) &&
    w326.S0.reg .rsi == some (.ptr 0 240) && w326.S0.reg .rdi == some (.ptr 0 496) &&
    w326.S0.reg .rsp == some (.ptr 0 0) && w326.S0.reg .r8 == some (.ptr 0 112) &&
    w326.S0.reg .r12 == some (.ptr 0 64) && w326.S0.reg .r13 == some (.ptr 0 112) &&
    w326.S0.reg .r14 == some (.ptr 0 240) && loadSym w326.S0.mem 0 0 8 == .retAddr &&
    writesWithin w326.S0 [(0, 0, 8)] && w326.S0.regions == [1032]) = true := by
  decide +kernel

theorem w333_ok : (keeps w333.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11] &&
    w333.S0.reg .rbx == some (.ptr 0 496) && w333.S0.reg .rsp == some (.ptr 0 8) &&
    w333.S0.reg .r12 == some (.ptr 0 64) && w333.S0.reg .r13 == some (.ptr 0 112) &&
    w333.S0.reg .r14 == some (.ptr 0 240) && w333.S0.reg .r15 == some (.bin .sub .W64 (.reg .r15) (.lit 1)) &&
    w333.S0.mem == [] && w333.S0.regions == [1032] &&
    keeps w333.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11] &&
    w333.S1.reg .rbx == some (.ptr 0 496) && w333.S1.reg .rsp == some (.ptr 0 8) &&
    w333.S1.reg .r12 == some (.load 0 40 8) && w333.S1.reg .r13 == some (.ptr 0 112) &&
    w333.S1.reg .r14 == some (.ptr 0 240) && w333.S1.reg .r15 == some (.bin .sub .W64 (.reg .r15) (.lit 1)) &&
    w333.S1.mem == [] && w333.S1.regions == [1032] && keeps w333.S2 [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11] &&
    w333.S2.reg .rbx == some (.ptr 0 496) && w333.S2.reg .rsi == some (.bin .shr .W64 (.load 0 40 8) (.lit 10)) &&
    w333.S2.reg .rdi == some (.ptr 0 136) && w333.S2.reg .rbp == some (.bin .shr .W64 (.load 0 40 8) (.lit 14)) &&
    w333.S2.reg .rsp == some (.ptr 0 0) && w333.S2.reg .r12 == some (.load 0 40 8) &&
    w333.S2.reg .r13 == some (.ptr 0 112) && w333.S2.reg .r14 == some (.ptr 0 240) &&
    w333.S2.reg .r15 == some (.bin .sub .W64 (.reg .r15) (.lit 1)) && loadSym w333.S2.mem 0 0 8 == .retAddr &&
    writesWithin w333.S2 [(0, 0, 8)] && w333.S2.regions == [1032]) = true := by
  decide +kernel

theorem w344_ok : (keeps w344.S0 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w344.S0.reg .rbx == some (.ptr 0 496) && w344.S0.reg .rdx == some (.load 0 80 8) &&
    w344.S0.reg .rsi == some (.load 0 72 8) && w344.S0.reg .rdi == some (.ptr 0 264) &&
    w344.S0.reg .rsp == some (.ptr 0 0) && w344.S0.reg .r13 == some (.ptr 0 112) &&
    w344.S0.reg .r14 == some (.ptr 0 264) && loadSym w344.S0.mem 0 0 8 == .retAddr &&
    writesWithin w344.S0 [(0, 0, 8)] && w344.S0.regions == [1032]) = true := by
  decide +kernel

theorem w349_ok : (keeps w349.S0 [.rax, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w349.S0.reg .rbx == some (.load 0 272 8) &&
    w349.S0.reg .rdx == some (.bin .add .W64 (.load 0 272 8) (.bin .shl .W64 (.load 0 280 8) (.lit 4))) &&
    w349.S0.reg .rsi == some (.load 0 272 8) && w349.S0.reg .rdi == some (.ptr 0 216) &&
    w349.S0.reg .rsp == some (.ptr 0 0) && w349.S0.reg .r13 == some (.ptr 0 112) &&
    w349.S0.reg .r14 == some (.ptr 0 264) && loadSym w349.S0.mem 0 0 8 == .retAddr &&
    writesWithin w349.S0 [(0, 0, 8)] && w349.S0.regions == [1032]) = true := by
  decide +kernel

theorem w356_ok : (keeps w356.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11] &&
    w356.S0.reg .rax == some (.lit 1152921504606715904) && w356.S0.reg .rsp == some (.ptr 0 8) &&
    w356.S0.reg .r13 == some (.ptr 0 112) && w356.S0.reg .r14 == some (.ptr 0 264) &&
w356.S0.reg .r15 == some (.bin .add .W64 (.bin .shl .W64 (.reg .rbp) (.lit 10)) (.bin .mul .W64 (.bin .shl .W64 (.reg
      .rbp) (.lit 10)) (.lit 2))) && w356.S0.mem == [] && w356.S0.regions == [1032] &&
    keeps w356.S1 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11] &&
    w356.S1.reg .rax == some (.lit 1152921504606715904) && w356.S1.reg .rcx == some (.load 0 232 8) &&
    w356.S1.reg .rdi == some (.load 0 224 8) && w356.S1.reg .rsp == some (.ptr 0 8) &&
    w356.S1.reg .r13 == some (.ptr 0 112) && w356.S1.reg .r14 == some (.ptr 0 264) &&
w356.S1.reg .r15 == some (.bin .add .W64 (.bin .shl .W64 (.reg .rbp) (.lit 10)) (.bin .mul .W64 (.bin .shl .W64 (.reg
      .rbp) (.lit 10)) (.lit 2))) && loadSym w356.S1.mem 0 88 8 == .load 0 232 8 &&
    loadSym w356.S1.mem 0 200 8 == .load 0 232 8 && loadSym w356.S1.mem 0 192 8 == .load 0 224 8 &&
    writesWithin w356.S1 [(0, 88, 96), (0, 192, 208)] && w356.S1.regions == [1032] &&
    keeps w356.S2 [.rbx, .rsi, .rbp, .r8, .r9, .r10, .r11] && w356.S2.reg .rcx == some (.load 0 232 8) &&
    w356.S2.reg .rdx == some (.lit 0) && w356.S2.reg .rdi == some (.load 0 224 8) &&
    w356.S2.reg .rsp == some (.ptr 0 8) && w356.S2.reg .r13 == some (.ptr 0 112) &&
    w356.S2.reg .r14 == some (.ptr 0 264) &&
w356.S2.reg .r15 == some (.bin .add .W64 (.bin .shl .W64 (.reg .rbp) (.lit 10)) (.bin .mul .W64 (.bin .shl .W64 (.reg
      .rbp) (.lit 10)) (.lit 2))) && loadSym w356.S2.mem 0 88 8 == .load 0 232 8 &&
    loadSym w356.S2.mem 0 200 8 == .load 0 232 8 && loadSym w356.S2.mem 0 192 8 == .load 0 224 8 &&
    writesWithin w356.S2 [(0, 88, 96), (0, 192, 208)] && w356.S2.regions == [1032] &&
    keeps w356.S3 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w356.S3.reg .rdi == some (.reg .rbx) && w356.S3.reg .rsp == some (.ptr 0 0) &&
    w356.S3.reg .r13 == some (.ptr 0 112) && w356.S3.reg .r14 == some (.ptr 0 264) &&
    loadSym w356.S3.mem 0 0 8 == .retAddr && writesWithin w356.S3 [(0, 0, 8)] &&
    w356.S3.regions == [1032]) = true := by
  decide +kernel

theorem w360_ok : (keeps w360.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11] &&
    w360.S0.reg .rax == some (.lit 1152921504606715904) && w360.S0.reg .rsp == some (.ptr 0 8) &&
    w360.S0.reg .r13 == some (.ptr 0 112) && w360.S0.reg .r14 == some (.ptr 0 264) &&
w360.S0.reg .r15 == some (.bin .add .W64 (.bin .shl .W64 (.reg .rbp) (.lit 10)) (.bin .mul .W64 (.bin .shl .W64 (.reg
      .rbp) (.lit 10)) (.lit 2))) && w360.S0.mem == [] && w360.S0.regions == [1032] &&
    keeps w360.S1 [.rbx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11] &&
    w360.S1.reg .rax == some (.lit 1152921504606715904) && w360.S1.reg .rcx == some (.load 0 232 8) &&
    w360.S1.reg .rdi == some (.load 0 224 8) && w360.S1.reg .rsp == some (.ptr 0 8) &&
    w360.S1.reg .r13 == some (.ptr 0 112) && w360.S1.reg .r14 == some (.ptr 0 264) &&
w360.S1.reg .r15 == some (.bin .add .W64 (.bin .shl .W64 (.reg .rbp) (.lit 10)) (.bin .mul .W64 (.bin .shl .W64 (.reg
      .rbp) (.lit 10)) (.lit 2))) && loadSym w360.S1.mem 0 88 8 == .load 0 232 8 &&
    loadSym w360.S1.mem 0 200 8 == .load 0 232 8 && loadSym w360.S1.mem 0 192 8 == .load 0 224 8 &&
    writesWithin w360.S1 [(0, 88, 96), (0, 192, 208)] && w360.S1.regions == [1032] &&
    keeps w360.S2 [.rbx, .rsi, .rbp, .r8, .r9, .r10, .r11] && w360.S2.reg .rcx == some (.load 0 232 8) &&
    w360.S2.reg .rdx == some (.lit 0) && w360.S2.reg .rdi == some (.load 0 224 8) &&
    w360.S2.reg .rsp == some (.ptr 0 8) && w360.S2.reg .r13 == some (.ptr 0 112) &&
    w360.S2.reg .r14 == some (.ptr 0 264) &&
w360.S2.reg .r15 == some (.bin .add .W64 (.bin .shl .W64 (.reg .rbp) (.lit 10)) (.bin .mul .W64 (.bin .shl .W64 (.reg
      .rbp) (.lit 10)) (.lit 2))) && loadSym w360.S2.mem 0 88 8 == .load 0 232 8 &&
    loadSym w360.S2.mem 0 200 8 == .load 0 232 8 && loadSym w360.S2.mem 0 192 8 == .load 0 224 8 &&
    writesWithin w360.S2 [(0, 88, 96), (0, 192, 208)] && w360.S2.regions == [1032]) = true := by
  decide +kernel

theorem w378_ok : (keeps w378.S0 [.rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w378.S0.reg .rax == some (.lit 576460752303423487) && w378.S0.reg .rbx == some (.reg .rdi) &&
    w378.S0.reg .rsi == some (.lit 8) && w378.S0.reg .rdi == some (.bin .shl .W64 (.reg .rax) (.lit 4)) &&
    w378.S0.reg .rsp == some (.ptr 0 0) && w378.S0.reg .r13 == some (.bin .shl .W64 (.reg .rax) (.lit 4)) &&
    w378.S0.reg .r14 == some (.reg .rax) && loadSym w378.S0.mem 0 0 8 == .retAddr &&
    writesWithin w378.S0 [(0, 0, 8)] && w378.S0.regions == [1032] &&
    keeps w378.S1 [.rbp, .r8, .r9, .r10, .r11, .r15] && w378.S1.reg .rax == some (.ptr 0 192) &&
    w378.S1.reg .rbx == some (.lit 8) && w378.S1.reg .rcx == some (.reg .r12) &&
    w378.S1.reg .rdx == some (.ptr 0 264) &&
    w378.S1.reg .rsi == some (.un .trunc .W32 (.label X86.Code.F.New_call_20.sym)) &&
    w378.S1.reg .rdi == some (.reg .rax) && w378.S1.reg .rsp == some (.ptr 0 0) &&
    w378.S1.reg .r12 == some (.bin .shl .W64 (.reg .rbp) (.lit 4)) &&
    w378.S1.reg .r13 == some (.bin .shl .W64 (.reg .rax) (.lit 4)) && w378.S1.reg .r14 == some (.reg .rax) &&
    loadSym w378.S1.mem 0 0 8 == .retAddr && loadSym w378.S1.mem 0 296 8 == .lit 8 &&
    loadSym w378.S1.mem 0 288 8 == .ptr 0 192 && loadSym w378.S1.mem 0 280 8 == .ptr 0 88 &&
    loadSym w378.S1.mem 0 272 8 == .reg .r12 &&
    loadSym w378.S1.mem 0 264 8 == .bin .add .W64 (.load 0 176 8) (.bin .mul .W64 (.reg .r15) (.lit 8)) &&
    loadSym w378.S1.mem 0 40 8 == .reg .rdi && loadSym w378.S1.mem 0 8 8 == .lit 0 &&
    writesWithin w378.S1 [(0, 0, 16), (0, 40, 48), (0, 264, 304)] && w378.S1.regions == [1032] &&
    keeps w378.S2 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w378.S2.reg .rax == some (.lit 576460752303423487) && w378.S2.reg .rsp == some (.ptr 0 8) &&
    w378.S2.reg .r14 == some (.reg .rax) && w378.S2.mem == [] && w378.S2.regions == [1032]) = true := by
  decide +kernel

theorem w398_ok : (keeps w398.S0 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w398.S0.reg .rbx == some (.reg .rax) && w398.S0.reg .rdi == some (.reg .rbx) &&
    w398.S0.reg .rsp == some (.ptr 0 8) && loadSym w398.S0.mem 0 8 8 == .reg .r14 &&
    writesWithin w398.S0 [(0, 8, 16)] && w398.S0.regions == [1032] &&
    keeps w398.S1 [.rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] && w398.S1.reg .rax == some (.ptr 0 192) &&
    w398.S1.reg .rbx == some (.reg .rax) && w398.S1.reg .rcx == some (.reg .r12) &&
    w398.S1.reg .rdx == some (.ptr 0 264) &&
    w398.S1.reg .rsi == some (.un .trunc .W32 (.label X86.Code.F.New_call_20.sym)) &&
    w398.S1.reg .rdi == some (.reg .r14) && w398.S1.reg .rsp == some (.ptr 0 0) &&
    w398.S1.reg .r12 == some (.bin .shl .W64 (.reg .rbp) (.lit 4)) && loadSym w398.S1.mem 0 0 8 == .retAddr &&
    loadSym w398.S1.mem 0 296 8 == .reg .rax && loadSym w398.S1.mem 0 288 8 == .ptr 0 192 &&
    loadSym w398.S1.mem 0 280 8 == .ptr 0 88 && loadSym w398.S1.mem 0 272 8 == .reg .r12 &&
    loadSym w398.S1.mem 0 264 8 == .bin .add .W64 (.load 0 176 8) (.bin .mul .W64 (.reg .r15) (.lit 8)) &&
    loadSym w398.S1.mem 0 40 8 == .reg .rbx && loadSym w398.S1.mem 0 8 8 == .reg .r14 &&
    writesWithin w398.S1 [(0, 0, 16), (0, 40, 48), (0, 264, 304)] && w398.S1.regions == [1032]) = true := by
  decide +kernel

theorem w421_ok : (csOk w421.S0 && keeps w421.S0 [.rax, .rcx, .rdx, .rdi, .r8, .r9, .r10, .r11] &&
    w421.S0.reg .rsi == some (.load 0 152 8) && w421.S0.reg .rsp == some (.ptr 0 8) && w421.S0.mem == [] &&
    w421.S0.regions == [1032] && csOk w421.S1 && keeps w421.S1 [.rcx, .rdx, .r8, .r9, .r10, .r11] &&
    w421.S1.reg .rax == some (.bin .add .W64 (.reg .rbp) (.bin .mul .W64 (.reg .rbp) (.lit 2))) &&
    w421.S1.reg .rsi == some (.load 0 152 8) && w421.S1.reg .rdi == some (.ptr 0 88) &&
    w421.S1.reg .rsp == some (.ptr 0 0) && loadSym w421.S1.mem 0 0 8 == .retAddr &&
    loadSym w421.S1.mem 0 32 8 == .load 0 152 8 && writesWithin w421.S1 [(0, 0, 8), (0, 32, 40)] &&
    w421.S1.regions == [1032] && keeps w421.S2 [.rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w421.S2.reg .rax == some (.bin .add .W64 (.reg .rbp) (.bin .mul .W64 (.reg .rbp) (.lit 2))) &&
    w421.S2.reg .rbx == some (.load 0 152 8) && w421.S2.reg .rsi == some (.load 0 152 8) &&
    w421.S2.reg .rdi == some (.reg .rbx) && w421.S2.reg .rsp == some (.ptr 0 0) &&
    loadSym w421.S2.mem 0 0 8 == .retAddr && writesWithin w421.S2 [(0, 0, 8)] && w421.S2.regions == [1032] &&
    keeps w421.S3 [.rbx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
w421.S3.reg .rax == some (.bin .add .W64 (.load 0 144 8) (.bin .shl .W64 (.bin .add .W64 (.reg .rbp) (.bin .mul .W64
      (.reg .rbp) (.lit 2))) (.lit 4))) && w421.S3.reg .rcx == some (.reg .rbx) &&
    w421.S3.reg .rsi == some (.load 0 152 8) && w421.S3.reg .rsp == some (.ptr 0 8) &&
    w421.S3.reg .r12 == some (.bin .add .W64 (.load 0 144 8) (.bin .shl .W64 (.reg .r12) (.lit 4))) &&
    w421.S3.reg .r13 == some (.bin .add .W64 (.reg .rbx) (.reg .r13)) && w421.S3.mem == [] &&
    w421.S3.regions == [1032]) = true := by
  decide +kernel

theorem w435_ok : (csOk w435.S0 && keeps w435.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w435.S0.reg .rdi == some (.ptr 0 88) && w435.S0.reg .rsp == some (.ptr 0 0) &&
    loadSym w435.S0.mem 0 0 8 == .retAddr && loadSym w435.S0.mem 0 32 8 == .reg .rsi &&
    writesWithin w435.S0 [(0, 0, 8), (0, 32, 40)] && w435.S0.regions == [1032, 16, 16] &&
    keeps w435.S1 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w435.S1.reg .rbx == some (.reg .rsi) && w435.S1.reg .rdi == some (.reg .rbx) &&
    w435.S1.reg .rsp == some (.ptr 0 0) && loadSym w435.S1.mem 0 0 8 == .retAddr &&
    writesWithin w435.S1 [(0, 0, 8)] && w435.S1.regions == [1032, 16, 16] && csOk w435.S2 &&
    keeps w435.S2 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w435.S2.reg .rax == some (.bin .add .W64 (.lit 16) (.reg .rax)) &&
    w435.S2.reg .rcx == some (.bin .add .W64 (.lit 16) (.reg .rcx)) && w435.S2.reg .rsp == some (.ptr 0 8) &&
    loadSym w435.S2.mem 2 8 8 == .load 1 8 8 && loadSym w435.S2.mem 2 0 8 == .load 1 0 8 &&
    writesWithin w435.S2 [(2, 0, 16)] && w435.S2.regions == [1032, 16, 16] && csOk w435.S3 &&
    keeps w435.S3 [.rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w435.S3.reg .rax == some (.bin .add .W64 (.lit 16) (.reg .rax)) &&
    w435.S3.reg .rcx == some (.bin .add .W64 (.lit 16) (.reg .rcx)) && w435.S3.reg .rdi == some (.ptr 0 88) &&
    w435.S3.reg .rsp == some (.ptr 0 0) && loadSym w435.S3.mem 0 0 8 == .retAddr &&
    loadSym w435.S3.mem 0 32 8 == .reg .rsi && loadSym w435.S3.mem 2 8 8 == .load 1 8 8 &&
    loadSym w435.S3.mem 2 0 8 == .load 1 0 8 && writesWithin w435.S3 [(0, 0, 8), (0, 32, 40), (2, 0, 16)] &&
    w435.S3.regions == [1032, 16, 16] &&
    keeps w435.S4 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w435.S4.reg .rax == some (.bin .add .W64 (.lit 16) (.reg .rax)) && w435.S4.reg .rbx == some (.reg .rsi) &&
    w435.S4.reg .rcx == some (.bin .add .W64 (.lit 16) (.reg .rcx)) && w435.S4.reg .rdi == some (.reg .rbx) &&
    w435.S4.reg .rsp == some (.ptr 0 0) && loadSym w435.S4.mem 0 0 8 == .retAddr &&
    loadSym w435.S4.mem 2 8 8 == .load 1 8 8 && loadSym w435.S4.mem 2 0 8 == .load 1 0 8 &&
    writesWithin w435.S4 [(0, 0, 8), (2, 0, 16)] && w435.S4.regions == [1032, 16, 16]) = true := by
  decide +kernel

theorem w450_ok : (csOk w450.S0 && keeps w450.S0 [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11] &&
    w450.S0.reg .rsi == some (.reg .rbx) && w450.S0.reg .rdi == some (.ptr 0 88) &&
    w450.S0.reg .rsp == some (.ptr 0 0) && loadSym w450.S0.mem 0 0 8 == .retAddr &&
    loadSym w450.S0.mem 0 32 8 == .reg .rbx && writesWithin w450.S0 [(0, 0, 8), (0, 32, 40)] &&
    w450.S0.regions == [1032]) = true := by
  decide +kernel

theorem w455_ok : (keeps w455.S0 [.rbx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w455.S0.reg .rax == some (.load 0 168 8) && w455.S0.reg .rcx == some (.load 0 32 8) &&
    w455.S0.reg .rbp == some (.load 0 1024 8) && w455.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym w455.S0.mem 0 24 8 == .load 0 120 8 && writesWithin w455.S0 [(0, 24, 32)] && w455.S0.regions == [1032] &&
    keeps w455.S1 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w455.S1.reg .rax == some (.bin .add .W64 (.lit 18446744073709551606) (.load 0 168 8)) &&
    w455.S1.reg .rbx == some (.ptr 0 496) && w455.S1.reg .rcx == some (.load 0 32 8) &&
    w455.S1.reg .rbp == some (.load 0 1024 8) && w455.S1.reg .rsp == some (.ptr 0 8) &&
    w455.S1.reg .r12 == some (.ptr 0 136) && w455.S1.reg .r13 == some (.ptr 0 88) &&
    w455.S1.reg .r14 == some (.ptr 0 240) && w455.S1.reg .r15 == some (.ptr 0 64) &&
    loadSym w455.S1.mem 0 24 8 == .load 0 120 8 && writesWithin w455.S1 [(0, 24, 32)] && w455.S1.regions == [1032] &&
    keeps w455.S2 [.rbx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w455.S2.reg .rax == some (.load 0 120 8) && w455.S2.reg .rcx == some (.load 0 104 8) &&
    w455.S2.reg .rbp == some (.lit 0) && w455.S2.reg .rsp == some (.ptr 0 8) &&
    w455.S2.reg .r12 == some (.bin .add .W64 (.load 0 120 8) (.lit 8)) &&
    loadSym w455.S2.mem 0 16 8 == .load 0 104 8 && loadSym w455.S2.mem 0 8 8 == .load 0 96 8 &&
    loadSym w455.S2.mem 0 24 8 == .load 0 120 8 && writesWithin w455.S2 [(0, 8, 32)] &&
    w455.S2.regions == [1032]) = true := by
  decide +kernel

theorem w472_ok : (csOk w472.S0 && keeps w472.S0 [.rcx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w472.S0.reg .rax == some (.load 0 48 8) && w472.S0.reg .rdx == some (.load 1 16 8) &&
    w472.S0.reg .rsp == some (.ptr 0 8) && w472.S0.mem == [] && w472.S0.regions == [1032, 24, 16] &&
    keeps w472.S1 [.rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13] && w472.S1.reg .rax == some (.lit 160) &&
    w472.S1.reg .rdx == some (.bin .add .W64 (.lit 18446744073709551606) (.load 1 16 8)) &&
    w472.S1.reg .rsi == some (.bin .add .W64 (.lit 160) (.load 1 8 8)) && w472.S1.reg .rdi == some (.ptr 0 264) &&
    w472.S1.reg .rsp == some (.ptr 0 0) && w472.S1.reg .r14 == some (.load 2 0 8) &&
    w472.S1.reg .r15 == some (.load 2 8 8) && loadSym w472.S1.mem 0 0 8 == .retAddr &&
    writesWithin w472.S1 [(0, 0, 8)] && w472.S1.regions == [1032, 24, 16]) = true := by
  decide +kernel

theorem w485_ok : (keeps w485.S0 [.rax, .rbp, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w485.S0.reg .rbx == some (.load 0 272 8) && w485.S0.reg .rcx == some (.reg .r15) &&
    w485.S0.reg .rdx == some (.reg .r14) && w485.S0.reg .rsi == some (.load 0 16 8) &&
    w485.S0.reg .rdi == some (.load 0 8 8) && w485.S0.reg .rsp == some (.ptr 0 0) &&
    w485.S0.reg .r8 == some (.load 0 272 8) && w485.S0.reg .r9 == some (.load 0 280 8) &&
    loadSym w485.S0.mem 0 0 8 == .retAddr && writesWithin w485.S0 [(0, 0, 8)] &&
    w485.S0.regions == [1032]) = true := by
  decide +kernel

theorem w493_ok : (keeps w493.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w493.S0.reg .rbp == some (.bin .add .W64 (.lit 40) (.reg .rbp)) && w493.S0.reg .rsp == some (.ptr 0 8) &&
    w493.S0.reg .r12 == some (.bin .add .W64 (.lit 16) (.reg .r12)) && w493.S0.mem == [] &&
    w493.S0.regions == [1032] && keeps w493.S1 [.rbx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w493.S1.reg .rax == some (.load 0 168 8) && w493.S1.reg .rcx == some (.load 0 32 8) &&
    w493.S1.reg .rbp == some (.load 0 1024 8) && w493.S1.reg .rsp == some (.ptr 0 8) &&
    w493.S1.reg .r12 == some (.bin .add .W64 (.lit 16) (.reg .r12)) && w493.S1.mem == [] &&
    w493.S1.regions == [1032] && keeps w493.S2 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w493.S2.reg .rax == some (.bin .add .W64 (.lit 18446744073709551606) (.load 0 168 8)) &&
    w493.S2.reg .rbx == some (.ptr 0 496) && w493.S2.reg .rcx == some (.load 0 32 8) &&
    w493.S2.reg .rbp == some (.load 0 1024 8) && w493.S2.reg .rsp == some (.ptr 0 8) &&
    w493.S2.reg .r12 == some (.ptr 0 136) && w493.S2.reg .r13 == some (.ptr 0 88) &&
    w493.S2.reg .r14 == some (.ptr 0 240) && w493.S2.reg .r15 == some (.ptr 0 64) && w493.S2.mem == [] &&
    w493.S2.regions == [1032] && csOk w493.S3 && keeps w493.S3 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w493.S3.reg .rdi == some (.reg .rbx) && w493.S3.reg .rsp == some (.ptr 0 0) &&
    loadSym w493.S3.mem 0 0 8 == .retAddr && writesWithin w493.S3 [(0, 0, 8)] &&
    w493.S3.regions == [1032]) = true := by
  decide +kernel

theorem w497_ok : (keeps w497.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w497.S0.reg .rbp == some (.bin .add .W64 (.lit 40) (.reg .rbp)) && w497.S0.reg .rsp == some (.ptr 0 8) &&
    w497.S0.reg .r12 == some (.bin .add .W64 (.lit 16) (.reg .r12)) && w497.S0.mem == [] &&
    w497.S0.regions == [1032] && keeps w497.S1 [.rbx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w497.S1.reg .rax == some (.load 0 168 8) && w497.S1.reg .rcx == some (.load 0 32 8) &&
    w497.S1.reg .rbp == some (.load 0 1024 8) && w497.S1.reg .rsp == some (.ptr 0 8) &&
    w497.S1.reg .r12 == some (.bin .add .W64 (.lit 16) (.reg .r12)) && w497.S1.mem == [] &&
    w497.S1.regions == [1032] && keeps w497.S2 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w497.S2.reg .rax == some (.bin .add .W64 (.lit 18446744073709551606) (.load 0 168 8)) &&
    w497.S2.reg .rbx == some (.ptr 0 496) && w497.S2.reg .rcx == some (.load 0 32 8) &&
    w497.S2.reg .rbp == some (.load 0 1024 8) && w497.S2.reg .rsp == some (.ptr 0 8) &&
    w497.S2.reg .r12 == some (.ptr 0 136) && w497.S2.reg .r13 == some (.ptr 0 88) &&
    w497.S2.reg .r14 == some (.ptr 0 240) && w497.S2.reg .r15 == some (.ptr 0 64) && w497.S2.mem == [] &&
    w497.S2.regions == [1032]) = true := by
  decide +kernel

theorem w514_ok : (keeps w514.S0 [.rax, .r9, .r10, .r11] && w514.S0.reg .rbx == some (.ptr 0 496) &&
    w514.S0.reg .rcx == some (.ptr 0 136) && w514.S0.reg .rdx == some (.ptr 0 64) &&
    w514.S0.reg .rsi == some (.ptr 0 240) && w514.S0.reg .rdi == some (.ptr 0 496) &&
    w514.S0.reg .rbp == some (.reg .rax) && w514.S0.reg .rsp == some (.ptr 0 0) &&
    w514.S0.reg .r8 == some (.ptr 0 88) && w514.S0.reg .r12 == some (.ptr 0 136) &&
    w514.S0.reg .r13 == some (.ptr 0 88) && w514.S0.reg .r14 == some (.ptr 0 240) &&
    w514.S0.reg .r15 == some (.ptr 0 64) && loadSym w514.S0.mem 0 0 8 == .retAddr &&
    writesWithin w514.S0 [(0, 0, 8)] && w514.S0.regions == [1032]) = true := by
  decide +kernel

theorem w522_ok : (keeps w522.S0 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11] &&
    w522.S0.reg .rax == some (.bin .sub .W64 (.reg .rbp) (.lit 1)) && w522.S0.reg .rbx == some (.ptr 0 496) &&
    w522.S0.reg .rsp == some (.ptr 0 8) && w522.S0.reg .r12 == some (.ptr 0 136) &&
    w522.S0.reg .r13 == some (.ptr 0 88) && w522.S0.reg .r14 == some (.ptr 0 240) &&
    w522.S0.reg .r15 == some (.ptr 0 64) && w522.S0.mem == [] && w522.S0.regions == [1032] &&
    keeps w522.S1 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w522.S1.reg .rax == some (.bin .sub .W64 (.reg .rbp) (.lit 1)) && w522.S1.reg .rbx == some (.ptr 0 496) &&
    w522.S1.reg .rcx == some (.load 0 152 8) && w522.S1.reg .rbp == some (.load 0 1024 8) &&
    w522.S1.reg .rsp == some (.ptr 0 8) && w522.S1.reg .r12 == some (.ptr 0 136) &&
    w522.S1.reg .r13 == some (.ptr 0 88) && w522.S1.reg .r14 == some (.ptr 0 240) &&
    w522.S1.reg .r15 == some (.ptr 0 64) && w522.S1.mem == [] && w522.S1.regions == [1032]) = true := by
  decide +kernel

theorem w527_ok : (csOk w527.S0 && keeps w527.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w527.S0.reg .rsp == some (.ptr 0 8) && w527.S0.mem == [] && w527.S0.regions == [1032, 16] &&
    keeps w527.S1 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13] && w527.S1.reg .rax == some (.lit 0) &&
    w527.S1.reg .rcx == some (.ptr 0 240) && w527.S1.reg .rdx == some (.lit 16) &&
    w527.S1.reg .rsi == some (.un .trunc .W32 (.label ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.27")) &&
    w527.S1.reg .rdi == some (.ptr 0 192) && w527.S1.reg .rsp == some (.ptr 0 0) &&
    w527.S1.reg .r12 == some (.load 1 8 8) && w527.S1.reg .r14 == some (.load 0 144 8) &&
    w527.S1.reg .r15 == some (.load 1 0 8) && loadSym w527.S1.mem 0 0 8 == .retAddr &&
    loadSym w527.S1.mem 0 208 8 == .lit 0 && loadSym w527.S1.mem 0 200 8 == .lit 8 &&
    loadSym w527.S1.mem 0 192 8 == .lit 0 && writesWithin w527.S1 [(0, 0, 8), (0, 192, 216)] &&
    w527.S1.regions == [1032, 16]) = true := by
  decide +kernel

theorem w542_ok : (csOk w542.S0 && keeps w542.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w542.S0.reg .rdi == some (.lit 16) && w542.S0.reg .rsp == some (.ptr 0 0) &&
    loadSym w542.S0.mem 0 0 8 == .retAddr && writesWithin w542.S0 [(0, 0, 8)] &&
    w542.S0.regions == [1032]) = true := by
  decide +kernel

theorem w544_ok : (csOk w544.S0 && keeps w544.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w544.S0.reg .rsp == some (.ptr 0 8) && w544.S0.mem == [] && w544.S0.regions == [1032, 16] &&
    keeps w544.S1 [.rax, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w544.S1.reg .rbx == some (.ptr 0 192) && w544.S1.reg .rcx == some (.ptr 0 264) &&
    w544.S1.reg .rdx == some (.lit 12) &&
    w544.S1.reg .rsi == some (.un .trunc .W32 (.label ".Lanon.7a49f8768d5dc29dab6eac5d93ba9ced.28")) &&
    w544.S1.reg .rdi == some (.ptr 0 192) && w544.S1.reg .rsp == some (.ptr 0 0) &&
    loadSym w544.S1.mem 0 0 8 == .retAddr && loadSym w544.S1.mem 0 280 8 == .lit 1 &&
    loadSym w544.S1.mem 0 272 8 == .reg .rax && loadSym w544.S1.mem 0 264 8 == .lit 1 &&
    loadSym w544.S1.mem 1 8 8 == .reg .r12 && loadSym w544.S1.mem 1 0 8 == .reg .r15 &&
    writesWithin w544.S1 [(0, 0, 8), (0, 264, 288), (1, 0, 16)] && w544.S1.regions == [1032, 16]) = true := by
  decide +kernel

theorem w558_ok : (keeps w558.S0 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w558.S0.reg .rax == some (.load 0 208 8) && w558.S0.reg .rbx == some (.load 0 960 8) &&
    w558.S0.reg .rcx == some (.load 0 160 8) && w558.S0.reg .rbp == some (.load 0 1000 8) &&
    w558.S0.reg .rsp == some (.ptr 0 1016) && w558.S0.reg .r12 == some (.load 0 968 8) &&
    w558.S0.reg .r13 == some (.load 0 976 8) && w558.S0.reg .r14 == some (.load 0 984 8) &&
    w558.S0.reg .r15 == some (.load 0 992 8) && loadSym w558.S0.mem 1 56 8 == .reg .r12 &&
    loadSym w558.S0.mem 1 48 8 == .reg .r15 && loadSym w558.S0.mem 1 8 8 == .load 0 200 8 &&
    loadSym w558.S0.mem 1 0 8 == .load 0 192 8 && loadSym w558.S0.mem 1 16 8 == .load 0 208 8 &&
    loadSym w558.S0.mem 1 32 8 == .load 0 72 8 && loadSym w558.S0.mem 1 24 8 == .load 0 64 8 &&
    loadSym w558.S0.mem 1 40 8 == .load 0 80 8 && writesWithin w558.S0 [(1, 0, 64)] &&
    w558.S0.regions == [1032, 64, 16] &&
    keeps w558.S1 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w558.S1.reg .rax == some (.load 0 208 8) && w558.S1.reg .rbx == some (.ptr 0 192) &&
    w558.S1.reg .rcx == some (.load 0 160 8) && w558.S1.reg .rdi == some (.load 2 8 8) &&
    w558.S1.reg .rsp == some (.ptr 0 0) && loadSym w558.S1.mem 0 0 8 == .retAddr &&
    loadSym w558.S1.mem 1 56 8 == .reg .r12 && loadSym w558.S1.mem 1 48 8 == .reg .r15 &&
    loadSym w558.S1.mem 1 8 8 == .load 0 200 8 && loadSym w558.S1.mem 1 0 8 == .load 0 192 8 &&
    loadSym w558.S1.mem 1 16 8 == .load 0 208 8 && loadSym w558.S1.mem 1 32 8 == .load 0 72 8 &&
    loadSym w558.S1.mem 1 24 8 == .load 0 64 8 && loadSym w558.S1.mem 1 40 8 == .load 0 80 8 &&
    writesWithin w558.S1 [(0, 0, 8), (1, 0, 64)] && w558.S1.regions == [1032, 64, 16] &&
    keeps w558.S2 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w558.S2.reg .rax == some (.load 0 208 8) && w558.S2.reg .rbx == some (.ptr 0 192) &&
    w558.S2.reg .rcx == some (.load 0 160 8) && w558.S2.reg .rdi == some (.load 0 24 8) &&
    w558.S2.reg .rsp == some (.ptr 0 0) && loadSym w558.S2.mem 0 0 8 == .retAddr &&
    loadSym w558.S2.mem 1 56 8 == .reg .r12 && loadSym w558.S2.mem 1 48 8 == .reg .r15 &&
    loadSym w558.S2.mem 1 8 8 == .load 0 200 8 && loadSym w558.S2.mem 1 0 8 == .load 0 192 8 &&
    loadSym w558.S2.mem 1 16 8 == .load 0 208 8 && loadSym w558.S2.mem 1 32 8 == .load 0 72 8 &&
    loadSym w558.S2.mem 1 24 8 == .load 0 64 8 && loadSym w558.S2.mem 1 40 8 == .load 0 80 8 &&
    writesWithin w558.S2 [(0, 0, 8), (1, 0, 64)] && w558.S2.regions == [1032, 64, 16] &&
    keeps w558.S3 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w558.S3.reg .rax == some (.load 0 208 8) && w558.S3.reg .rbx == some (.ptr 0 192) &&
    w558.S3.reg .rcx == some (.load 0 160 8) && w558.S3.reg .rdi == some (.reg .r14) &&
    w558.S3.reg .rsp == some (.ptr 0 0) && loadSym w558.S3.mem 0 0 8 == .retAddr &&
    loadSym w558.S3.mem 1 56 8 == .reg .r12 && loadSym w558.S3.mem 1 48 8 == .reg .r15 &&
    loadSym w558.S3.mem 1 8 8 == .load 0 200 8 && loadSym w558.S3.mem 1 0 8 == .load 0 192 8 &&
    loadSym w558.S3.mem 1 16 8 == .load 0 208 8 && loadSym w558.S3.mem 1 32 8 == .load 0 72 8 &&
    loadSym w558.S3.mem 1 24 8 == .load 0 64 8 && loadSym w558.S3.mem 1 40 8 == .load 0 80 8 &&
    writesWithin w558.S3 [(0, 0, 8), (1, 0, 64)] && w558.S3.regions == [1032, 64, 16] &&
    keeps w558.S4 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w558.S4.reg .rax == some (.load 0 208 8) && w558.S4.reg .rbx == some (.ptr 0 192) &&
    w558.S4.reg .rcx == some (.load 0 160 8) && w558.S4.reg .rdi == some (.load 0 40 8) &&
    w558.S4.reg .rsp == some (.ptr 0 0) && loadSym w558.S4.mem 0 0 8 == .retAddr &&
    loadSym w558.S4.mem 1 56 8 == .reg .r12 && loadSym w558.S4.mem 1 48 8 == .reg .r15 &&
    loadSym w558.S4.mem 1 8 8 == .load 0 200 8 && loadSym w558.S4.mem 1 0 8 == .load 0 192 8 &&
    loadSym w558.S4.mem 1 16 8 == .load 0 208 8 && loadSym w558.S4.mem 1 32 8 == .load 0 72 8 &&
    loadSym w558.S4.mem 1 24 8 == .load 0 64 8 && loadSym w558.S4.mem 1 40 8 == .load 0 80 8 &&
    writesWithin w558.S4 [(0, 0, 8), (1, 0, 64)] && w558.S4.regions == [1032, 64, 16] &&
    keeps w558.S5 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w558.S5.reg .rax == some (.load 0 208 8) && w558.S5.reg .rbx == some (.ptr 0 192) &&
    w558.S5.reg .rcx == some (.load 0 160 8) && w558.S5.reg .rdi == some (.load 0 96 8) &&
    w558.S5.reg .rsp == some (.ptr 0 0) && loadSym w558.S5.mem 0 0 8 == .retAddr &&
    loadSym w558.S5.mem 1 56 8 == .reg .r12 && loadSym w558.S5.mem 1 48 8 == .reg .r15 &&
    loadSym w558.S5.mem 1 8 8 == .load 0 200 8 && loadSym w558.S5.mem 1 0 8 == .load 0 192 8 &&
    loadSym w558.S5.mem 1 16 8 == .load 0 208 8 && loadSym w558.S5.mem 1 32 8 == .load 0 72 8 &&
    loadSym w558.S5.mem 1 24 8 == .load 0 64 8 && loadSym w558.S5.mem 1 40 8 == .load 0 80 8 &&
    writesWithin w558.S5 [(0, 0, 8), (1, 0, 64)] && w558.S5.regions == [1032, 64, 16]) = true := by
  decide +kernel

theorem w573_ok : (keeps w573.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w573.S0.reg .rbx == some (.load 0 960 8) && w573.S0.reg .rbp == some (.load 0 1000 8) &&
    w573.S0.reg .rsp == some (.ptr 0 1016) && w573.S0.reg .r12 == some (.load 0 968 8) &&
    w573.S0.reg .r13 == some (.load 0 976 8) && w573.S0.reg .r14 == some (.load 0 984 8) &&
    w573.S0.reg .r15 == some (.load 0 992 8) && w573.S0.mem == [] && w573.S0.regions == [1032, 16] &&
    keeps w573.S1 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w573.S1.reg .rbx == some (.ptr 0 192) && w573.S1.reg .rdi == some (.load 1 8 8) &&
    w573.S1.reg .rsp == some (.ptr 0 0) && loadSym w573.S1.mem 0 0 8 == .retAddr &&
    writesWithin w573.S1 [(0, 0, 8)] && w573.S1.regions == [1032, 16] &&
    keeps w573.S2 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w573.S2.reg .rbx == some (.ptr 0 192) && w573.S2.reg .rdi == some (.load 0 24 8) &&
    w573.S2.reg .rsp == some (.ptr 0 0) && loadSym w573.S2.mem 0 0 8 == .retAddr &&
    writesWithin w573.S2 [(0, 0, 8)] && w573.S2.regions == [1032, 16] &&
    keeps w573.S3 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w573.S3.reg .rbx == some (.ptr 0 192) && w573.S3.reg .rdi == some (.reg .r14) &&
    w573.S3.reg .rsp == some (.ptr 0 0) && loadSym w573.S3.mem 0 0 8 == .retAddr &&
    writesWithin w573.S3 [(0, 0, 8)] && w573.S3.regions == [1032, 16] &&
    keeps w573.S4 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w573.S4.reg .rbx == some (.ptr 0 192) && w573.S4.reg .rdi == some (.load 0 40 8) &&
    w573.S4.reg .rsp == some (.ptr 0 0) && loadSym w573.S4.mem 0 0 8 == .retAddr &&
    writesWithin w573.S4 [(0, 0, 8)] && w573.S4.regions == [1032, 16]) = true := by
  decide +kernel

theorem w578_ok : (keeps w578.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w578.S0.reg .rbx == some (.load 0 960 8) && w578.S0.reg .rbp == some (.load 0 1000 8) &&
    w578.S0.reg .rsp == some (.ptr 0 1016) && w578.S0.reg .r12 == some (.load 0 968 8) &&
    w578.S0.reg .r13 == some (.load 0 976 8) && w578.S0.reg .r14 == some (.load 0 984 8) &&
    w578.S0.reg .r15 == some (.load 0 992 8) && w578.S0.mem == [] && w578.S0.regions == [1032, 16] &&
    keeps w578.S1 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w578.S1.reg .rbx == some (.ptr 0 192) && w578.S1.reg .rdi == some (.load 1 8 8) &&
    w578.S1.reg .rsp == some (.ptr 0 0) && loadSym w578.S1.mem 0 0 8 == .retAddr &&
    writesWithin w578.S1 [(0, 0, 8)] && w578.S1.regions == [1032, 16] &&
    keeps w578.S2 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w578.S2.reg .rbx == some (.ptr 0 192) && w578.S2.reg .rdi == some (.load 0 24 8) &&
    w578.S2.reg .rsp == some (.ptr 0 0) && loadSym w578.S2.mem 0 0 8 == .retAddr &&
    writesWithin w578.S2 [(0, 0, 8)] && w578.S2.regions == [1032, 16] &&
    keeps w578.S3 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w578.S3.reg .rbx == some (.ptr 0 192) && w578.S3.reg .rdi == some (.reg .r14) &&
    w578.S3.reg .rsp == some (.ptr 0 0) && loadSym w578.S3.mem 0 0 8 == .retAddr &&
    writesWithin w578.S3 [(0, 0, 8)] && w578.S3.regions == [1032, 16]) = true := by
  decide +kernel

theorem w583_ok : (keeps w583.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w583.S0.reg .rbx == some (.load 0 960 8) && w583.S0.reg .rbp == some (.load 0 1000 8) &&
    w583.S0.reg .rsp == some (.ptr 0 1016) && w583.S0.reg .r12 == some (.load 0 968 8) &&
    w583.S0.reg .r13 == some (.load 0 976 8) && w583.S0.reg .r14 == some (.load 0 984 8) &&
    w583.S0.reg .r15 == some (.load 0 992 8) && w583.S0.mem == [] && w583.S0.regions == [1032, 16] &&
    keeps w583.S1 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w583.S1.reg .rbx == some (.ptr 0 192) && w583.S1.reg .rdi == some (.load 1 8 8) &&
    w583.S1.reg .rsp == some (.ptr 0 0) && loadSym w583.S1.mem 0 0 8 == .retAddr &&
    writesWithin w583.S1 [(0, 0, 8)] && w583.S1.regions == [1032, 16] &&
    keeps w583.S2 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w583.S2.reg .rbx == some (.ptr 0 192) && w583.S2.reg .rdi == some (.load 0 24 8) &&
    w583.S2.reg .rsp == some (.ptr 0 0) && loadSym w583.S2.mem 0 0 8 == .retAddr &&
    writesWithin w583.S2 [(0, 0, 8)] && w583.S2.regions == [1032, 16]) = true := by
  decide +kernel

theorem w588_ok : (keeps w588.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w588.S0.reg .rbx == some (.load 0 960 8) && w588.S0.reg .rbp == some (.load 0 1000 8) &&
    w588.S0.reg .rsp == some (.ptr 0 1016) && w588.S0.reg .r12 == some (.load 0 968 8) &&
    w588.S0.reg .r13 == some (.load 0 976 8) && w588.S0.reg .r14 == some (.load 0 984 8) &&
    w588.S0.reg .r15 == some (.load 0 992 8) && w588.S0.mem == [] && w588.S0.regions == [1032, 16] &&
    keeps w588.S1 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w588.S1.reg .rbx == some (.ptr 0 192) && w588.S1.reg .rdi == some (.load 1 8 8) &&
    w588.S1.reg .rsp == some (.ptr 0 0) && loadSym w588.S1.mem 0 0 8 == .retAddr &&
    writesWithin w588.S1 [(0, 0, 8)] && w588.S1.regions == [1032, 16]) = true := by
  decide +kernel

theorem w593_ok : (keeps w593.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w593.S0.reg .rbx == some (.load 0 960 8) && w593.S0.reg .rbp == some (.load 0 1000 8) &&
    w593.S0.reg .rsp == some (.ptr 0 1016) && w593.S0.reg .r12 == some (.load 0 968 8) &&
    w593.S0.reg .r13 == some (.load 0 976 8) && w593.S0.reg .r14 == some (.load 0 984 8) &&
    w593.S0.reg .r15 == some (.load 0 992 8) && w593.S0.mem == [] && w593.S0.regions == [1032]) = true := by
  decide +kernel

end

end X86.Pilot.ADWalks
