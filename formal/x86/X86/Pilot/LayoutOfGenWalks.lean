module

public import X86.Spec.Kit
public import X86.Code.F.Layout_layout_of
public meta import X86.Code.F.Layout_layout_of
public meta import X86.Sym

/-!
# The walks of `Layout_layout_of`, generated

Written by `scripts/walkgen.py Layout_layout_of`: a draft for a pilot's walks module. Walk `wI` starts at directive
`I`; the cuts are the loop heads, the divisions, the frame's restores and joins. Region 0 is the stack: 960 bytes up
to the return address's end, RSP at its offset in each walk. Further regions are the aliases each walk's accesses
need.
-/

namespace X86.Pilot.LayoutOfGenWalks

open X86.Sym X86.Code.F.Layout_layout_of

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry. -/
def S0 : SState := (init [960] [(.rsp, .ptr 0 952)]).withAlign 0 4
/-- Walk `w12` from directive 12, `.LLayout_layout_of_1:`; regions 1 at `.bin .add .W64 (.reg .rcx) (.reg .rax)`,
2 at `.bin .add .W64 (.reg .rax) (.label ".Lanon.3825c34f5a8ce124acc549245dc313b3.127")`, 3 at `.bin .add .W64
(.ptr 0 16) (.reg .rax)`. -/
def S12 : SState := ((((init [960, 8, 8, 464] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg
    .rcx) (.reg .rax)) 1 0).withAlias (.bin .add .W64 (.reg .rax) (.label
    ".Lanon.3825c34f5a8ce124acc549245dc313b3.127" )) 2 0).withAlias (.bin .add .W64 (.ptr 0 16) (.reg .rax)) 3 0
/-- Walk `w34` from directive 34, `leaq 296(%rsp), %rdi`. -/
def S34 : SState := (init [960] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w41` from directive 41, `leaq 320(%rsp), %rax`. -/
def S41 : SState := (init [960] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w50` from directive 50, `.LLayout_layout_of_3:`; regions 1 at `.bin .add .W64 (.ptr 0 16) (.reg .rbp)`. -/
def S50 : SState := ((init [960, 441] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add
    .W64 (.ptr 0 16) (.reg .rbp)) 1 0
/-- Walk `w55` from directive 55, `movq .Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.8(,%rbp,8), %rax`; regions 1 at
`.bin .add .W64 (.bin .mul .W64 (.reg .rbp) (.lit 8)) (.label ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.8")`, 2
at `.bin .add .W64 (.ptr 0 16) (.bin .shl .W32 (.reg .rbx) (.lit 4))`, 3 at `.bin .add .W64 (.reg .rbx)
(.label ".Lswitch.table._RNvNtNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu6layout9layout_of")`, 4 at `.bin .add
.W64 (.reg .rbx) (.label
".Lswitch.table._RNvNtNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu6layout9layout_of.807")`, 5 at `.bin .add .W64
(.ptr 0 16) (.bin .mul .W64 (.reg .rbp) (.lit 8))`, 6 at `.bin .add .W64 (.load 0 144 8) (.bin .mul .W64 (.reg
.rbp) (.lit 8))`. -/
def S55 : SState := (((((((init [960, 8, 520, 1, 1, 464, 8] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16)]).withAlign 0
    4).withAlias (.bin .add .W64 (.bin .mul .W64 (.reg .rbp) (.lit 8)) (.label
    ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.8" )) 1 0).withAlias (.bin .add .W64 (.ptr 0 16) (.bin .shl .W32 (.reg
    .rbx) (.lit 4))) 2 0).withAlias (.bin .add .W64 (.reg .rbx) (.label
    ".Lswitch.table._RNvNtNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu6layout9layout_of" )) 3 0).withAlias (.bin .add
    .W64 (.reg .rbx) (.label ".Lswitch.table._RNvNtNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu6layout9layout_of.807" ))
    4 0).withAlias (.bin .add .W64 (.ptr 0 16) (.bin .mul .W64 (.reg .rbp) (.lit 8))) 5 0).withAlias (.bin .add .W64
    (.load 0 144 8) (.bin .mul .W64 (.reg .rbp) (.lit 8))) 6 0
/-- Walk `w94` from directive 94, `.LLayout_layout_of_43:`. -/
def S94 : SState := (init [960] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w101` from directive 101, `vmovups 384(%r12), %ymm0`; regions 1 at `.reg .r12`. -/
def S101 : SState := ((init [960, 448] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r12) 1
    0
/-- Walk `w107` from directive 107, `.LLayout_layout_of_44:`; regions 1 at `.bin .add .W64 (.ptr 0 176) (.bin .shl
.W64 (.reg .rcx) (.lit 5))`, 2 at `.reg .r12`, 3 at `.bin .add .W64 (.ptr 0 16) (.bin .mul .W64 (.bin .add
.W64 (.load 1 0 8) (.bin .mul .W64 (.load 1 0 8) (.lit 2))) (.lit 8))`, 4 at `.bin .add .W64 (.lit 12) (.bin
.add .W64 (.ptr 0 176) (.bin .shl .W64 (.reg .rcx) (.lit 5)))`. -/
def S107 : SState := (((((init [960, 12, 456, 528, 20] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16)]).withAlign 0
    4).withAlias (.bin .add .W64 (.ptr 0 176) (.bin .shl .W64 (.reg .rcx) (.lit 5))) 1 0).withAlias (.reg .r12) 2
    0).withAlias (.bin .add .W64 (.ptr 0 16) (.bin .mul .W64 (.bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.load 1 0
    8) (.lit 2))) (.lit 8))) 3 0).withAlias (.bin .add .W64 (.lit 12) (.bin .add .W64 (.ptr 0 176) (.bin .shl .W64
    (.reg .rcx) (.lit 5)))) 4 0
/-- Walk `w141` from directive 141, `cmpq 104(%rsp), %rbp`; regions 1 at `.bin .add .W64 (.reg .rbx) (.bin .mul
.W64 (.bin .add .W64 (.reg .rbp) (.bin .mul .W64 (.reg .rbp) (.lit 2))) (.lit 8))`, 2 at `.reg .r12`. -/
def S141 : SState := (((init [960, 24, 456] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin
    .add .W64 (.reg .rbx) (.bin .mul .W64 (.bin .add .W64 (.reg .rbp) (.bin .mul .W64 (.reg .rbp) (.lit 2))) (.lit
    8))) 1 0).withAlias (.reg .r12) 2 0
/-- Walk `w145` from directive 145, `movq 112(%rsp), %rbx`; regions 1 at `.bin .add .W64 (.load 0 128 8) (.bin
.mul .W64 (.bin .add .W64 (.reg .rbp) (.bin .mul .W64 (.reg .rbp) (.lit 2))) (.lit 8))`, 2 at `.reg .r12`. -/
def S145 : SState := (((init [960, 24, 456] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin
    .add .W64 (.load 0 128 8) (.bin .mul .W64 (.bin .add .W64 (.reg .rbp) (.bin .mul .W64 (.reg .rbp) (.lit 2))) (.lit
    8))) 1 0).withAlias (.reg .r12) 2 0
/-- Walk `w169` from directive 169, `movq 48(%rsp), %r12`; regions 1 at `.bin .add .W64 (.load 0 56 8) (.bin .mul
.W64 (.bin .add .W64 (.load 0 64 8) (.bin .mul .W64 (.load 0 64 8) (.lit 2))) (.lit 8))`, 2 at `.bin .add .W64
(.load 0 40 8) (.label ".Lswitch.table._RNvNtNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu6layout9layout_of")`, 3
at `.bin .add .W64 (.load 0 40 8) (.label
".Lswitch.table._RNvNtNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu6layout9layout_of.807")`, 4 at `.bin .add .W64
(.ptr 0 16) (.bin .mul .W64 (.load 0 80 8) (.lit 8))`, 5 at `.bin .add .W64 (.load 0 144 8) (.bin .mul .W64
(.load 0 80 8) (.lit 8))`. -/
def S169 : SState := ((((((init [960, 24, 1, 1, 464, 8] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16)]).withAlign 0
    4).withAlias (.bin .add .W64 (.load 0 56 8) (.bin .mul .W64 (.bin .add .W64 (.load 0 64 8) (.bin .mul .W64 (.load
    0 64 8) (.lit 2))) (.lit 8))) 1 0).withAlias (.bin .add .W64 (.load 0 40 8) (.label
    ".Lswitch.table._RNvNtNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu6layout9layout_of" )) 2 0).withAlias (.bin .add
    .W64 (.load 0 40 8) (.label ".Lswitch.table._RNvNtNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu6layout9layout_of.807"
    )) 3 0).withAlias (.bin .add .W64 (.ptr 0 16) (.bin .mul .W64 (.load 0 80 8) (.lit 8))) 4 0).withAlias (.bin .add
    .W64 (.load 0 144 8) (.bin .mul .W64 (.load 0 80 8) (.lit 8))) 5 0
/-- Walk `w174` from directive 174, `.LLayout_layout_of_53:`; regions 1 at `.bin .add .W64 (.load 0 56 8) (.bin
.mul .W64 (.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.reg .r12) (.lit 2))) (.lit 8))`, 2 at `.bin .add .W64
(.load 0 40 8) (.label ".Lswitch.table._RNvNtNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu6layout9layout_of")`, 3
at `.bin .add .W64 (.load 0 40 8) (.label
".Lswitch.table._RNvNtNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu6layout9layout_of.807")`, 4 at `.bin .add .W64
(.ptr 0 16) (.bin .mul .W64 (.load 0 80 8) (.lit 8))`, 5 at `.bin .add .W64 (.load 0 144 8) (.bin .mul .W64
(.load 0 80 8) (.lit 8))`. -/
def S174 : SState := ((((((init [960, 24, 1, 1, 464, 8] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16)]).withAlign 0
    4).withAlias (.bin .add .W64 (.load 0 56 8) (.bin .mul .W64 (.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.reg
    .r12) (.lit 2))) (.lit 8))) 1 0).withAlias (.bin .add .W64 (.load 0 40 8) (.label
    ".Lswitch.table._RNvNtNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu6layout9layout_of" )) 2 0).withAlias (.bin .add
    .W64 (.load 0 40 8) (.label ".Lswitch.table._RNvNtNtCsadhuIQTyA0g_19stable_lean_vm_core3cpu6layout9layout_of.807"
    )) 3 0).withAlias (.bin .add .W64 (.ptr 0 16) (.bin .mul .W64 (.load 0 80 8) (.lit 8))) 4 0).withAlias (.bin .add
    .W64 (.load 0 144 8) (.bin .mul .W64 (.load 0 80 8) (.lit 8))) 5 0
/-- Walk `w227` from directive 227, `movq %rax, %r14`; regions 1 at `.bin .add .W64 (.ptr 0 16) (.bin .mul .W64
(.load 0 80 8) (.lit 8))`, 2 at `.bin .add .W64 (.load 0 144 8) (.bin .mul .W64 (.load 0 80 8) (.lit 8))`. -/
def S227 : SState := (((init [960, 464, 8] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin
    .add .W64 (.ptr 0 16) (.bin .mul .W64 (.load 0 80 8) (.lit 8))) 1 0).withAlias (.bin .add .W64 (.load 0 144 8)
    (.bin .mul .W64 (.load 0 80 8) (.lit 8))) 2 0
/-- Walk `w242` from directive 242, `.LLayout_layout_of_59:`. -/
def S242 : SState := (init [960] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w245` from directive 245, `testq %rax, %rax`; regions 1 at `.reg .rax`, 2 at `.reg .r14` -16, 3 at `.bin
.add .W64 (.ptr 0 16) (.bin .mul .W64 (.reg .rbp) (.lit 8))`, 4 at `.bin .add .W64 (.load 0 144 8) (.bin .mul
.W64 (.reg .rbp) (.lit 8))`. -/
def S245 : SState := (((((init [960, 16, 24, 464, 8] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias
    (.reg .rax) 1 0).withAlias (.reg .r14) 2 16).withAlias (.bin .add .W64 (.ptr 0 16) (.bin .mul .W64 (.reg .rbp)
    (.lit 8))) 3 0).withAlias (.bin .add .W64 (.load 0 144 8) (.bin .mul .W64 (.reg .rbp) (.lit 8))) 4 0
/-- Walk `w280` from directive 280, `leaq 80(%rsp), %rax`. -/
def S280 : SState := (init [960] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w289` from directive 289, `leaq 144(%rsp), %rax`. -/
def S289 : SState := (init [960] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w298` from directive 298, `cmpq $0, 344(%rsp)`. -/
def S298 : SState := (init [960] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w302` from directive 302, `.LLayout_layout_of_63:`. -/
def S302 : SState := (init [960] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w318` from directive 318, `movq 8(%rbx), %r15`. -/
def S318 : SState := (init [960] [(.r13, .ptr 0 176), (.rbx, .ptr 0 160), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w327` from directive 327, `testq %rax, %rax`. -/
def S327 : SState := (init [960] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w333` from directive 333, `.LLayout_layout_of_9:`; regions 1 at `.reg .rcx` -16, 2 at `.reg .rax` -8, 3
at `.bin .add .W64 (.ptr 0 16) (.bin .mul .W64 (.load 1 8 8) (.lit 8))`. -/
def S333 : SState := ((((init [960, 24, 16, 512] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias
    (.reg .rcx) 1 16).withAlias (.reg .rax) 2 8).withAlias (.bin .add .W64 (.ptr 0 16) (.bin .mul .W64 (.load 1 8 8)
    (.lit 8))) 3 0
/-- Walk `w362` from directive 362, `.LLayout_layout_of_16:`. -/
def S362 : SState := (init [960] [(.r13, .ptr 0 176), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w373` from directive 373, `.LLayout_layout_of_17:`. -/
def S373 : SState := (init [960] [(.r12, .ptr 0 160), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w375` from directive 375, `.LLayout_layout_of_18:`; regions 1 at `.reg .rcx`, 2 at `.bin .add .W64 (.reg
.rax) (.bin .mul .W64 (.reg .r13) (.lit 8))`. -/
def S375 : SState := (((init [960, 16, 8] [(.r12, .ptr 0 160), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg
    .rcx) 1 0).withAlias (.bin .add .W64 (.reg .rax) (.bin .mul .W64 (.reg .r13) (.lit 8))) 2 0
/-- Walk `w389` from directive 389, `movl $1, %esi`; regions 1 at `.bin .add .W64 (.load 0 168 8) (.bin .mul .W64
(.reg .r13) (.lit 8))`. -/
def S389 : SState := ((init [960, 8] [(.r12, .ptr 0 160), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64
    (.load 0 168 8) (.bin .mul .W64 (.reg .r13) (.lit 8))) 1 0
/-- Walk `w407` from directive 407, `subq %rbp, %r15`; regions 1 at `.load 0 240 8`, 2 at `.load 0 144 8`. -/
def S407 : SState := (((init [960, 208, 48] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.load 0 240 8) 1
    0).withAlias (.load 0 144 8) 2 0
/-- Walk `w426` from directive 426, `testq %rax, %rax`. -/
def S426 : SState := (init [960] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w438` from directive 438, `.LLayout_layout_of_28:`; regions 1 at `.bin .add .W64 (.reg .rbp) (.reg
.r14)` -8, 2 at `.bin .add .W64 (.reg .rax) (.reg .r14)` -8, 3 at `.load 0 240 8`, 4 at `.reg .rsi`, 5 at
`.load 0 144 8`. -/
def S438 : SState := ((((((init [960, 16, 16, 208, 8, 48] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add
    .W64 (.reg .rbp) (.reg .r14)) 1 8).withAlias (.bin .add .W64 (.reg .rax) (.reg .r14)) 2 8).withAlias (.load 0 240
    8) 3 0).withAlias (.reg .rsi) 4 0).withAlias (.load 0 144 8) 5 0
/-- Walk `w473` from directive 473, `.LLayout_layout_of_35:`; regions 1 at `.load 0 240 8`, 2 at `.load 0 144 8`. -/
def S473 : SState := (((init [960, 208, 48] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.load 0 240 8) 1
    0).withAlias (.load 0 144 8) 2 0
/-- Walk `w478` from directive 478, `.LLayout_layout_of_37:`; regions 1 at `.load 0 240 8`, 2 at `.load 0 144 8`. -/
def S478 : SState := (((init [960, 208, 48] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.load 0 240 8) 1
    0).withAlias (.load 0 144 8) 2 0
/-- Walk `w483` from directive 483, `.LLayout_layout_of_39:`; regions 1 at `.load 0 240 8`, 2 at `.load 0 144 8`. -/
def S483 : SState := (((init [960, 208, 48] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.load 0 240 8) 1
    0).withAlias (.load 0 144 8) 2 0

sym_walk w0 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 0 S0
sym_walk w12 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 12 S12
sym_walk w34 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 34 S34
sym_walk w41 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 41 S41
sym_walk w50 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 50 S50
sym_walk w55 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 55 S55
sym_walk w94 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 94 S94
sym_walk w101 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 101 S101
sym_walk w107 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 107 S107
sym_walk w141 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 141 S141
sym_walk w145 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 145 S145
sym_walk w169 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 169 S169
sym_walk w174 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 174 S174
sym_walk w227 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 227 S227
sym_walk w242 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 242 S242
sym_walk w245 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 245 S245
sym_walk w280 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 280 S280
sym_walk w289 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 289 S289
sym_walk w298 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 298 S298
sym_walk w302 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 302 S302
sym_walk w318 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 318 S318
sym_walk w327 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 327 S327
sym_walk w333 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 333 S333
sym_walk w362 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 362 S362
sym_walk w373 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 373 S373
sym_walk w375 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 375 S375
sym_walk w389 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 389 S389
sym_walk w407 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 407 S407
sym_walk w426 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 426 S426
sym_walk w438 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 438 S438
sym_walk w473 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 473 S473
sym_walk w478 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 478 S478
sym_walk w483 := run code jumps [12, 50, 94, 107, 242, 333, 373, 375, 438] 483 S483

theorem w0_ok : (keeps w0.S0 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w0.S0.reg .rax == some (.lit 0) && w0.S0.reg .rbx == some (.reg .rsi) && w0.S0.reg .rsp == some (.ptr 0 16) &&
    w0.S0.reg .r14 == some (.reg .rdx) && loadSym w0.S0.mem 0 240 8 == .reg .rdi &&
    loadSym w0.S0.mem 0 904 8 == .reg .rbx && loadSym w0.S0.mem 0 912 8 == .reg .r12 &&
    loadSym w0.S0.mem 0 920 8 == .reg .r13 && loadSym w0.S0.mem 0 928 8 == .reg .r14 &&
    loadSym w0.S0.mem 0 936 8 == .reg .r15 && loadSym w0.S0.mem 0 944 8 == .reg .rbp &&
    writesWithin w0.S0 [(0, 240, 248), (0, 904, 952)] && w0.S0.regions == [960]) = true := by
  decide +kernel

theorem w12_ok : (csOk w12.S0 && keeps w12.S0 [.rcx, .r8, .r9, .r10, .r11] &&
    w12.S0.reg .rax == some (.bin .add .W64 (.lit 8) (.reg .rax)) && w12.S0.reg .rdx == some (.load 2 0 8) &&
    w12.S0.reg .rdi == some (.load 1 0 8) && w12.S0.reg .rsp == some (.ptr 0 16) &&
    writesWithin w12.S0 [(3, 456, 464)] && w12.S0.regions == [960, 8, 8, 464] &&
    keeps w12.S1 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w12.S1.reg .rax == some (.bin .add .W64 (.lit 8) (.reg .rax)) && w12.S1.reg .rcx == some (.reg .r14) &&
    w12.S1.reg .rdx == some (.reg .rbx) && w12.S1.reg .rsi == some (.lit 0) &&
    w12.S1.reg .rdi == some (.ptr 0 288) && w12.S1.reg .rsp == some (.ptr 0 8) && w12.S1.reg .r15 == some (.lit 0) &&
    loadSym w12.S1.mem 0 8 8 == .retAddr && loadSym w12.S1.mem 0 144 8 == .reg .rcx &&
    writesWithin w12.S1 [(0, 8, 16), (0, 144, 152), (3, 456, 464)] &&
    w12.S1.regions == [960, 8, 8, 464]) = true := by
  decide +kernel

theorem w34_ok : (csOk w34.S0 && keeps w34.S0 [.rax, .r8, .r9, .r10, .r11] && w34.S0.reg .rcx == some (.reg .r14) &&
    w34.S0.reg .rdx == some (.reg .rbx) && w34.S0.reg .rsi == some (.lit 1) &&
    w34.S0.reg .rdi == some (.ptr 0 312) && w34.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym w34.S0.mem 0 8 8 == .retAddr && loadSym w34.S0.mem 0 248 8 == .reg .r14 &&
    loadSym w34.S0.mem 0 88 8 == .reg .rbx && writesWithin w34.S0 [(0, 8, 16), (0, 88, 96), (0, 248, 256)] &&
    w34.S0.regions == [960]) = true := by
  decide +kernel

theorem w41_ok : (keeps w41.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w41.S0.reg .rax == some (.ptr 0 336) && w41.S0.reg .rbp == some (.lit 0) &&
    w41.S0.reg .rsp == some (.ptr 0 16) && w41.S0.reg .r13 == some (.ptr 0 176) &&
    loadSym w41.S0.mem 0 464 8 == .reg .r15 && loadSym w41.S0.mem 0 456 4 == .lit 50462976 &&
    loadSym w41.S0.mem 0 460 2 == .lit 1284 && loadSym w41.S0.mem 0 352 8 == .reg .r15 &&
    loadSym w41.S0.mem 0 344 8 == .lit 8 && loadSym w41.S0.mem 0 336 8 == .reg .r15 &&
    writesWithin w41.S0 [(0, 336, 360), (0, 456, 462), (0, 464, 472)] && w41.S0.regions == [960]) = true := by
  decide +kernel

theorem w50_ok : (keeps w50.S0 [.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w50.S0.reg .rbx == some (.un (.zext .W8) .W32 (.load 1 440 1)) &&
    w50.S0.reg .rsi == some (.un (.zext .W8) .W32 (.load 1 440 1)) && w50.S0.reg .rdi == some (.ptr 0 360) &&
    w50.S0.reg .rsp == some (.ptr 0 8) && w50.S0.reg .r13 == some (.ptr 0 176) &&
    loadSym w50.S0.mem 0 8 8 == .retAddr && writesWithin w50.S0 [(0, 8, 16)] &&
    w50.S0.regions == [960, 441]) = true := by
  decide +kernel

theorem w55_ok : (keeps w55.S0 [.rbp, .r10, .r11] && w55.S0.reg .rax == some (.ptr 0 48) &&
    w55.S0.reg .rbx == some (.load 6 0 8) && w55.S0.reg .rcx == some (.load 6 0 8) &&
    w55.S0.reg .rdx == some (.load 5 456 8) && w55.S0.reg .rsi == some (.reg .rbp) &&
    w55.S0.reg .rdi == some (.ptr 0 288) && w55.S0.reg .rsp == some (.ptr 0 8) &&
    w55.S0.reg .r8 == some (.load 0 368 8) && w55.S0.reg .r9 == some (.load 0 376 8) &&
    w55.S0.reg .r12 == some (.load 5 456 8) && w55.S0.reg .r13 == some (.ptr 0 176) &&
    w55.S0.reg .r14 == some (.load 0 368 8) && w55.S0.reg .r15 == some (.load 0 376 8) &&
    loadSym w55.S0.mem 0 8 8 == .retAddr && loadSym w55.S0.mem 0 16 8 == .ptr 0 48 &&
    loadSym w55.S0.mem 0 176 8 == .lit 0 && loadSym w55.S0.mem 0 168 8 == .lit 8 &&
    loadSym w55.S0.mem 0 160 8 == .lit 0 && loadSym w55.S0.mem 0 536 8 == .lit 0 &&
    loadSym w55.S0.mem 0 528 8 == .lit 8 && loadSym w55.S0.mem 0 520 8 == .lit 0 &&
    loadSym w55.S0.mem 0 104 8 == .lit 8 && loadSym w55.S0.mem 0 96 8 == .lit 0 &&
    loadSym w55.S0.mem 0 112 8 == .lit 0 && loadSym w55.S0.mem 0 56 8 == .lit 8 &&
    loadSym w55.S0.mem 0 48 8 == .lit 0 && loadSym w55.S0.mem 0 64 8 == .lit 0 &&
    loadSym w55.S0.mem 0 416 8 == .lit 8 && loadSym w55.S0.mem 0 408 8 == .lit 0 &&
    loadSym w55.S0.mem 0 424 8 == .lit 0 && loadSym w55.S0.mem 0 392 8 == .lit 8 &&
    loadSym w55.S0.mem 0 384 8 == .lit 0 && loadSym w55.S0.mem 0 400 8 == .lit 0 &&
    loadSym w55.S0.mem 0 136 8 == .lit 0 && loadSym w55.S0.mem 0 128 8 == .lit 8 &&
    loadSym w55.S0.mem 0 120 8 == .lit 0 && loadSym w55.S0.mem 0 592 8 == .lit 5 &&
    loadSym w55.S0.mem 0 584 8 == .label ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.31" &&
    loadSym w55.S0.mem 0 576 8 == .lit 5 &&
    loadSym w55.S0.mem 0 568 8 == .label ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.28" &&
    loadSym w55.S0.mem 0 560 8 == .lit 3 &&
    loadSym w55.S0.mem 0 552 8 == .label ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.25" &&
    loadSym w55.S0.mem 0 544 8 == .lit 5 && loadSym w55.S0.mem 0 40 8 == .reg .rbx &&
    loadSym w55.S0.mem 0 80 8 == .reg .rbp && loadSym w55.S0.mem 0 152 8 == .load 1 0 8 &&
    loadSym w55.S0.mem 0 32 8 == .load 1 0 8 &&
writesWithin w55.S0 [(0, 8, 24), (0, 32, 72), (0, 80, 88), (0, 96, 144), (0, 152, 184), (0, 384, 432), (0, 520, 600)]
      && w55.S0.regions == [960, 8, 520, 1, 1, 464, 8] &&
    keeps w55.S1 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11] && w55.S1.reg .rax == some (.lit 0) &&
w55.S1.reg .rbx == some (.bin .sub .W64 (.un (.zext .W8) .W32 (.load 3 0 1)) (.un (.zext .W8) .W32 (.load 4 0 1))) &&
    w55.S1.reg .rcx == some (.lit 0) && w55.S1.reg .rsp == some (.ptr 0 16) && w55.S1.reg .r12 == some (.lit 1) &&
    w55.S1.reg .r13 == some (.ptr 0 176) && w55.S1.reg .r14 == some (.lit 24) && w55.S1.reg .r15 == some (.lit 0) &&
    loadSym w55.S1.mem 0 32 8 == .bin .add .W64 (.un (.zext .W8) .W32 (.load 4 0 1)) (.load 1 0 8) &&
    loadSym w55.S1.mem 0 536 8 == .lit 0 && loadSym w55.S1.mem 0 528 8 == .lit 8 &&
    loadSym w55.S1.mem 0 520 8 == .lit 0 && loadSym w55.S1.mem 0 104 8 == .lit 8 &&
    loadSym w55.S1.mem 0 96 8 == .lit 0 && loadSym w55.S1.mem 0 112 8 == .lit 0 &&
    loadSym w55.S1.mem 0 56 8 == .lit 8 && loadSym w55.S1.mem 0 48 8 == .lit 0 &&
    loadSym w55.S1.mem 0 64 8 == .lit 0 && loadSym w55.S1.mem 0 416 8 == .lit 8 &&
    loadSym w55.S1.mem 0 408 8 == .lit 0 && loadSym w55.S1.mem 0 424 8 == .lit 0 &&
    loadSym w55.S1.mem 0 392 8 == .lit 8 && loadSym w55.S1.mem 0 384 8 == .lit 0 &&
    loadSym w55.S1.mem 0 400 8 == .lit 0 && loadSym w55.S1.mem 0 136 8 == .lit 0 &&
    loadSym w55.S1.mem 0 128 8 == .lit 8 && loadSym w55.S1.mem 0 120 8 == .lit 0 &&
    loadSym w55.S1.mem 0 592 8 == .lit 5 &&
    loadSym w55.S1.mem 0 584 8 == .label ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.31" &&
    loadSym w55.S1.mem 0 576 8 == .lit 5 &&
    loadSym w55.S1.mem 0 568 8 == .label ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.28" &&
    loadSym w55.S1.mem 0 560 8 == .lit 3 &&
    loadSym w55.S1.mem 0 552 8 == .label ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.25" &&
    loadSym w55.S1.mem 0 544 8 == .lit 5 && loadSym w55.S1.mem 0 40 8 == .reg .rbx &&
    loadSym w55.S1.mem 0 80 8 == .reg .rbp && loadSym w55.S1.mem 0 152 8 == .load 1 0 8 &&
    writesWithin w55.S1 [(0, 32, 72), (0, 80, 88), (0, 96, 144), (0, 152, 160), (0, 384, 432), (0, 520, 600)] &&
    w55.S1.regions == [960, 8, 520, 1, 1, 464, 8] && keeps w55.S2 [.rdx, .r8, .r9, .r10, .r11] &&
w55.S2.reg .rbx == some (.bin .sub .W64 (.un (.zext .W8) .W32 (.load 3 0 1)) (.un (.zext .W8) .W32 (.load 4 0 1))) &&
    w55.S2.reg .rcx == some (.lit 0) && w55.S2.reg .rsi == some (.lit 8) && w55.S2.reg .rsp == some (.ptr 0 8) &&
    w55.S2.reg .r12 == some (.un (.zext .W8) .W32 (.load 3 0 1)) && w55.S2.reg .r13 == some (.ptr 0 176) &&
    w55.S2.reg .r14 == some (.lit 8) && w55.S2.reg .r15 == some (.un (.zext .W8) .W32 (.load 4 0 1)) &&
    loadSym w55.S2.mem 0 8 8 == .retAddr && loadSym w55.S2.mem 0 104 8 == .lit 8 &&
    loadSym w55.S2.mem 0 96 8 == .lit 0 && loadSym w55.S2.mem 0 112 8 == .lit 0 &&
    loadSym w55.S2.mem 0 56 8 == .lit 8 && loadSym w55.S2.mem 0 48 8 == .lit 0 &&
    loadSym w55.S2.mem 0 64 8 == .lit 0 && loadSym w55.S2.mem 0 416 8 == .lit 8 &&
    loadSym w55.S2.mem 0 408 8 == .lit 0 && loadSym w55.S2.mem 0 424 8 == .lit 0 &&
    loadSym w55.S2.mem 0 392 8 == .lit 8 && loadSym w55.S2.mem 0 384 8 == .lit 0 &&
    loadSym w55.S2.mem 0 400 8 == .lit 0 && loadSym w55.S2.mem 0 136 8 == .lit 0 &&
    loadSym w55.S2.mem 0 128 8 == .lit 8 && loadSym w55.S2.mem 0 120 8 == .lit 0 &&
    loadSym w55.S2.mem 0 592 8 == .lit 5 &&
    loadSym w55.S2.mem 0 584 8 == .label ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.31" &&
    loadSym w55.S2.mem 0 576 8 == .lit 5 &&
    loadSym w55.S2.mem 0 568 8 == .label ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.28" &&
    loadSym w55.S2.mem 0 560 8 == .lit 3 &&
    loadSym w55.S2.mem 0 552 8 == .label ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.25" &&
    loadSym w55.S2.mem 0 544 8 == .lit 5 &&
    loadSym w55.S2.mem 0 536 8 == .label ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.24" &&
    loadSym w55.S2.mem 0 528 8 == .lit 5 &&
    loadSym w55.S2.mem 0 520 8 == .label ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.21" &&
    loadSym w55.S2.mem 0 40 8 == .reg .rbx && loadSym w55.S2.mem 0 80 8 == .reg .rbp &&
    loadSym w55.S2.mem 0 152 8 == .load 1 0 8 && loadSym w55.S2.mem 0 32 8 == .load 1 0 8 &&
writesWithin w55.S2 [(0, 8, 16), (0, 32, 72), (0, 80, 88), (0, 96, 144), (0, 152, 160), (0, 384, 432), (0, 520, 600)]
      && w55.S2.regions == [960, 8, 520, 1, 1, 464, 8] &&
    keeps w55.S3 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12] && w55.S3.reg .rax == some (.lit 0) &&
    w55.S3.reg .rbx == some (.lit 8) && w55.S3.reg .rcx == some (.lit 8) && w55.S3.reg .rbp == some (.lit 0) &&
    w55.S3.reg .rsp == some (.ptr 0 16) && w55.S3.reg .r13 == some (.ptr 0 176) &&
    w55.S3.reg .r14 == some (.load 2 504 8) &&
    w55.S3.reg .r15 == some (.bin .add .W64 (.load 2 504 8) (.bin .mul .W64 (.load 2 512 8) (.lit 456))) &&
    loadSym w55.S3.mem 0 64 8 == .lit 0 && loadSym w55.S3.mem 0 56 8 == .lit 8 &&
    loadSym w55.S3.mem 0 48 8 == .lit 0 && loadSym w55.S3.mem 0 136 8 == .lit 0 &&
    loadSym w55.S3.mem 0 128 8 == .lit 8 && loadSym w55.S3.mem 0 120 8 == .lit 0 &&
    loadSym w55.S3.mem 0 592 8 == .lit 5 &&
    loadSym w55.S3.mem 0 584 8 == .label ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.31" &&
    loadSym w55.S3.mem 0 576 8 == .lit 5 &&
    loadSym w55.S3.mem 0 568 8 == .label ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.28" &&
    loadSym w55.S3.mem 0 560 8 == .lit 3 &&
    loadSym w55.S3.mem 0 552 8 == .label ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.25" &&
    loadSym w55.S3.mem 0 544 8 == .lit 5 &&
    loadSym w55.S3.mem 0 536 8 == .label ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.24" &&
    loadSym w55.S3.mem 0 528 8 == .lit 5 &&
    loadSym w55.S3.mem 0 520 8 == .label ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.21" &&
    loadSym w55.S3.mem 0 40 8 == .reg .rbx && loadSym w55.S3.mem 0 80 8 == .reg .rbp &&
    loadSym w55.S3.mem 0 152 8 == .load 1 0 8 && loadSym w55.S3.mem 0 32 8 == .load 1 0 8 &&
    writesWithin w55.S3 [(0, 32, 72), (0, 80, 88), (0, 120, 144), (0, 152, 160), (0, 520, 600)] &&
    w55.S3.regions == [960, 8, 520, 1, 1, 464, 8] && keeps w55.S4 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12] &&
    w55.S4.reg .rax == some (.lit 0) && w55.S4.reg .rbx == some (.lit 8) && w55.S4.reg .rcx == some (.lit 8) &&
    w55.S4.reg .rbp == some (.lit 0) && w55.S4.reg .rsp == some (.ptr 0 16) &&
    w55.S4.reg .r13 == some (.ptr 0 176) &&
    w55.S4.reg .r14 == some (.un .trunc .W32 (.label ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.32")) &&
w55.S4.reg .r15 == some (.bin .add .W64 (.un .trunc .W32 (.label ".Lanon.d2f9437bc0fe25e7dea6e2f592fd4de7.32" )) (.lit
      12768)) && loadSym w55.S4.mem 0 64 8 == .lit 0 && loadSym w55.S4.mem 0 56 8 == .lit 8 &&
    loadSym w55.S4.mem 0 48 8 == .lit 0 && loadSym w55.S4.mem 0 136 8 == .lit 0 &&
    loadSym w55.S4.mem 0 128 8 == .lit 8 && loadSym w55.S4.mem 0 120 8 == .lit 0 &&
    loadSym w55.S4.mem 0 40 8 == .reg .rbx && loadSym w55.S4.mem 0 80 8 == .reg .rbp &&
    loadSym w55.S4.mem 0 152 8 == .load 1 0 8 && loadSym w55.S4.mem 0 32 8 == .load 1 0 8 &&
    writesWithin w55.S4 [(0, 32, 72), (0, 80, 88), (0, 120, 144), (0, 152, 160)] &&
    w55.S4.regions == [960, 8, 520, 1, 1, 464, 8]) = true := by
  decide +kernel

theorem w94_ok : (keeps w94.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r15] &&
    w94.S0.reg .rdx == some (.lit 384) && w94.S0.reg .rsi == some (.reg .r14) &&
    w94.S0.reg .rdi == some (.ptr 0 520) && w94.S0.reg .rsp == some (.ptr 0 8) &&
    w94.S0.reg .r12 == some (.reg .r14) && w94.S0.reg .r13 == some (.ptr 0 176) &&
    w94.S0.reg .r14 == some (.bin .add .W64 (.lit 456) (.reg .r14)) && loadSym w94.S0.mem 0 8 8 == .retAddr &&
    writesWithin w94.S0 [(0, 8, 16)] && w94.S0.regions == [960]) = true := by
  decide +kernel

theorem w101_ok : (keeps w101.S0 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w101.S0.reg .rax == some (.lit 0) && w101.S0.reg .rcx == some (.lit 0) && w101.S0.reg .rsp == some (.ptr 0 16) &&
    w101.S0.reg .r13 == some (.ptr 0 176) && loadSym w101.S0.mem 0 200 8 == .load 1 408 8 &&
    loadSym w101.S0.mem 0 192 8 == .load 1 400 8 && loadSym w101.S0.mem 0 184 8 == .load 1 392 8 &&
    loadSym w101.S0.mem 0 176 8 == .load 1 384 8 && loadSym w101.S0.mem 0 232 8 == .load 1 440 8 &&
    loadSym w101.S0.mem 0 224 8 == .load 1 432 8 && loadSym w101.S0.mem 0 216 8 == .load 1 424 8 &&
    loadSym w101.S0.mem 0 208 8 == .load 1 416 8 && writesWithin w101.S0 [(0, 176, 240)] &&
    w101.S0.regions == [960, 448]) = true := by
  decide +kernel

theorem w107_ok : (keeps w107.S0 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w107.S0.reg .rax == some (.load 2 448 8) && w107.S0.reg .rcx == some (.bin .shl .W64 (.reg .rcx) (.lit 5)) &&
    w107.S0.reg .rdx == some (.load 1 8 4) && w107.S0.reg .rsp == some (.ptr 0 16) &&
    w107.S0.reg .r13 == some (.ptr 0 176) && w107.S0.mem == [] && w107.S0.regions == [960, 12, 456, 528, 20] &&
    keeps w107.S1 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] && w107.S1.reg .rax == some (.ptr 0 152) &&
    w107.S1.reg .rcx == some (.bin .shl .W64 (.reg .rcx) (.lit 5)) && w107.S1.reg .rdx == some (.load 1 8 4) &&
    w107.S1.reg .rsi == some (.ptr 0 160) && w107.S1.reg .rdi == some (.ptr 0 96) &&
    w107.S1.reg .rsp == some (.ptr 0 8) && w107.S1.reg .r13 == some (.ptr 0 176) &&
    loadSym w107.S1.mem 0 8 8 == .retAddr && loadSym w107.S1.mem 0 176 8 == .ptr 0 152 &&
loadSym w107.S1.mem 0 168 8 == .bin .add .W64 (.reg .r12) (.bin .mul .W64 (.bin .add .W64 (.load 2 448 8) (.bin .mul
      .W64 (.load 2 448 8) (.lit 2))) (.lit 8)) && loadSym w107.S1.mem 0 160 8 == .reg .r12 &&
    writesWithin w107.S1 [(0, 8, 16), (0, 160, 184)] && w107.S1.regions == [960, 12, 456, 528, 20] &&
    keeps w107.S2 [.rax, .rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w107.S2.reg .rcx == some (.bin .shl .W64 (.reg .rcx) (.lit 5)) && w107.S2.reg .rdx == some (.load 1 8 4) &&
    w107.S2.reg .rsi == some (.load 1 0 8) && w107.S2.reg .rsp == some (.ptr 0 16) &&
    w107.S2.reg .r13 == some (.ptr 0 176) && w107.S2.mem == [] && w107.S2.regions == [960, 12, 456, 528, 20] &&
    keeps w107.S3 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w107.S3.reg .rax == some (.bin .merge .W8 (.reg .rax) (.lit 1)) && w107.S3.reg .rcx == some (.lit 1) &&
    w107.S3.reg .rdx == some (.load 1 8 4) &&
    w107.S3.reg .rsi == some (.bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.load 1 0 8) (.lit 2))) &&
    w107.S3.reg .rsp == some (.ptr 0 16) && w107.S3.reg .r13 == some (.ptr 0 176) &&
    loadSym w107.S3.mem 3 524 4 == .load 4 16 4 && loadSym w107.S3.mem 3 516 8 == .load 4 8 8 &&
    loadSym w107.S3.mem 3 508 8 == .load 4 0 8 && loadSym w107.S3.mem 3 504 4 == .load 1 8 4 &&
    writesWithin w107.S3 [(3, 504, 528)] && w107.S3.regions == [960, 12, 456, 528, 20] &&
    keeps w107.S4 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w107.S4.reg .rax == some (.load 2 448 8) && w107.S4.reg .rcx == some (.lit 1) &&
    w107.S4.reg .rdx == some (.load 1 8 4) &&
    w107.S4.reg .rsi == some (.bin .add .W64 (.load 1 0 8) (.bin .mul .W64 (.load 1 0 8) (.lit 2))) &&
    w107.S4.reg .rsp == some (.ptr 0 16) && w107.S4.reg .r13 == some (.ptr 0 176) &&
    loadSym w107.S4.mem 3 524 4 == .load 4 16 4 && loadSym w107.S4.mem 3 516 8 == .load 4 8 8 &&
    loadSym w107.S4.mem 3 508 8 == .load 4 0 8 && loadSym w107.S4.mem 3 504 4 == .load 1 8 4 &&
    writesWithin w107.S4 [(3, 504, 528)] && w107.S4.regions == [960, 12, 456, 528, 20] &&
    keeps w107.S5 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] && w107.S5.reg .rax == some (.ptr 0 152) &&
    w107.S5.reg .rcx == some (.lit 1) && w107.S5.reg .rdx == some (.load 1 8 4) &&
    w107.S5.reg .rsi == some (.ptr 0 160) && w107.S5.reg .rdi == some (.ptr 0 96) &&
    w107.S5.reg .rsp == some (.ptr 0 8) && w107.S5.reg .r13 == some (.ptr 0 176) &&
    loadSym w107.S5.mem 0 8 8 == .retAddr && loadSym w107.S5.mem 0 176 8 == .ptr 0 152 &&
loadSym w107.S5.mem 0 168 8 == .bin .add .W64 (.reg .r12) (.bin .mul .W64 (.bin .add .W64 (.load 2 448 8) (.bin .mul
      .W64 (.load 2 448 8) (.lit 2))) (.lit 8)) && loadSym w107.S5.mem 0 160 8 == .reg .r12 &&
    loadSym w107.S5.mem 3 524 4 == .load 4 16 4 && loadSym w107.S5.mem 3 516 8 == .load 4 8 8 &&
    loadSym w107.S5.mem 3 508 8 == .load 4 0 8 && loadSym w107.S5.mem 3 504 4 == .load 1 8 4 &&
    writesWithin w107.S5 [(0, 8, 16), (0, 160, 184), (3, 504, 528)] &&
    w107.S5.regions == [960, 12, 456, 528, 20]) = true := by
  decide +kernel

theorem w141_ok : (keeps w141.S0 [.rbx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w141.S0.reg .rax == some (.load 2 448 8) && w141.S0.reg .rcx == some (.load 0 112 8) &&
    w141.S0.reg .rbp == some (.bin .add .W64 (.reg .rbp) (.lit 1)) && w141.S0.reg .rsp == some (.ptr 0 16) &&
    w141.S0.reg .r13 == some (.ptr 0 176) && loadSym w141.S0.mem 0 136 8 == .bin .add .W64 (.reg .rbp) (.lit 1) &&
    loadSym w141.S0.mem 1 8 8 == .load 0 104 8 && loadSym w141.S0.mem 1 0 8 == .load 0 96 8 &&
    loadSym w141.S0.mem 1 16 8 == .load 0 112 8 && writesWithin w141.S0 [(0, 136, 144), (1, 0, 24)] &&
    w141.S0.regions == [960, 24, 456] && keeps w141.S1 [.rbx, .rdx, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w141.S1.reg .rax == some (.ptr 0 152) && w141.S1.reg .rcx == some (.ptr 0 520) &&
    w141.S1.reg .rsi == some (.ptr 0 160) && w141.S1.reg .rdi == some (.ptr 0 96) &&
    w141.S1.reg .rbp == some (.bin .add .W64 (.reg .rbp) (.lit 1)) && w141.S1.reg .rsp == some (.ptr 0 8) &&
    w141.S1.reg .r13 == some (.ptr 0 176) && loadSym w141.S1.mem 0 8 8 == .retAddr &&
    loadSym w141.S1.mem 0 176 8 == .ptr 0 152 &&
loadSym w141.S1.mem 0 168 8 == .bin .add .W64 (.lit 504) (.bin .add .W64 (.ptr 0 16) (.bin .mul .W64 (.bin .add .W64
      (.load 2 448 8) (.bin .mul .W64 (.load 2 448 8) (.lit 2))) (.lit 8))) &&
    loadSym w141.S1.mem 0 160 8 == .ptr 0 520 &&
    loadSym w141.S1.mem 0 136 8 == .bin .add .W64 (.reg .rbp) (.lit 1) &&
    loadSym w141.S1.mem 1 8 8 == .load 0 104 8 && loadSym w141.S1.mem 1 0 8 == .load 0 96 8 &&
    loadSym w141.S1.mem 1 16 8 == .load 0 112 8 &&
    writesWithin w141.S1 [(0, 8, 16), (0, 136, 144), (0, 160, 184), (1, 0, 24)] &&
    w141.S1.regions == [960, 24, 456] &&
    keeps w141.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w141.S2.reg .rdi == some (.ptr 0 120) && w141.S2.reg .rsp == some (.ptr 0 8) &&
    w141.S2.reg .r13 == some (.ptr 0 176) && loadSym w141.S2.mem 0 8 8 == .retAddr &&
    writesWithin w141.S2 [(0, 8, 16)] && w141.S2.regions == [960, 24, 456]) = true := by
  decide +kernel

theorem w145_ok : (keeps w145.S0 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w145.S0.reg .rax == some (.load 2 448 8) && w145.S0.reg .rbx == some (.load 0 128 8) &&
    w145.S0.reg .rcx == some (.load 0 112 8) && w145.S0.reg .rbp == some (.bin .add .W64 (.reg .rbp) (.lit 1)) &&
    w145.S0.reg .rsp == some (.ptr 0 16) && w145.S0.reg .r13 == some (.ptr 0 176) &&
    loadSym w145.S0.mem 0 136 8 == .bin .add .W64 (.reg .rbp) (.lit 1) &&
    loadSym w145.S0.mem 1 8 8 == .load 0 104 8 && loadSym w145.S0.mem 1 0 8 == .load 0 96 8 &&
    loadSym w145.S0.mem 1 16 8 == .load 0 112 8 && writesWithin w145.S0 [(0, 136, 144), (1, 0, 24)] &&
    w145.S0.regions == [960, 24, 456] && keeps w145.S1 [.rdx, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w145.S1.reg .rax == some (.ptr 0 152) && w145.S1.reg .rbx == some (.load 0 128 8) &&
    w145.S1.reg .rcx == some (.ptr 0 520) && w145.S1.reg .rsi == some (.ptr 0 160) &&
    w145.S1.reg .rdi == some (.ptr 0 96) && w145.S1.reg .rbp == some (.bin .add .W64 (.reg .rbp) (.lit 1)) &&
    w145.S1.reg .rsp == some (.ptr 0 8) && w145.S1.reg .r13 == some (.ptr 0 176) &&
    loadSym w145.S1.mem 0 8 8 == .retAddr && loadSym w145.S1.mem 0 176 8 == .ptr 0 152 &&
loadSym w145.S1.mem 0 168 8 == .bin .add .W64 (.lit 504) (.bin .add .W64 (.ptr 0 16) (.bin .mul .W64 (.bin .add .W64
      (.load 2 448 8) (.bin .mul .W64 (.load 2 448 8) (.lit 2))) (.lit 8))) &&
    loadSym w145.S1.mem 0 160 8 == .ptr 0 520 &&
    loadSym w145.S1.mem 0 136 8 == .bin .add .W64 (.reg .rbp) (.lit 1) &&
    loadSym w145.S1.mem 1 8 8 == .load 0 104 8 && loadSym w145.S1.mem 1 0 8 == .load 0 96 8 &&
    loadSym w145.S1.mem 1 16 8 == .load 0 112 8 &&
    writesWithin w145.S1 [(0, 8, 16), (0, 136, 144), (0, 160, 184), (1, 0, 24)] &&
    w145.S1.regions == [960, 24, 456]) = true := by
  decide +kernel

theorem w169_ok : (keeps w169.S0 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w169.S0.reg .rax == some (.load 0 56 8) &&
    w169.S0.reg .rcx == some (.bin .add .W64 (.load 0 64 8) (.bin .mul .W64 (.load 0 64 8) (.lit 2))) &&
    w169.S0.reg .rdx == some (.load 0 112 8) && w169.S0.reg .rsp == some (.ptr 0 16) &&
    w169.S0.reg .r12 == some (.bin .add .W64 (.load 0 64 8) (.lit 1)) && w169.S0.reg .r13 == some (.ptr 0 176) &&
    loadSym w169.S0.mem 0 64 8 == .bin .add .W64 (.load 0 64 8) (.lit 1) &&
    loadSym w169.S0.mem 1 8 8 == .load 0 104 8 && loadSym w169.S0.mem 1 0 8 == .load 0 96 8 &&
    loadSym w169.S0.mem 1 16 8 == .load 0 112 8 && writesWithin w169.S0 [(0, 64, 72), (1, 0, 24)] &&
    w169.S0.regions == [960, 24, 1, 1, 464, 8] && keeps w169.S1 [.r10, .r11] &&
    w169.S1.reg .rax == some (.ptr 0 48) && w169.S1.reg .rbx == some (.load 5 0 8) &&
    w169.S1.reg .rcx == some (.load 5 0 8) && w169.S1.reg .rdx == some (.load 4 456 8) &&
    w169.S1.reg .rsi == some (.load 0 80 8) && w169.S1.reg .rdi == some (.ptr 0 288) &&
    w169.S1.reg .rbp == some (.load 0 80 8) && w169.S1.reg .rsp == some (.ptr 0 8) &&
    w169.S1.reg .r8 == some (.load 0 368 8) && w169.S1.reg .r9 == some (.load 0 376 8) &&
    w169.S1.reg .r12 == some (.load 4 456 8) && w169.S1.reg .r13 == some (.ptr 0 176) &&
    w169.S1.reg .r14 == some (.load 0 368 8) && w169.S1.reg .r15 == some (.load 0 376 8) &&
    loadSym w169.S1.mem 0 8 8 == .retAddr && loadSym w169.S1.mem 0 16 8 == .ptr 0 48 &&
    loadSym w169.S1.mem 0 176 8 == .lit 0 && loadSym w169.S1.mem 0 168 8 == .lit 8 &&
    loadSym w169.S1.mem 0 160 8 == .lit 0 && loadSym w169.S1.mem 0 536 8 == .lit 0 &&
    loadSym w169.S1.mem 0 528 8 == .lit 8 && loadSym w169.S1.mem 0 520 8 == .lit 0 &&
    loadSym w169.S1.mem 0 104 8 == .load 0 56 8 && loadSym w169.S1.mem 0 96 8 == .load 0 48 8 &&
    loadSym w169.S1.mem 0 112 8 == .bin .add .W64 (.load 0 64 8) (.lit 1) &&
    loadSym w169.S1.mem 0 56 8 == .load 0 128 8 && loadSym w169.S1.mem 0 48 8 == .load 0 120 8 &&
    loadSym w169.S1.mem 0 64 8 == .load 0 136 8 && loadSym w169.S1.mem 0 416 8 == .load 0 56 8 &&
    loadSym w169.S1.mem 0 408 8 == .load 0 48 8 &&
    loadSym w169.S1.mem 0 424 8 == .bin .add .W64 (.load 0 64 8) (.lit 1) &&
    loadSym w169.S1.mem 0 392 8 == .load 0 128 8 && loadSym w169.S1.mem 0 384 8 == .load 0 120 8 &&
    loadSym w169.S1.mem 0 400 8 == .load 0 136 8 && loadSym w169.S1.mem 1 8 8 == .load 0 104 8 &&
    loadSym w169.S1.mem 1 0 8 == .load 0 96 8 && loadSym w169.S1.mem 1 16 8 == .load 0 112 8 &&
writesWithin w169.S1 [(0, 8, 24), (0, 48, 72), (0, 96, 120), (0, 160, 184), (0, 384, 432), (0, 520, 544), (1, 0, 24)]
      && w169.S1.regions == [960, 24, 1, 1, 464, 8] && keeps w169.S2 [.rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w169.S2.reg .rax == some (.lit 0) &&
w169.S2.reg .rbx == some (.bin .sub .W64 (.un (.zext .W8) .W32 (.load 2 0 1)) (.un (.zext .W8) .W32 (.load 3 0 1))) &&
    w169.S2.reg .rcx == some (.lit 0) && w169.S2.reg .rdx == some (.load 0 112 8) &&
    w169.S2.reg .rbp == some (.load 0 80 8) && w169.S2.reg .rsp == some (.ptr 0 16) &&
    w169.S2.reg .r12 == some (.lit 1) && w169.S2.reg .r13 == some (.ptr 0 176) &&
    w169.S2.reg .r14 == some (.lit 24) && w169.S2.reg .r15 == some (.lit 0) &&
    loadSym w169.S2.mem 0 32 8 == .bin .add .W64 (.un (.zext .W8) .W32 (.load 3 0 1)) (.load 0 32 8) &&
    loadSym w169.S2.mem 0 536 8 == .lit 0 && loadSym w169.S2.mem 0 528 8 == .lit 8 &&
    loadSym w169.S2.mem 0 520 8 == .lit 0 && loadSym w169.S2.mem 0 104 8 == .load 0 56 8 &&
    loadSym w169.S2.mem 0 96 8 == .load 0 48 8 &&
    loadSym w169.S2.mem 0 112 8 == .bin .add .W64 (.load 0 64 8) (.lit 1) &&
    loadSym w169.S2.mem 0 56 8 == .load 0 128 8 && loadSym w169.S2.mem 0 48 8 == .load 0 120 8 &&
    loadSym w169.S2.mem 0 64 8 == .load 0 136 8 && loadSym w169.S2.mem 0 416 8 == .load 0 56 8 &&
    loadSym w169.S2.mem 0 408 8 == .load 0 48 8 &&
    loadSym w169.S2.mem 0 424 8 == .bin .add .W64 (.load 0 64 8) (.lit 1) &&
    loadSym w169.S2.mem 0 392 8 == .load 0 128 8 && loadSym w169.S2.mem 0 384 8 == .load 0 120 8 &&
    loadSym w169.S2.mem 0 400 8 == .load 0 136 8 && loadSym w169.S2.mem 1 8 8 == .load 0 104 8 &&
    loadSym w169.S2.mem 1 0 8 == .load 0 96 8 && loadSym w169.S2.mem 1 16 8 == .load 0 112 8 &&
    writesWithin w169.S2 [(0, 32, 40), (0, 48, 72), (0, 96, 120), (0, 384, 432), (0, 520, 544), (1, 0, 24)] &&
    w169.S2.regions == [960, 24, 1, 1, 464, 8] && keeps w169.S3 [.r8, .r9, .r10, .r11] &&
w169.S3.reg .rbx == some (.bin .sub .W64 (.un (.zext .W8) .W32 (.load 2 0 1)) (.un (.zext .W8) .W32 (.load 3 0 1))) &&
    w169.S3.reg .rcx == some (.lit 0) && w169.S3.reg .rdx == some (.load 0 112 8) &&
    w169.S3.reg .rsi == some (.lit 8) && w169.S3.reg .rsp == some (.ptr 0 8) &&
    w169.S3.reg .r12 == some (.un (.zext .W8) .W32 (.load 2 0 1)) && w169.S3.reg .r13 == some (.ptr 0 176) &&
    w169.S3.reg .r14 == some (.lit 8) && w169.S3.reg .r15 == some (.un (.zext .W8) .W32 (.load 3 0 1)) &&
    loadSym w169.S3.mem 0 8 8 == .retAddr && loadSym w169.S3.mem 0 104 8 == .load 0 56 8 &&
    loadSym w169.S3.mem 0 96 8 == .load 0 48 8 &&
    loadSym w169.S3.mem 0 112 8 == .bin .add .W64 (.load 0 64 8) (.lit 1) &&
    loadSym w169.S3.mem 0 56 8 == .load 0 128 8 && loadSym w169.S3.mem 0 48 8 == .load 0 120 8 &&
    loadSym w169.S3.mem 0 64 8 == .load 0 136 8 && loadSym w169.S3.mem 0 416 8 == .load 0 56 8 &&
    loadSym w169.S3.mem 0 408 8 == .load 0 48 8 &&
    loadSym w169.S3.mem 0 424 8 == .bin .add .W64 (.load 0 64 8) (.lit 1) &&
    loadSym w169.S3.mem 0 392 8 == .load 0 128 8 && loadSym w169.S3.mem 0 384 8 == .load 0 120 8 &&
    loadSym w169.S3.mem 0 400 8 == .load 0 136 8 && loadSym w169.S3.mem 1 8 8 == .load 0 104 8 &&
    loadSym w169.S3.mem 1 0 8 == .load 0 96 8 && loadSym w169.S3.mem 1 16 8 == .load 0 112 8 &&
    writesWithin w169.S3 [(0, 8, 16), (0, 48, 72), (0, 96, 120), (0, 384, 432), (1, 0, 24)] &&
    w169.S3.regions == [960, 24, 1, 1, 464, 8] &&
    keeps w169.S4 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w169.S4.reg .rdi == some (.ptr 0 48) && w169.S4.reg .rsp == some (.ptr 0 8) &&
    w169.S4.reg .r12 == some (.load 0 64 8) && w169.S4.reg .r13 == some (.ptr 0 176) &&
    loadSym w169.S4.mem 0 8 8 == .retAddr && writesWithin w169.S4 [(0, 8, 16)] &&
    w169.S4.regions == [960, 24, 1, 1, 464, 8]) = true := by
  decide +kernel

theorem w174_ok : (keeps w174.S0 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w174.S0.reg .rax == some (.load 0 56 8) &&
    w174.S0.reg .rcx == some (.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.reg .r12) (.lit 2))) &&
    w174.S0.reg .rdx == some (.load 0 112 8) && w174.S0.reg .rsp == some (.ptr 0 16) &&
    w174.S0.reg .r12 == some (.bin .add .W64 (.reg .r12) (.lit 1)) && w174.S0.reg .r13 == some (.ptr 0 176) &&
    loadSym w174.S0.mem 0 64 8 == .bin .add .W64 (.reg .r12) (.lit 1) &&
    loadSym w174.S0.mem 1 8 8 == .load 0 104 8 && loadSym w174.S0.mem 1 0 8 == .load 0 96 8 &&
    loadSym w174.S0.mem 1 16 8 == .load 0 112 8 && writesWithin w174.S0 [(0, 64, 72), (1, 0, 24)] &&
    w174.S0.regions == [960, 24, 1, 1, 464, 8] && keeps w174.S1 [.r10, .r11] &&
    w174.S1.reg .rax == some (.ptr 0 48) && w174.S1.reg .rbx == some (.load 5 0 8) &&
    w174.S1.reg .rcx == some (.load 5 0 8) && w174.S1.reg .rdx == some (.load 4 456 8) &&
    w174.S1.reg .rsi == some (.load 0 80 8) && w174.S1.reg .rdi == some (.ptr 0 288) &&
    w174.S1.reg .rbp == some (.load 0 80 8) && w174.S1.reg .rsp == some (.ptr 0 8) &&
    w174.S1.reg .r8 == some (.load 0 368 8) && w174.S1.reg .r9 == some (.load 0 376 8) &&
    w174.S1.reg .r12 == some (.load 4 456 8) && w174.S1.reg .r13 == some (.ptr 0 176) &&
    w174.S1.reg .r14 == some (.load 0 368 8) && w174.S1.reg .r15 == some (.load 0 376 8) &&
    loadSym w174.S1.mem 0 8 8 == .retAddr && loadSym w174.S1.mem 0 16 8 == .ptr 0 48 &&
    loadSym w174.S1.mem 0 176 8 == .lit 0 && loadSym w174.S1.mem 0 168 8 == .lit 8 &&
    loadSym w174.S1.mem 0 160 8 == .lit 0 && loadSym w174.S1.mem 0 536 8 == .lit 0 &&
    loadSym w174.S1.mem 0 528 8 == .lit 8 && loadSym w174.S1.mem 0 520 8 == .lit 0 &&
    loadSym w174.S1.mem 0 104 8 == .load 0 56 8 && loadSym w174.S1.mem 0 96 8 == .load 0 48 8 &&
    loadSym w174.S1.mem 0 112 8 == .bin .add .W64 (.reg .r12) (.lit 1) &&
    loadSym w174.S1.mem 0 56 8 == .load 0 128 8 && loadSym w174.S1.mem 0 48 8 == .load 0 120 8 &&
    loadSym w174.S1.mem 0 64 8 == .load 0 136 8 && loadSym w174.S1.mem 0 416 8 == .load 0 56 8 &&
    loadSym w174.S1.mem 0 408 8 == .load 0 48 8 &&
    loadSym w174.S1.mem 0 424 8 == .bin .add .W64 (.reg .r12) (.lit 1) &&
    loadSym w174.S1.mem 0 392 8 == .load 0 128 8 && loadSym w174.S1.mem 0 384 8 == .load 0 120 8 &&
    loadSym w174.S1.mem 0 400 8 == .load 0 136 8 && loadSym w174.S1.mem 1 8 8 == .load 0 104 8 &&
    loadSym w174.S1.mem 1 0 8 == .load 0 96 8 && loadSym w174.S1.mem 1 16 8 == .load 0 112 8 &&
writesWithin w174.S1 [(0, 8, 24), (0, 48, 72), (0, 96, 120), (0, 160, 184), (0, 384, 432), (0, 520, 544), (1, 0, 24)]
      && w174.S1.regions == [960, 24, 1, 1, 464, 8] && keeps w174.S2 [.rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w174.S2.reg .rax == some (.lit 0) &&
w174.S2.reg .rbx == some (.bin .sub .W64 (.un (.zext .W8) .W32 (.load 2 0 1)) (.un (.zext .W8) .W32 (.load 3 0 1))) &&
    w174.S2.reg .rcx == some (.lit 0) && w174.S2.reg .rdx == some (.load 0 112 8) &&
    w174.S2.reg .rbp == some (.load 0 80 8) && w174.S2.reg .rsp == some (.ptr 0 16) &&
    w174.S2.reg .r12 == some (.lit 1) && w174.S2.reg .r13 == some (.ptr 0 176) &&
    w174.S2.reg .r14 == some (.lit 24) && w174.S2.reg .r15 == some (.lit 0) &&
    loadSym w174.S2.mem 0 32 8 == .bin .add .W64 (.un (.zext .W8) .W32 (.load 3 0 1)) (.load 0 32 8) &&
    loadSym w174.S2.mem 0 536 8 == .lit 0 && loadSym w174.S2.mem 0 528 8 == .lit 8 &&
    loadSym w174.S2.mem 0 520 8 == .lit 0 && loadSym w174.S2.mem 0 104 8 == .load 0 56 8 &&
    loadSym w174.S2.mem 0 96 8 == .load 0 48 8 &&
    loadSym w174.S2.mem 0 112 8 == .bin .add .W64 (.reg .r12) (.lit 1) &&
    loadSym w174.S2.mem 0 56 8 == .load 0 128 8 && loadSym w174.S2.mem 0 48 8 == .load 0 120 8 &&
    loadSym w174.S2.mem 0 64 8 == .load 0 136 8 && loadSym w174.S2.mem 0 416 8 == .load 0 56 8 &&
    loadSym w174.S2.mem 0 408 8 == .load 0 48 8 &&
    loadSym w174.S2.mem 0 424 8 == .bin .add .W64 (.reg .r12) (.lit 1) &&
    loadSym w174.S2.mem 0 392 8 == .load 0 128 8 && loadSym w174.S2.mem 0 384 8 == .load 0 120 8 &&
    loadSym w174.S2.mem 0 400 8 == .load 0 136 8 && loadSym w174.S2.mem 1 8 8 == .load 0 104 8 &&
    loadSym w174.S2.mem 1 0 8 == .load 0 96 8 && loadSym w174.S2.mem 1 16 8 == .load 0 112 8 &&
    writesWithin w174.S2 [(0, 32, 40), (0, 48, 72), (0, 96, 120), (0, 384, 432), (0, 520, 544), (1, 0, 24)] &&
    w174.S2.regions == [960, 24, 1, 1, 464, 8] && keeps w174.S3 [.r8, .r9, .r10, .r11] &&
w174.S3.reg .rbx == some (.bin .sub .W64 (.un (.zext .W8) .W32 (.load 2 0 1)) (.un (.zext .W8) .W32 (.load 3 0 1))) &&
    w174.S3.reg .rcx == some (.lit 0) && w174.S3.reg .rdx == some (.load 0 112 8) &&
    w174.S3.reg .rsi == some (.lit 8) && w174.S3.reg .rsp == some (.ptr 0 8) &&
    w174.S3.reg .r12 == some (.un (.zext .W8) .W32 (.load 2 0 1)) && w174.S3.reg .r13 == some (.ptr 0 176) &&
    w174.S3.reg .r14 == some (.lit 8) && w174.S3.reg .r15 == some (.un (.zext .W8) .W32 (.load 3 0 1)) &&
    loadSym w174.S3.mem 0 8 8 == .retAddr && loadSym w174.S3.mem 0 104 8 == .load 0 56 8 &&
    loadSym w174.S3.mem 0 96 8 == .load 0 48 8 &&
    loadSym w174.S3.mem 0 112 8 == .bin .add .W64 (.reg .r12) (.lit 1) &&
    loadSym w174.S3.mem 0 56 8 == .load 0 128 8 && loadSym w174.S3.mem 0 48 8 == .load 0 120 8 &&
    loadSym w174.S3.mem 0 64 8 == .load 0 136 8 && loadSym w174.S3.mem 0 416 8 == .load 0 56 8 &&
    loadSym w174.S3.mem 0 408 8 == .load 0 48 8 &&
    loadSym w174.S3.mem 0 424 8 == .bin .add .W64 (.reg .r12) (.lit 1) &&
    loadSym w174.S3.mem 0 392 8 == .load 0 128 8 && loadSym w174.S3.mem 0 384 8 == .load 0 120 8 &&
    loadSym w174.S3.mem 0 400 8 == .load 0 136 8 && loadSym w174.S3.mem 1 8 8 == .load 0 104 8 &&
    loadSym w174.S3.mem 1 0 8 == .load 0 96 8 && loadSym w174.S3.mem 1 16 8 == .load 0 112 8 &&
    writesWithin w174.S3 [(0, 8, 16), (0, 48, 72), (0, 96, 120), (0, 384, 432), (1, 0, 24)] &&
    w174.S3.regions == [960, 24, 1, 1, 464, 8]) = true := by
  decide +kernel

theorem w227_ok : (keeps w227.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w227.S0.reg .rax == some (.reg .rbp) && w227.S0.reg .rsp == some (.ptr 0 16) &&
    w227.S0.reg .r13 == some (.ptr 0 176) && w227.S0.reg .r14 == some (.reg .rax) && w227.S0.mem == [] &&
    w227.S0.regions == [960, 464, 8] && keeps w227.S1 [.r10, .r11] && w227.S1.reg .rax == some (.ptr 0 48) &&
    w227.S1.reg .rbx == some (.load 2 0 8) && w227.S1.reg .rcx == some (.load 2 0 8) &&
    w227.S1.reg .rdx == some (.load 1 456 8) && w227.S1.reg .rsi == some (.load 0 80 8) &&
    w227.S1.reg .rdi == some (.ptr 0 288) && w227.S1.reg .rbp == some (.load 0 80 8) &&
    w227.S1.reg .rsp == some (.ptr 0 8) && w227.S1.reg .r8 == some (.load 0 368 8) &&
    w227.S1.reg .r9 == some (.load 0 376 8) && w227.S1.reg .r12 == some (.load 1 456 8) &&
    w227.S1.reg .r13 == some (.ptr 0 176) && w227.S1.reg .r14 == some (.load 0 368 8) &&
    w227.S1.reg .r15 == some (.load 0 376 8) && loadSym w227.S1.mem 0 8 8 == .retAddr &&
    loadSym w227.S1.mem 0 16 8 == .ptr 0 48 && loadSym w227.S1.mem 0 176 8 == .lit 0 &&
    loadSym w227.S1.mem 0 168 8 == .reg .rax && loadSym w227.S1.mem 0 160 8 == .reg .rbp &&
    loadSym w227.S1.mem 0 536 8 == .lit 0 && loadSym w227.S1.mem 0 528 8 == .reg .rax &&
    loadSym w227.S1.mem 0 520 8 == .reg .rbp && writesWithin w227.S1 [(0, 8, 24), (0, 160, 184), (0, 520, 544)] &&
    w227.S1.regions == [960, 464, 8] && keeps w227.S2 [.rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w227.S2.reg .rax == some (.reg .rbp) && w227.S2.reg .rbp == some (.load 0 80 8) &&
    w227.S2.reg .rsp == some (.ptr 0 16) && w227.S2.reg .r12 == some (.lit 1) &&
    w227.S2.reg .r13 == some (.ptr 0 176) && w227.S2.reg .r14 == some (.bin .add .W64 (.lit 16) (.reg .rax)) &&
    w227.S2.reg .r15 == some (.lit 0) && loadSym w227.S2.mem 0 32 8 == .bin .add .W64 (.reg .r15) (.load 0 32 8) &&
    loadSym w227.S2.mem 0 536 8 == .lit 0 && loadSym w227.S2.mem 0 528 8 == .reg .rax &&
    loadSym w227.S2.mem 0 520 8 == .reg .rbp && writesWithin w227.S2 [(0, 32, 40), (0, 520, 544)] &&
    w227.S2.regions == [960, 464, 8]) = true := by
  decide +kernel

theorem w242_ok : (keeps w242.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w242.S0.reg .rdi == some (.lit 32) && w242.S0.reg .rsp == some (.ptr 0 8) &&
    w242.S0.reg .r13 == some (.ptr 0 176) && loadSym w242.S0.mem 0 8 8 == .retAddr &&
    writesWithin w242.S0 [(0, 8, 16)] && w242.S0.regions == [960]) = true := by
  decide +kernel

theorem w245_ok : (
    keeps w245.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w245.S0.reg .rsp == some (.ptr 0 16) && w245.S0.reg .r13 == some (.ptr 0 176) && w245.S0.mem == [] &&
    w245.S0.regions == [960, 16, 24, 464, 8] &&
    keeps w245.S1 [.rax, .rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12] &&
    w245.S1.reg .rcx == some (.bin .add .W64 (.reg .r15) (.load 0 32 8)) && w245.S1.reg .rsp == some (.ptr 0 16) &&
    w245.S1.reg .r13 == some (.ptr 0 176) && w245.S1.reg .r14 == some (.bin .add .W64 (.lit 24) (.reg .r14)) &&
    w245.S1.reg .r15 == some (.bin .add .W64 (.reg .r15) (.lit 1)) && loadSym w245.S1.mem 2 16 8 == .reg .r12 &&
    loadSym w245.S1.mem 2 8 8 == .reg .rax && loadSym w245.S1.mem 2 0 8 == .reg .r12 &&
    loadSym w245.S1.mem 1 8 8 == .bin .add .W64 (.reg .r15) (.load 0 32 8) && loadSym w245.S1.mem 1 0 4 == .lit 1 &&
    writesWithin w245.S1 [(1, 0, 4), (1, 8, 16), (2, 0, 24)] && w245.S1.regions == [960, 16, 24, 464, 8] &&
    keeps w245.S2 [.rbp, .r10, .r11] && w245.S2.reg .rax == some (.ptr 0 48) &&
    w245.S2.reg .rbx == some (.load 4 0 8) && w245.S2.reg .rcx == some (.load 4 0 8) &&
    w245.S2.reg .rdx == some (.load 3 456 8) && w245.S2.reg .rsi == some (.reg .rbp) &&
    w245.S2.reg .rdi == some (.ptr 0 288) && w245.S2.reg .rsp == some (.ptr 0 8) &&
    w245.S2.reg .r8 == some (.load 0 368 8) && w245.S2.reg .r9 == some (.load 0 376 8) &&
    w245.S2.reg .r12 == some (.load 3 456 8) && w245.S2.reg .r13 == some (.ptr 0 176) &&
    w245.S2.reg .r14 == some (.load 0 368 8) && w245.S2.reg .r15 == some (.load 0 376 8) &&
    loadSym w245.S2.mem 0 8 8 == .retAddr && loadSym w245.S2.mem 0 16 8 == .ptr 0 48 &&
    loadSym w245.S2.mem 0 176 8 == .bin .add .W64 (.reg .r15) (.lit 1) &&
    loadSym w245.S2.mem 0 168 8 == .load 0 528 8 && loadSym w245.S2.mem 0 160 8 == .load 0 520 8 &&
    loadSym w245.S2.mem 2 16 8 == .reg .r12 && loadSym w245.S2.mem 2 8 8 == .reg .rax &&
    loadSym w245.S2.mem 2 0 8 == .reg .r12 &&
    loadSym w245.S2.mem 1 8 8 == .bin .add .W64 (.reg .r15) (.load 0 32 8) && loadSym w245.S2.mem 1 0 4 == .lit 1 &&
    writesWithin w245.S2 [(0, 8, 24), (0, 160, 184), (1, 0, 4), (1, 8, 16), (2, 0, 24)] &&
    w245.S2.regions == [960, 16, 24, 464, 8]) = true := by
  decide +kernel

theorem w280_ok : (keeps w280.S0 [.rbx, .rbp, .r10, .r11, .r12, .r14, .r15] &&
    w280.S0.reg .rax == some (.ptr 0 96) && w280.S0.reg .rcx == some (.reg .rbx) &&
    w280.S0.reg .rdx == some (.reg .r12) && w280.S0.reg .rsi == some (.reg .rbp) &&
    w280.S0.reg .rdi == some (.ptr 0 312) && w280.S0.reg .rsp == some (.ptr 0 8) &&
    w280.S0.reg .r8 == some (.reg .r14) && w280.S0.reg .r9 == some (.reg .r15) &&
    w280.S0.reg .r13 == some (.ptr 0 176) && loadSym w280.S0.mem 0 8 8 == .retAddr &&
    loadSym w280.S0.mem 0 16 8 == .ptr 0 96 && writesWithin w280.S0 [(0, 8, 24)] &&
    w280.S0.regions == [960]) = true := by
  decide +kernel

theorem w289_ok : (keeps w289.S0 [.rbx, .rbp, .r10, .r11, .r12, .r14, .r15] &&
    w289.S0.reg .rax == some (.ptr 0 160) && w289.S0.reg .rcx == some (.reg .rbx) &&
    w289.S0.reg .rdx == some (.reg .r12) && w289.S0.reg .rsi == some (.reg .rbp) &&
    w289.S0.reg .rdi == some (.ptr 0 336) && w289.S0.reg .rsp == some (.ptr 0 8) &&
    w289.S0.reg .r8 == some (.reg .r14) && w289.S0.reg .r9 == some (.reg .r15) &&
    w289.S0.reg .r13 == some (.ptr 0 176) && loadSym w289.S0.mem 0 8 8 == .retAddr &&
    loadSym w289.S0.mem 0 16 8 == .ptr 0 160 && writesWithin w289.S0 [(0, 8, 24)] &&
    w289.S0.regions == [960]) = true := by
  decide +kernel

theorem w298_ok : (keeps w298.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w298.S0.reg .rbp == some (.bin .add .W64 (.reg .rbp) (.lit 1)) && w298.S0.reg .rsp == some (.ptr 0 16) &&
    w298.S0.reg .r13 == some (.ptr 0 176) && w298.S0.mem == [] && w298.S0.regions == [960] &&
    keeps w298.S1 [.rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r14, .r15] && w298.S1.reg .rax == some (.load 0 248 8) &&
    w298.S1.reg .rbx == some (.ptr 0 160) && w298.S1.reg .rsi == some (.load 0 88 8) &&
    w298.S1.reg .rdi == some (.ptr 0 160) && w298.S1.reg .rbp == some (.bin .add .W64 (.reg .rbp) (.lit 1)) &&
    w298.S1.reg .rsp == some (.ptr 0 8) && w298.S1.reg .r13 == some (.ptr 0 176) &&
    loadSym w298.S1.mem 0 8 8 == .retAddr && loadSym w298.S1.mem 0 528 8 == .load 0 248 8 &&
    loadSym w298.S1.mem 0 520 8 == .lit 0 && loadSym w298.S1.mem 0 560 8 == .load 0 496 8 &&
    loadSym w298.S1.mem 0 552 8 == .load 0 488 8 && loadSym w298.S1.mem 0 544 8 == .load 0 480 8 &&
    loadSym w298.S1.mem 0 536 8 == .load 0 472 8 && loadSym w298.S1.mem 0 576 8 == .load 0 512 8 &&
    loadSym w298.S1.mem 0 568 8 == .load 0 504 8 && writesWithin w298.S1 [(0, 8, 16), (0, 520, 584)] &&
    w298.S1.regions == [960] &&
    keeps w298.S2 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w298.S2.reg .rdi == some (.reg .r14) && w298.S2.reg .rsp == some (.ptr 0 8) &&
    w298.S2.reg .r13 == some (.ptr 0 176) && loadSym w298.S2.mem 0 8 8 == .retAddr &&
    writesWithin w298.S2 [(0, 8, 16)] && w298.S2.regions == [960]) = true := by
  decide +kernel

theorem w302_ok : (keeps w302.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w302.S0.reg .rbp == some (.bin .add .W64 (.reg .rbp) (.lit 1)) && w302.S0.reg .rsp == some (.ptr 0 16) &&
    w302.S0.reg .r13 == some (.ptr 0 176) && w302.S0.mem == [] && w302.S0.regions == [960] &&
    keeps w302.S1 [.rcx, .rdx, .r8, .r9, .r10, .r11, .r12, .r14, .r15] && w302.S1.reg .rax == some (.load 0 248 8) &&
    w302.S1.reg .rbx == some (.ptr 0 160) && w302.S1.reg .rsi == some (.load 0 88 8) &&
    w302.S1.reg .rdi == some (.ptr 0 160) && w302.S1.reg .rbp == some (.bin .add .W64 (.reg .rbp) (.lit 1)) &&
    w302.S1.reg .rsp == some (.ptr 0 8) && w302.S1.reg .r13 == some (.ptr 0 176) &&
    loadSym w302.S1.mem 0 8 8 == .retAddr && loadSym w302.S1.mem 0 528 8 == .load 0 248 8 &&
    loadSym w302.S1.mem 0 520 8 == .lit 0 && loadSym w302.S1.mem 0 560 8 == .load 0 496 8 &&
    loadSym w302.S1.mem 0 552 8 == .load 0 488 8 && loadSym w302.S1.mem 0 544 8 == .load 0 480 8 &&
    loadSym w302.S1.mem 0 536 8 == .load 0 472 8 && loadSym w302.S1.mem 0 576 8 == .load 0 512 8 &&
    loadSym w302.S1.mem 0 568 8 == .load 0 504 8 && writesWithin w302.S1 [(0, 8, 16), (0, 520, 584)] &&
    w302.S1.regions == [960]) = true := by
  decide +kernel

theorem w318_ok : (keeps w318.S0 [.rcx, .rdi, .r8, .r9, .r10, .r11] && w318.S0.reg .rax == some (.lit 8) &&
    w318.S0.reg .rbx == some (.lit 8) && w318.S0.reg .rdx == some (.lit 0) && w318.S0.reg .rsi == some (.lit 1) &&
    w318.S0.reg .rbp == some (.lit 8) && w318.S0.reg .rsp == some (.ptr 0 16) &&
    w318.S0.reg .r12 == some (.ptr 0 160) && w318.S0.reg .r13 == some (.lit 0) &&
    w318.S0.reg .r14 == some (.lit 0) && w318.S0.reg .r15 == some (.lit 8) &&
    loadSym w318.S0.mem 0 176 8 == .lit 0 && loadSym w318.S0.mem 0 168 8 == .lit 8 &&
    loadSym w318.S0.mem 0 160 8 == .lit 0 && loadSym w318.S0.mem 0 80 8 == .load 0 176 8 &&
    writesWithin w318.S0 [(0, 80, 88), (0, 160, 184)] && w318.S0.regions == [960] &&
    keeps w318.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11, .r12] && w318.S1.reg .rbx == some (.load 0 176 8) &&
    w318.S1.reg .rdi == some (.load 0 168 8) && w318.S1.reg .rbp == some (.lit 8) &&
    w318.S1.reg .rsp == some (.ptr 0 8) && w318.S1.reg .r13 == some (.ptr 0 176) &&
    w318.S1.reg .r14 == some (.lit 0) && w318.S1.reg .r15 == some (.load 0 168 8) &&
    loadSym w318.S1.mem 0 8 8 == .retAddr && loadSym w318.S1.mem 0 80 8 == .load 0 176 8 &&
    writesWithin w318.S1 [(0, 8, 16), (0, 80, 88)] && w318.S1.regions == [960] &&
    keeps w318.S2 [.rax, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12] && w318.S2.reg .rbx == some (.load 0 176 8) &&
    w318.S2.reg .rsi == some (.lit 8) && w318.S2.reg .rdi == some (.bin .shl .W64 (.load 0 176 8) (.lit 4)) &&
    w318.S2.reg .rsp == some (.ptr 0 8) && w318.S2.reg .r13 == some (.ptr 0 176) &&
    w318.S2.reg .r14 == some (.bin .shl .W64 (.load 0 176 8) (.lit 4)) && w318.S2.reg .r15 == some (.load 0 168 8) &&
    loadSym w318.S2.mem 0 8 8 == .retAddr && writesWithin w318.S2 [(0, 8, 16)] &&
    w318.S2.regions == [960]) = true := by
  decide +kernel

theorem w327_ok : (
    keeps w327.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w327.S0.reg .rsp == some (.ptr 0 16) && w327.S0.reg .r13 == some (.ptr 0 176) && w327.S0.mem == [] &&
    w327.S0.regions == [960] && keeps w327.S1 [.rbx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w327.S1.reg .rax == some (.bin .add .W64 (.lit 8) (.reg .rax)) &&
    w327.S1.reg .rcx == some (.bin .add .W64 (.reg .r15) (.lit 16)) && w327.S1.reg .rdx == some (.reg .rbx) &&
    w327.S1.reg .rbp == some (.reg .rax) && w327.S1.reg .rsp == some (.ptr 0 16) &&
    w327.S1.reg .r13 == some (.ptr 0 176) && w327.S1.mem == [] && w327.S1.regions == [960]) = true := by
  decide +kernel

theorem w333_ok : (keeps w333.S0 [.rbx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w333.S0.reg .rax == some (.bin .add .W64 (.lit 16) (.reg .rax)) &&
    w333.S0.reg .rcx == some (.bin .add .W64 (.lit 24) (.reg .rcx)) &&
    w333.S0.reg .rdx == some (.bin .sub .W64 (.reg .rdx) (.lit 1)) && w333.S0.reg .rdi == some (.lit 0) &&
    w333.S0.reg .rsp == some (.ptr 0 16) && w333.S0.reg .r13 == some (.ptr 0 176) &&
    loadSym w333.S0.mem 2 8 8 == .reg .rsi && loadSym w333.S0.mem 2 0 8 == .lit 0 &&
    writesWithin w333.S0 [(2, 0, 16)] && w333.S0.regions == [960, 24, 16, 512] &&
    keeps w333.S1 [.rbp, .r8, .r9, .r10, .r11, .r14] && w333.S1.reg .rax == some (.lit 8) &&
    w333.S1.reg .rbx == some (.reg .rbp) && w333.S1.reg .rcx == some (.bin .add .W64 (.lit 24) (.reg .rcx)) &&
    w333.S1.reg .rdx == some (.lit 0) && w333.S1.reg .rsi == some (.lit 1) && w333.S1.reg .rdi == some (.lit 0) &&
    w333.S1.reg .rsp == some (.ptr 0 16) && w333.S1.reg .r12 == some (.ptr 0 160) &&
    w333.S1.reg .r13 == some (.lit 0) && w333.S1.reg .r15 == some (.bin .add .W64 (.reg .rbp) (.reg .r14)) &&
    loadSym w333.S1.mem 0 176 8 == .lit 0 && loadSym w333.S1.mem 0 168 8 == .lit 8 &&
    loadSym w333.S1.mem 0 160 8 == .lit 0 && loadSym w333.S1.mem 0 80 8 == .reg .rbx &&
    loadSym w333.S1.mem 2 8 8 == .reg .rsi && loadSym w333.S1.mem 2 0 8 == .lit 0 &&
    writesWithin w333.S1 [(0, 80, 88), (0, 160, 184), (2, 0, 16)] && w333.S1.regions == [960, 24, 16, 512] &&
    keeps w333.S2 [.rbx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w333.S2.reg .rax == some (.bin .add .W64 (.lit 16) (.reg .rax)) &&
    w333.S2.reg .rcx == some (.bin .add .W64 (.lit 24) (.reg .rcx)) &&
    w333.S2.reg .rdx == some (.bin .sub .W64 (.reg .rdx) (.lit 1)) && w333.S2.reg .rdi == some (.reg .r15) &&
    w333.S2.reg .rsp == some (.ptr 0 8) && w333.S2.reg .r13 == some (.ptr 0 176) &&
    loadSym w333.S2.mem 0 8 8 == .retAddr && loadSym w333.S2.mem 0 80 8 == .reg .rbx &&
    loadSym w333.S2.mem 2 8 8 == .reg .rsi && loadSym w333.S2.mem 2 0 8 == .lit 0 &&
    writesWithin w333.S2 [(0, 8, 16), (0, 80, 88), (2, 0, 16)] && w333.S2.regions == [960, 24, 16, 512] &&
    keeps w333.S3 [.rax, .rbx, .rcx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w333.S3.reg .rsi == some (.load 1 8 8) && w333.S3.reg .rsp == some (.ptr 0 16) &&
    w333.S3.reg .r13 == some (.ptr 0 176) && w333.S3.mem == [] && w333.S3.regions == [960, 24, 16, 512] &&
    keeps w333.S4 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w333.S4.reg .rax == some (.bin .add .W64 (.lit 16) (.reg .rax)) &&
    w333.S4.reg .rcx == some (.bin .add .W64 (.lit 24) (.reg .rcx)) &&
    w333.S4.reg .rdx == some (.bin .sub .W64 (.reg .rdx) (.lit 1)) &&
    w333.S4.reg .rsi == some (.bin .add .W64 (.load 1 16 8) (.load 3 504 8)) && w333.S4.reg .rdi == some (.lit 1) &&
    w333.S4.reg .rsp == some (.ptr 0 16) && w333.S4.reg .r13 == some (.ptr 0 176) &&
    loadSym w333.S4.mem 2 8 8 == .bin .add .W64 (.load 1 16 8) (.load 3 504 8) &&
    loadSym w333.S4.mem 2 0 8 == .lit 1 && writesWithin w333.S4 [(2, 0, 16)] &&
    w333.S4.regions == [960, 24, 16, 512] && keeps w333.S5 [.rbp, .r8, .r9, .r10, .r11, .r14] &&
    w333.S5.reg .rax == some (.lit 8) && w333.S5.reg .rbx == some (.reg .rbp) &&
    w333.S5.reg .rcx == some (.bin .add .W64 (.lit 24) (.reg .rcx)) && w333.S5.reg .rdx == some (.lit 0) &&
    w333.S5.reg .rsi == some (.lit 1) && w333.S5.reg .rdi == some (.lit 1) && w333.S5.reg .rsp == some (.ptr 0 16) &&
    w333.S5.reg .r12 == some (.ptr 0 160) && w333.S5.reg .r13 == some (.lit 0) &&
    w333.S5.reg .r15 == some (.bin .add .W64 (.reg .rbp) (.reg .r14)) && loadSym w333.S5.mem 0 176 8 == .lit 0 &&
    loadSym w333.S5.mem 0 168 8 == .lit 8 && loadSym w333.S5.mem 0 160 8 == .lit 0 &&
    loadSym w333.S5.mem 0 80 8 == .reg .rbx &&
    loadSym w333.S5.mem 2 8 8 == .bin .add .W64 (.load 1 16 8) (.load 3 504 8) &&
    loadSym w333.S5.mem 2 0 8 == .lit 1 && writesWithin w333.S5 [(0, 80, 88), (0, 160, 184), (2, 0, 16)] &&
    w333.S5.regions == [960, 24, 16, 512] && keeps w333.S6 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w333.S6.reg .rax == some (.bin .add .W64 (.lit 16) (.reg .rax)) &&
    w333.S6.reg .rcx == some (.bin .add .W64 (.lit 24) (.reg .rcx)) &&
    w333.S6.reg .rdx == some (.bin .sub .W64 (.reg .rdx) (.lit 1)) &&
    w333.S6.reg .rsi == some (.bin .add .W64 (.load 1 16 8) (.load 3 504 8)) &&
    w333.S6.reg .rdi == some (.reg .r15) && w333.S6.reg .rsp == some (.ptr 0 8) &&
    w333.S6.reg .r13 == some (.ptr 0 176) && loadSym w333.S6.mem 0 8 8 == .retAddr &&
    loadSym w333.S6.mem 0 80 8 == .reg .rbx &&
    loadSym w333.S6.mem 2 8 8 == .bin .add .W64 (.load 1 16 8) (.load 3 504 8) &&
    loadSym w333.S6.mem 2 0 8 == .lit 1 && writesWithin w333.S6 [(0, 8, 16), (0, 80, 88), (2, 0, 16)] &&
    w333.S6.regions == [960, 24, 16, 512]) = true := by
  decide +kernel

theorem w362_ok : (keeps w362.S0 [.rcx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14] &&
    w362.S0.reg .rax == some (.lit 8) && w362.S0.reg .rbx == some (.reg .rbp) && w362.S0.reg .rdx == some (.lit 0) &&
    w362.S0.reg .rsi == some (.lit 1) && w362.S0.reg .rsp == some (.ptr 0 16) &&
    w362.S0.reg .r12 == some (.ptr 0 160) && w362.S0.reg .r13 == some (.lit 0) &&
    w362.S0.reg .r15 == some (.bin .add .W64 (.reg .rbp) (.reg .r14)) && loadSym w362.S0.mem 0 176 8 == .lit 0 &&
    loadSym w362.S0.mem 0 168 8 == .lit 8 && loadSym w362.S0.mem 0 160 8 == .lit 0 &&
    writesWithin w362.S0 [(0, 160, 184)] && w362.S0.regions == [960]) = true := by
  decide +kernel

theorem w373_ok : (keeps w373.S0 [.rax, .rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w373.S0.reg .rcx == some (.reg .rbx) && w373.S0.reg .rsp == some (.ptr 0 16) &&
    w373.S0.reg .r12 == some (.ptr 0 160) && w373.S0.mem == [] && w373.S0.regions == [960]) = true := by
  decide +kernel

theorem w375_ok : (keeps w375.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w375.S0.reg .rdx == some (.reg .r13) && w375.S0.reg .rsi == some (.load 0 168 8) &&
    w375.S0.reg .rdi == some (.ptr 0 520) && w375.S0.reg .rsp == some (.ptr 0 8) &&
    w375.S0.reg .r12 == some (.load 0 168 8) && loadSym w375.S0.mem 0 8 8 == .retAddr &&
    loadSym w375.S0.mem 0 32 8 == .reg .rdx && writesWithin w375.S0 [(0, 8, 16), (0, 32, 40)] &&
    w375.S0.regions == [960, 16, 8] &&
    keeps w375.S1 [.rax, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w375.S1.reg .rbx == some (.bin .add .W64 (.reg .rcx) (.lit 16)) &&
    w375.S1.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 16)) && w375.S1.reg .rsp == some (.ptr 0 16) &&
    w375.S1.reg .r12 == some (.ptr 0 160) && w375.S1.mem == [] && w375.S1.regions == [960, 16, 8] &&
    keeps w375.S2 [.rax, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w375.S2.reg .rbx == some (.bin .add .W64 (.reg .rcx) (.lit 16)) &&
    w375.S2.reg .rcx == some (.bin .shl .W64 (.reg .rsi) (.load 1 8 8)) &&
    w375.S2.reg .rdx == some (.bin .add .W64 (.bin .shl .W64 (.reg .rsi) (.load 1 8 8)) (.reg .rdx)) &&
    w375.S2.reg .rsp == some (.ptr 0 16) && w375.S2.reg .r12 == some (.ptr 0 160) &&
    w375.S2.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) &&
    loadSym w375.S2.mem 0 176 8 == .bin .add .W64 (.reg .r13) (.lit 1) && loadSym w375.S2.mem 2 0 8 == .load 1 8 8 &&
    loadSym w375.S2.mem 0 40 8 == .reg .r14 && writesWithin w375.S2 [(0, 40, 48), (0, 176, 184), (2, 0, 8)] &&
    w375.S2.regions == [960, 16, 8] && keeps w375.S3 [.rax, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w375.S3.reg .rbx == some (.bin .add .W64 (.reg .rcx) (.lit 16)) &&
    w375.S3.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 16)) && w375.S3.reg .rdi == some (.ptr 0 160) &&
    w375.S3.reg .rsp == some (.ptr 0 8) && w375.S3.reg .r12 == some (.ptr 0 160) &&
    w375.S3.reg .r14 == some (.load 1 8 8) && loadSym w375.S3.mem 0 8 8 == .retAddr &&
    loadSym w375.S3.mem 0 32 8 == .reg .rdx && loadSym w375.S3.mem 0 40 8 == .reg .r14 &&
    writesWithin w375.S3 [(0, 8, 16), (0, 32, 48)] && w375.S3.regions == [960, 16, 8]) = true := by
  decide +kernel

theorem w389_ok : (keeps w389.S0 [.rbx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r15] &&
    w389.S0.reg .rax == some (.load 0 168 8) && w389.S0.reg .rcx == some (.bin .shl .W64 (.lit 1) (.reg .r14)) &&
    w389.S0.reg .rdx == some (.bin .add .W64 (.bin .shl .W64 (.lit 1) (.reg .r14)) (.load 0 32 8)) &&
    w389.S0.reg .rsi == some (.lit 1) && w389.S0.reg .rsp == some (.ptr 0 16) &&
    w389.S0.reg .r12 == some (.ptr 0 160) && w389.S0.reg .r13 == some (.bin .add .W64 (.reg .r13) (.lit 1)) &&
    w389.S0.reg .r14 == some (.load 0 40 8) && loadSym w389.S0.mem 0 176 8 == .bin .add .W64 (.reg .r13) (.lit 1) &&
    loadSym w389.S0.mem 1 0 8 == .reg .r14 && writesWithin w389.S0 [(0, 176, 184), (1, 0, 8)] &&
    w389.S0.regions == [960, 8]) = true := by
  decide +kernel

theorem w407_ok : (keeps w407.S0 [.r8, .r9, .r11] && w407.S0.reg .rax == some (.load 0 144 8) &&
    w407.S0.reg .rbx == some (.load 0 904 8) && w407.S0.reg .rdx == some (.lit 0) &&
    w407.S0.reg .rsi == some (.load 0 240 8) && w407.S0.reg .rdi == some (.load 0 32 8) &&
    w407.S0.reg .rbp == some (.load 0 944 8) && w407.S0.reg .rsp == some (.ptr 0 960) &&
    w407.S0.reg .r10 == some (.load 0 520 8) && w407.S0.reg .r12 == some (.load 0 912 8) &&
    w407.S0.reg .r13 == some (.load 0 920 8) && w407.S0.reg .r14 == some (.load 0 928 8) &&
    w407.S0.reg .r15 == some (.load 0 936 8) && loadSym w407.S0.mem 1 200 8 == .load 2 40 8 &&
    loadSym w407.S0.mem 1 192 8 == .load 2 32 8 && loadSym w407.S0.mem 1 184 8 == .load 2 24 8 &&
    loadSym w407.S0.mem 1 176 8 == .load 2 16 8 && loadSym w407.S0.mem 1 168 8 == .load 2 8 8 &&
    loadSym w407.S0.mem 1 160 8 == .load 2 0 8 && loadSym w407.S0.mem 1 152 8 == .load 0 512 8 &&
    loadSym w407.S0.mem 1 144 8 == .load 0 504 8 && loadSym w407.S0.mem 1 136 8 == .load 0 496 8 &&
    loadSym w407.S0.mem 1 128 8 == .load 0 488 8 && loadSym w407.S0.mem 1 120 8 == .load 0 480 8 &&
    loadSym w407.S0.mem 1 112 8 == .load 0 472 8 &&
    loadSym w407.S0.mem 1 96 8 == .ite (.not (.cmp .ult .W64 (.load 0 544 8) (.lit 17))) (.load 0 544 8) (.lit 16) &&
    loadSym w407.S0.mem 1 88 8 == .lit 0 && loadSym w407.S0.mem 1 80 8 == .lit 8 &&
    loadSym w407.S0.mem 1 72 8 == .lit 0 && loadSym w407.S0.mem 1 56 8 == .load 0 344 8 &&
    loadSym w407.S0.mem 1 48 8 == .load 0 336 8 && loadSym w407.S0.mem 1 64 8 == .load 0 352 8 &&
    loadSym w407.S0.mem 1 32 8 == .load 0 320 8 && loadSym w407.S0.mem 1 24 8 == .load 0 312 8 &&
    loadSym w407.S0.mem 1 40 8 == .load 0 328 8 && loadSym w407.S0.mem 1 16 8 == .load 0 304 8 &&
    loadSym w407.S0.mem 1 8 8 == .load 0 296 8 && loadSym w407.S0.mem 1 0 8 == .load 0 288 8 &&
    loadSym w407.S0.mem 0 272 8 == .lit 0 && loadSym w407.S0.mem 0 264 8 == .lit 8 &&
    loadSym w407.S0.mem 0 256 8 == .lit 0 && loadSym w407.S0.mem 0 536 8 == .lit 0 &&
    loadSym w407.S0.mem 0 528 8 == .lit 8 && loadSym w407.S0.mem 0 520 8 == .lit 0 &&
    writesWithin w407.S0 [(0, 256, 280), (0, 520, 544), (1, 0, 208)] && w407.S0.regions == [960, 208, 48] &&
    keeps w407.S1 [.rdx, .rsi, .rbp, .r8, .r9, .r11, .r12, .r14] && w407.S1.reg .rax == some (.lit 8) &&
    w407.S1.reg .rbx == some (.load 0 544 8) && w407.S1.reg .rcx == some (.lit 0) &&
    w407.S1.reg .rdi == some (.reg .rbp) && w407.S1.reg .rsp == some (.ptr 0 8) &&
    w407.S1.reg .r10 == some (.load 0 520 8) && w407.S1.reg .r13 == some (.load 0 528 8) &&
    w407.S1.reg .r15 == some (.bin .sub .W64 (.reg .r15) (.reg .rbp)) && loadSym w407.S1.mem 0 8 8 == .retAddr &&
    loadSym w407.S1.mem 0 272 8 == .lit 0 && loadSym w407.S1.mem 0 264 8 == .lit 8 &&
    loadSym w407.S1.mem 0 256 8 == .lit 0 && loadSym w407.S1.mem 0 536 8 == .lit 0 &&
    loadSym w407.S1.mem 0 528 8 == .lit 8 && loadSym w407.S1.mem 0 520 8 == .lit 0 &&
    writesWithin w407.S1 [(0, 8, 16), (0, 256, 280), (0, 520, 544)] && w407.S1.regions == [960, 208, 48] &&
    keeps w407.S2 [.rdx, .rsi, .rbp, .r8, .r9, .r11, .r12, .r14] && w407.S2.reg .rax == some (.lit 8) &&
    w407.S2.reg .rbx == some (.load 0 544 8) && w407.S2.reg .rcx == some (.lit 0) &&
    w407.S2.reg .rdi == some (.reg .r12) && w407.S2.reg .rsp == some (.ptr 0 8) &&
    w407.S2.reg .r10 == some (.load 0 520 8) && w407.S2.reg .r13 == some (.load 0 528 8) &&
    w407.S2.reg .r15 == some (.bin .sub .W64 (.reg .r15) (.reg .rbp)) && loadSym w407.S2.mem 0 8 8 == .retAddr &&
    loadSym w407.S2.mem 0 272 8 == .lit 0 && loadSym w407.S2.mem 0 264 8 == .lit 8 &&
    loadSym w407.S2.mem 0 256 8 == .lit 0 && loadSym w407.S2.mem 0 536 8 == .lit 0 &&
    loadSym w407.S2.mem 0 528 8 == .lit 8 && loadSym w407.S2.mem 0 520 8 == .lit 0 &&
    writesWithin w407.S2 [(0, 8, 16), (0, 256, 280), (0, 520, 544)] && w407.S2.regions == [960, 208, 48] &&
    keeps w407.S3 [.rdx, .rsi, .rbp, .r8, .r9, .r11, .r12, .r14] && w407.S3.reg .rax == some (.lit 8) &&
    w407.S3.reg .rbx == some (.load 0 544 8) && w407.S3.reg .rcx == some (.lit 0) &&
    w407.S3.reg .rdi == some (.load 0 528 8) && w407.S3.reg .rsp == some (.ptr 0 8) &&
    w407.S3.reg .r10 == some (.load 0 520 8) && w407.S3.reg .r13 == some (.load 0 528 8) &&
    w407.S3.reg .r15 == some (.bin .sub .W64 (.reg .r15) (.reg .rbp)) && loadSym w407.S3.mem 0 8 8 == .retAddr &&
    loadSym w407.S3.mem 0 272 8 == .lit 0 && loadSym w407.S3.mem 0 264 8 == .lit 8 &&
    loadSym w407.S3.mem 0 256 8 == .lit 0 && loadSym w407.S3.mem 0 536 8 == .lit 0 &&
    loadSym w407.S3.mem 0 528 8 == .lit 8 && loadSym w407.S3.mem 0 520 8 == .lit 0 &&
    writesWithin w407.S3 [(0, 8, 16), (0, 256, 280), (0, 520, 544)] && w407.S3.regions == [960, 208, 48] &&
    keeps w407.S4 [.rcx, .rdx, .rbp, .r8, .r9, .r11, .r12] && w407.S4.reg .rax == some (.lit 9223372036854775800) &&
    w407.S4.reg .rbx == some (.load 0 536 8) && w407.S4.reg .rsi == some (.lit 8) &&
    w407.S4.reg .rdi == some (.bin .sub .W64 (.reg .r15) (.reg .rbp)) && w407.S4.reg .rsp == some (.ptr 0 8) &&
    w407.S4.reg .r10 == some (.load 0 520 8) && w407.S4.reg .r13 == some (.load 0 528 8) &&
    w407.S4.reg .r14 == some (.lit 8) && w407.S4.reg .r15 == some (.bin .sub .W64 (.reg .r15) (.reg .rbp)) &&
    loadSym w407.S4.mem 0 8 8 == .retAddr && loadSym w407.S4.mem 0 40 8 == .load 0 544 8 &&
    loadSym w407.S4.mem 0 88 8 == .load 0 520 8 && writesWithin w407.S4 [(0, 8, 16), (0, 40, 48), (0, 88, 96)] &&
    w407.S4.regions == [960, 208, 48] &&
    keeps w407.S5 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w407.S5.reg .rax == some (.lit 9223372036854775800) && w407.S5.reg .rsp == some (.ptr 0 16) &&
    w407.S5.reg .r15 == some (.bin .sub .W64 (.reg .r15) (.reg .rbp)) && w407.S5.mem == [] &&
    w407.S5.regions == [960, 208, 48]) = true := by
  decide +kernel

theorem w426_ok : (csOk w426.S0 && keeps w426.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w426.S0.reg .rsp == some (.ptr 0 16) && w426.S0.mem == [] && w426.S0.regions == [960] &&
    keeps w426.S1 [.rax, .rdi, .rbp, .r8, .r9, .r11, .r12, .r13, .r14] && w426.S1.reg .rbx == some (.load 0 40 8) &&
    w426.S1.reg .rcx == some (.lit 0) &&
    w426.S1.reg .rdx == some (.bin .add .W64 (.reg .r13) (.bin .mul .W64 (.reg .rbx) (.lit 8))) &&
    w426.S1.reg .rsi == some (.reg .r13) && w426.S1.reg .rsp == some (.ptr 0 16) &&
    w426.S1.reg .r10 == some (.load 0 88 8) && w426.S1.reg .r15 == some (.bin .shr .W64 (.reg .r15) (.lit 4)) &&
    loadSym w426.S1.mem 0 536 8 == .lit 0 && loadSym w426.S1.mem 0 528 8 == .reg .rax &&
    loadSym w426.S1.mem 0 520 8 == .bin .shr .W64 (.reg .r15) (.lit 4) && writesWithin w426.S1 [(0, 520, 544)] &&
    w426.S1.regions == [960]) = true := by
  decide +kernel

theorem w438_ok : (keeps w438.S0 [.rax, .rbx, .rdx, .rsi, .rdi, .rbp, .r10, .r11, .r12, .r13, .r15] &&
    w438.S0.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) && w438.S0.reg .rsp == some (.ptr 0 16) &&
    w438.S0.reg .r8 == some (.lit 0) && w438.S0.reg .r9 == some (.lit 18446744073709551615) &&
    w438.S0.reg .r14 == some (.bin .add .W64 (.lit 16) (.reg .r14)) && loadSym w438.S0.mem 2 8 8 == .lit 0 &&
    loadSym w438.S0.mem 2 0 8 == .lit 18446744073709551615 && writesWithin w438.S0 [(2, 0, 16)] &&
    w438.S0.regions == [960, 16, 16, 208, 8, 48] && keeps w438.S1 [.r10, .r11] &&
    w438.S1.reg .rax == some (.load 0 144 8) && w438.S1.reg .rbx == some (.load 0 904 8) &&
    w438.S1.reg .rdx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) && w438.S1.reg .rsi == some (.load 0 240 8) &&
    w438.S1.reg .rdi == some (.load 0 32 8) && w438.S1.reg .rbp == some (.load 0 944 8) &&
    w438.S1.reg .rsp == some (.ptr 0 960) && w438.S1.reg .r8 == some (.lit 0) &&
    w438.S1.reg .r9 == some (.lit 18446744073709551615) && w438.S1.reg .r12 == some (.load 0 912 8) &&
    w438.S1.reg .r13 == some (.load 0 920 8) && w438.S1.reg .r14 == some (.load 0 928 8) &&
    w438.S1.reg .r15 == some (.load 0 936 8) && loadSym w438.S1.mem 3 200 8 == .load 5 40 8 &&
    loadSym w438.S1.mem 3 192 8 == .load 5 32 8 && loadSym w438.S1.mem 3 184 8 == .load 5 24 8 &&
    loadSym w438.S1.mem 3 176 8 == .load 5 16 8 && loadSym w438.S1.mem 3 168 8 == .load 5 8 8 &&
    loadSym w438.S1.mem 3 160 8 == .load 5 0 8 && loadSym w438.S1.mem 3 152 8 == .load 0 512 8 &&
    loadSym w438.S1.mem 3 144 8 == .load 0 504 8 && loadSym w438.S1.mem 3 136 8 == .load 0 496 8 &&
    loadSym w438.S1.mem 3 128 8 == .load 0 488 8 && loadSym w438.S1.mem 3 120 8 == .load 0 480 8 &&
    loadSym w438.S1.mem 3 112 8 == .load 0 472 8 &&
    loadSym w438.S1.mem 3 96 8 == .ite (.not (.cmp .ult .W64 (.reg .rbx) (.lit 17))) (.reg .rbx) (.lit 16) &&
    loadSym w438.S1.mem 3 88 8 == .bin .add .W64 (.reg .rcx) (.lit 1) &&
    loadSym w438.S1.mem 3 80 8 == .load 0 528 8 && loadSym w438.S1.mem 3 72 8 == .load 0 520 8 &&
    loadSym w438.S1.mem 3 56 8 == .load 0 344 8 && loadSym w438.S1.mem 3 48 8 == .load 0 336 8 &&
    loadSym w438.S1.mem 3 64 8 == .load 0 352 8 && loadSym w438.S1.mem 3 32 8 == .load 0 320 8 &&
    loadSym w438.S1.mem 3 24 8 == .load 0 312 8 && loadSym w438.S1.mem 3 40 8 == .load 0 328 8 &&
    loadSym w438.S1.mem 3 16 8 == .load 0 304 8 && loadSym w438.S1.mem 3 8 8 == .load 0 296 8 &&
    loadSym w438.S1.mem 3 0 8 == .load 0 288 8 &&
    loadSym w438.S1.mem 0 272 8 == .bin .add .W64 (.reg .rcx) (.lit 1) &&
    loadSym w438.S1.mem 0 264 8 == .load 0 528 8 && loadSym w438.S1.mem 0 256 8 == .load 0 520 8 &&
    loadSym w438.S1.mem 2 8 8 == .lit 0 && loadSym w438.S1.mem 2 0 8 == .lit 18446744073709551615 &&
    writesWithin w438.S1 [(0, 256, 280), (2, 0, 16), (3, 0, 208)] && w438.S1.regions == [960, 16, 16, 208, 8, 48] &&
    keeps w438.S2 [.rbx, .rdx, .rsi, .rbp, .r10, .r11, .r12, .r13, .r15] &&
    w438.S2.reg .rax == some (.load 0 528 8) && w438.S2.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) &&
    w438.S2.reg .rdi == some (.reg .rbp) && w438.S2.reg .rsp == some (.ptr 0 8) &&
    w438.S2.reg .r8 == some (.lit 0) && w438.S2.reg .r9 == some (.lit 18446744073709551615) &&
    w438.S2.reg .r14 == some (.bin .add .W64 (.lit 16) (.reg .r14)) && loadSym w438.S2.mem 0 8 8 == .retAddr &&
    loadSym w438.S2.mem 0 272 8 == .bin .add .W64 (.reg .rcx) (.lit 1) &&
    loadSym w438.S2.mem 0 264 8 == .load 0 528 8 && loadSym w438.S2.mem 0 256 8 == .load 0 520 8 &&
    loadSym w438.S2.mem 2 8 8 == .lit 0 && loadSym w438.S2.mem 2 0 8 == .lit 18446744073709551615 &&
    writesWithin w438.S2 [(0, 8, 16), (0, 256, 280), (2, 0, 16)] && w438.S2.regions == [960, 16, 16, 208, 8, 48] &&
    keeps w438.S3 [.rbx, .rdx, .rsi, .rbp, .r10, .r11, .r12, .r13, .r15] &&
    w438.S3.reg .rax == some (.load 0 528 8) && w438.S3.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) &&
    w438.S3.reg .rdi == some (.reg .r12) && w438.S3.reg .rsp == some (.ptr 0 8) &&
    w438.S3.reg .r8 == some (.lit 0) && w438.S3.reg .r9 == some (.lit 18446744073709551615) &&
    w438.S3.reg .r14 == some (.bin .add .W64 (.lit 16) (.reg .r14)) && loadSym w438.S3.mem 0 8 8 == .retAddr &&
    loadSym w438.S3.mem 0 272 8 == .bin .add .W64 (.reg .rcx) (.lit 1) &&
    loadSym w438.S3.mem 0 264 8 == .load 0 528 8 && loadSym w438.S3.mem 0 256 8 == .load 0 520 8 &&
    loadSym w438.S3.mem 2 8 8 == .lit 0 && loadSym w438.S3.mem 2 0 8 == .lit 18446744073709551615 &&
    writesWithin w438.S3 [(0, 8, 16), (0, 256, 280), (2, 0, 16)] && w438.S3.regions == [960, 16, 16, 208, 8, 48] &&
    keeps w438.S4 [.rbx, .rdx, .rsi, .rbp, .r10, .r11, .r12, .r13, .r15] &&
    w438.S4.reg .rax == some (.load 0 528 8) && w438.S4.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) &&
    w438.S4.reg .rdi == some (.reg .r13) && w438.S4.reg .rsp == some (.ptr 0 8) &&
    w438.S4.reg .r8 == some (.lit 0) && w438.S4.reg .r9 == some (.lit 18446744073709551615) &&
    w438.S4.reg .r14 == some (.bin .add .W64 (.lit 16) (.reg .r14)) && loadSym w438.S4.mem 0 8 8 == .retAddr &&
    loadSym w438.S4.mem 0 272 8 == .bin .add .W64 (.reg .rcx) (.lit 1) &&
    loadSym w438.S4.mem 0 264 8 == .load 0 528 8 && loadSym w438.S4.mem 0 256 8 == .load 0 520 8 &&
    loadSym w438.S4.mem 2 8 8 == .lit 0 && loadSym w438.S4.mem 2 0 8 == .lit 18446744073709551615 &&
    writesWithin w438.S4 [(0, 8, 16), (0, 256, 280), (2, 0, 16)] && w438.S4.regions == [960, 16, 16, 208, 8, 48] &&
    csOk w438.S5 && keeps w438.S5 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w438.S5.reg .rsp == some (.ptr 0 16) && w438.S5.mem == [] && w438.S5.regions == [960, 16, 16, 208, 8, 48] &&
    keeps w438.S6 [.rax, .rbx, .rdx, .rdi, .rbp, .r10, .r11, .r12, .r13, .r15] &&
    w438.S6.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) &&
    w438.S6.reg .rsi == some (.bin .add .W64 (.lit 8) (.reg .rsi)) && w438.S6.reg .rsp == some (.ptr 0 16) &&
    w438.S6.reg .r8 == some (.load 4 0 8) && w438.S6.reg .r9 == some (.load 1 8 8) &&
    w438.S6.reg .r14 == some (.bin .add .W64 (.lit 16) (.reg .r14)) && loadSym w438.S6.mem 2 8 8 == .load 4 0 8 &&
    loadSym w438.S6.mem 2 0 8 == .load 1 8 8 && writesWithin w438.S6 [(2, 0, 16)] &&
    w438.S6.regions == [960, 16, 16, 208, 8, 48] && keeps w438.S7 [.r10, .r11] &&
    w438.S7.reg .rax == some (.load 0 144 8) && w438.S7.reg .rbx == some (.load 0 904 8) &&
    w438.S7.reg .rdx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) && w438.S7.reg .rsi == some (.load 0 240 8) &&
    w438.S7.reg .rdi == some (.load 0 32 8) && w438.S7.reg .rbp == some (.load 0 944 8) &&
    w438.S7.reg .rsp == some (.ptr 0 960) && w438.S7.reg .r8 == some (.load 4 0 8) &&
    w438.S7.reg .r9 == some (.load 1 8 8) && w438.S7.reg .r12 == some (.load 0 912 8) &&
    w438.S7.reg .r13 == some (.load 0 920 8) && w438.S7.reg .r14 == some (.load 0 928 8) &&
    w438.S7.reg .r15 == some (.load 0 936 8) && loadSym w438.S7.mem 3 200 8 == .load 5 40 8 &&
    loadSym w438.S7.mem 3 192 8 == .load 5 32 8 && loadSym w438.S7.mem 3 184 8 == .load 5 24 8 &&
    loadSym w438.S7.mem 3 176 8 == .load 5 16 8 && loadSym w438.S7.mem 3 168 8 == .load 5 8 8 &&
    loadSym w438.S7.mem 3 160 8 == .load 5 0 8 && loadSym w438.S7.mem 3 152 8 == .load 0 512 8 &&
    loadSym w438.S7.mem 3 144 8 == .load 0 504 8 && loadSym w438.S7.mem 3 136 8 == .load 0 496 8 &&
    loadSym w438.S7.mem 3 128 8 == .load 0 488 8 && loadSym w438.S7.mem 3 120 8 == .load 0 480 8 &&
    loadSym w438.S7.mem 3 112 8 == .load 0 472 8 &&
    loadSym w438.S7.mem 3 96 8 == .ite (.not (.cmp .ult .W64 (.reg .rbx) (.lit 17))) (.reg .rbx) (.lit 16) &&
    loadSym w438.S7.mem 3 88 8 == .bin .add .W64 (.reg .rcx) (.lit 1) &&
    loadSym w438.S7.mem 3 80 8 == .load 0 528 8 && loadSym w438.S7.mem 3 72 8 == .load 0 520 8 &&
    loadSym w438.S7.mem 3 56 8 == .load 0 344 8 && loadSym w438.S7.mem 3 48 8 == .load 0 336 8 &&
    loadSym w438.S7.mem 3 64 8 == .load 0 352 8 && loadSym w438.S7.mem 3 32 8 == .load 0 320 8 &&
    loadSym w438.S7.mem 3 24 8 == .load 0 312 8 && loadSym w438.S7.mem 3 40 8 == .load 0 328 8 &&
    loadSym w438.S7.mem 3 16 8 == .load 0 304 8 && loadSym w438.S7.mem 3 8 8 == .load 0 296 8 &&
    loadSym w438.S7.mem 3 0 8 == .load 0 288 8 &&
    loadSym w438.S7.mem 0 272 8 == .bin .add .W64 (.reg .rcx) (.lit 1) &&
    loadSym w438.S7.mem 0 264 8 == .load 0 528 8 && loadSym w438.S7.mem 0 256 8 == .load 0 520 8 &&
    loadSym w438.S7.mem 2 8 8 == .load 4 0 8 && loadSym w438.S7.mem 2 0 8 == .load 1 8 8 &&
    writesWithin w438.S7 [(0, 256, 280), (2, 0, 16), (3, 0, 208)] && w438.S7.regions == [960, 16, 16, 208, 8, 48] &&
    keeps w438.S8 [.rbx, .rdx, .rbp, .r10, .r11, .r12, .r13, .r15] && w438.S8.reg .rax == some (.load 0 528 8) &&
    w438.S8.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) &&
    w438.S8.reg .rsi == some (.bin .add .W64 (.lit 8) (.reg .rsi)) && w438.S8.reg .rdi == some (.reg .rbp) &&
    w438.S8.reg .rsp == some (.ptr 0 8) && w438.S8.reg .r8 == some (.load 4 0 8) &&
    w438.S8.reg .r9 == some (.load 1 8 8) && w438.S8.reg .r14 == some (.bin .add .W64 (.lit 16) (.reg .r14)) &&
    loadSym w438.S8.mem 0 8 8 == .retAddr && loadSym w438.S8.mem 0 272 8 == .bin .add .W64 (.reg .rcx) (.lit 1) &&
    loadSym w438.S8.mem 0 264 8 == .load 0 528 8 && loadSym w438.S8.mem 0 256 8 == .load 0 520 8 &&
    loadSym w438.S8.mem 2 8 8 == .load 4 0 8 && loadSym w438.S8.mem 2 0 8 == .load 1 8 8 &&
    writesWithin w438.S8 [(0, 8, 16), (0, 256, 280), (2, 0, 16)] && w438.S8.regions == [960, 16, 16, 208, 8, 48] &&
    keeps w438.S9 [.rbx, .rdx, .rbp, .r10, .r11, .r12, .r13, .r15] && w438.S9.reg .rax == some (.load 0 528 8) &&
    w438.S9.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) &&
    w438.S9.reg .rsi == some (.bin .add .W64 (.lit 8) (.reg .rsi)) && w438.S9.reg .rdi == some (.reg .r12) &&
    w438.S9.reg .rsp == some (.ptr 0 8) && w438.S9.reg .r8 == some (.load 4 0 8) &&
    w438.S9.reg .r9 == some (.load 1 8 8) && w438.S9.reg .r14 == some (.bin .add .W64 (.lit 16) (.reg .r14)) &&
    loadSym w438.S9.mem 0 8 8 == .retAddr && loadSym w438.S9.mem 0 272 8 == .bin .add .W64 (.reg .rcx) (.lit 1) &&
    loadSym w438.S9.mem 0 264 8 == .load 0 528 8 && loadSym w438.S9.mem 0 256 8 == .load 0 520 8 &&
    loadSym w438.S9.mem 2 8 8 == .load 4 0 8 && loadSym w438.S9.mem 2 0 8 == .load 1 8 8 &&
    writesWithin w438.S9 [(0, 8, 16), (0, 256, 280), (2, 0, 16)] && w438.S9.regions == [960, 16, 16, 208, 8, 48] &&
    keeps w438.S10 [.rbx, .rdx, .rbp, .r10, .r11, .r12, .r13, .r15] && w438.S10.reg .rax == some (.load 0 528 8) &&
    w438.S10.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) &&
    w438.S10.reg .rsi == some (.bin .add .W64 (.lit 8) (.reg .rsi)) && w438.S10.reg .rdi == some (.reg .r13) &&
    w438.S10.reg .rsp == some (.ptr 0 8) && w438.S10.reg .r8 == some (.load 4 0 8) &&
    w438.S10.reg .r9 == some (.load 1 8 8) && w438.S10.reg .r14 == some (.bin .add .W64 (.lit 16) (.reg .r14)) &&
    loadSym w438.S10.mem 0 8 8 == .retAddr && loadSym w438.S10.mem 0 272 8 == .bin .add .W64 (.reg .rcx) (.lit 1) &&
    loadSym w438.S10.mem 0 264 8 == .load 0 528 8 && loadSym w438.S10.mem 0 256 8 == .load 0 520 8 &&
    loadSym w438.S10.mem 2 8 8 == .load 4 0 8 && loadSym w438.S10.mem 2 0 8 == .load 1 8 8 &&
    writesWithin w438.S10 [(0, 8, 16), (0, 256, 280), (2, 0, 16)] &&
    w438.S10.regions == [960, 16, 16, 208, 8, 48]) = true := by
  decide +kernel

theorem w473_ok : (keeps w473.S0 [.r8, .r9, .r10, .r11] && w473.S0.reg .rax == some (.load 0 144 8) &&
    w473.S0.reg .rbx == some (.load 0 904 8) && w473.S0.reg .rdx == some (.load 0 272 8) &&
    w473.S0.reg .rsi == some (.load 0 240 8) && w473.S0.reg .rdi == some (.load 0 32 8) &&
    w473.S0.reg .rbp == some (.load 0 944 8) && w473.S0.reg .rsp == some (.ptr 0 960) &&
    w473.S0.reg .r12 == some (.load 0 912 8) && w473.S0.reg .r13 == some (.load 0 920 8) &&
    w473.S0.reg .r14 == some (.load 0 928 8) && w473.S0.reg .r15 == some (.load 0 936 8) &&
    loadSym w473.S0.mem 1 200 8 == .load 2 40 8 && loadSym w473.S0.mem 1 192 8 == .load 2 32 8 &&
    loadSym w473.S0.mem 1 184 8 == .load 2 24 8 && loadSym w473.S0.mem 1 176 8 == .load 2 16 8 &&
    loadSym w473.S0.mem 1 168 8 == .load 2 8 8 && loadSym w473.S0.mem 1 160 8 == .load 2 0 8 &&
    loadSym w473.S0.mem 1 152 8 == .load 0 512 8 && loadSym w473.S0.mem 1 144 8 == .load 0 504 8 &&
    loadSym w473.S0.mem 1 136 8 == .load 0 496 8 && loadSym w473.S0.mem 1 128 8 == .load 0 488 8 &&
    loadSym w473.S0.mem 1 120 8 == .load 0 480 8 && loadSym w473.S0.mem 1 112 8 == .load 0 472 8 &&
    loadSym w473.S0.mem 1 96 8 == .ite (.not (.cmp .ult .W64 (.reg .rbx) (.lit 17))) (.reg .rbx) (.lit 16) &&
    loadSym w473.S0.mem 1 88 8 == .load 0 272 8 && loadSym w473.S0.mem 1 80 8 == .load 0 264 8 &&
    loadSym w473.S0.mem 1 72 8 == .load 0 256 8 && loadSym w473.S0.mem 1 56 8 == .load 0 344 8 &&
    loadSym w473.S0.mem 1 48 8 == .load 0 336 8 && loadSym w473.S0.mem 1 64 8 == .load 0 352 8 &&
    loadSym w473.S0.mem 1 32 8 == .load 0 320 8 && loadSym w473.S0.mem 1 24 8 == .load 0 312 8 &&
    loadSym w473.S0.mem 1 40 8 == .load 0 328 8 && loadSym w473.S0.mem 1 16 8 == .load 0 304 8 &&
    loadSym w473.S0.mem 1 8 8 == .load 0 296 8 && loadSym w473.S0.mem 1 0 8 == .load 0 288 8 &&
    writesWithin w473.S0 [(1, 0, 208)] && w473.S0.regions == [960, 208, 48] && csOk w473.S1 &&
    keeps w473.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w473.S1.reg .rdi == some (.reg .rbp) &&
    w473.S1.reg .rsp == some (.ptr 0 8) && loadSym w473.S1.mem 0 8 8 == .retAddr &&
    writesWithin w473.S1 [(0, 8, 16)] && w473.S1.regions == [960, 208, 48] && csOk w473.S2 &&
    keeps w473.S2 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w473.S2.reg .rdi == some (.reg .r12) &&
    w473.S2.reg .rsp == some (.ptr 0 8) && loadSym w473.S2.mem 0 8 8 == .retAddr &&
    writesWithin w473.S2 [(0, 8, 16)] && w473.S2.regions == [960, 208, 48]) = true := by
  decide +kernel

theorem w478_ok : (keeps w478.S0 [.r8, .r9, .r10, .r11] && w478.S0.reg .rax == some (.load 0 144 8) &&
    w478.S0.reg .rbx == some (.load 0 904 8) && w478.S0.reg .rdx == some (.load 0 272 8) &&
    w478.S0.reg .rsi == some (.load 0 240 8) && w478.S0.reg .rdi == some (.load 0 32 8) &&
    w478.S0.reg .rbp == some (.load 0 944 8) && w478.S0.reg .rsp == some (.ptr 0 960) &&
    w478.S0.reg .r12 == some (.load 0 912 8) && w478.S0.reg .r13 == some (.load 0 920 8) &&
    w478.S0.reg .r14 == some (.load 0 928 8) && w478.S0.reg .r15 == some (.load 0 936 8) &&
    loadSym w478.S0.mem 1 200 8 == .load 2 40 8 && loadSym w478.S0.mem 1 192 8 == .load 2 32 8 &&
    loadSym w478.S0.mem 1 184 8 == .load 2 24 8 && loadSym w478.S0.mem 1 176 8 == .load 2 16 8 &&
    loadSym w478.S0.mem 1 168 8 == .load 2 8 8 && loadSym w478.S0.mem 1 160 8 == .load 2 0 8 &&
    loadSym w478.S0.mem 1 152 8 == .load 0 512 8 && loadSym w478.S0.mem 1 144 8 == .load 0 504 8 &&
    loadSym w478.S0.mem 1 136 8 == .load 0 496 8 && loadSym w478.S0.mem 1 128 8 == .load 0 488 8 &&
    loadSym w478.S0.mem 1 120 8 == .load 0 480 8 && loadSym w478.S0.mem 1 112 8 == .load 0 472 8 &&
    loadSym w478.S0.mem 1 96 8 == .ite (.not (.cmp .ult .W64 (.reg .rbx) (.lit 17))) (.reg .rbx) (.lit 16) &&
    loadSym w478.S0.mem 1 88 8 == .load 0 272 8 && loadSym w478.S0.mem 1 80 8 == .load 0 264 8 &&
    loadSym w478.S0.mem 1 72 8 == .load 0 256 8 && loadSym w478.S0.mem 1 56 8 == .load 0 344 8 &&
    loadSym w478.S0.mem 1 48 8 == .load 0 336 8 && loadSym w478.S0.mem 1 64 8 == .load 0 352 8 &&
    loadSym w478.S0.mem 1 32 8 == .load 0 320 8 && loadSym w478.S0.mem 1 24 8 == .load 0 312 8 &&
    loadSym w478.S0.mem 1 40 8 == .load 0 328 8 && loadSym w478.S0.mem 1 16 8 == .load 0 304 8 &&
    loadSym w478.S0.mem 1 8 8 == .load 0 296 8 && loadSym w478.S0.mem 1 0 8 == .load 0 288 8 &&
    writesWithin w478.S0 [(1, 0, 208)] && w478.S0.regions == [960, 208, 48] && csOk w478.S1 &&
    keeps w478.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w478.S1.reg .rdi == some (.reg .rbp) &&
    w478.S1.reg .rsp == some (.ptr 0 8) && loadSym w478.S1.mem 0 8 8 == .retAddr &&
    writesWithin w478.S1 [(0, 8, 16)] && w478.S1.regions == [960, 208, 48]) = true := by
  decide +kernel

theorem w483_ok : (keeps w483.S0 [.r8, .r9, .r10, .r11] && w483.S0.reg .rax == some (.load 0 144 8) &&
    w483.S0.reg .rbx == some (.load 0 904 8) && w483.S0.reg .rdx == some (.load 0 272 8) &&
    w483.S0.reg .rsi == some (.load 0 240 8) && w483.S0.reg .rdi == some (.load 0 32 8) &&
    w483.S0.reg .rbp == some (.load 0 944 8) && w483.S0.reg .rsp == some (.ptr 0 960) &&
    w483.S0.reg .r12 == some (.load 0 912 8) && w483.S0.reg .r13 == some (.load 0 920 8) &&
    w483.S0.reg .r14 == some (.load 0 928 8) && w483.S0.reg .r15 == some (.load 0 936 8) &&
    loadSym w483.S0.mem 1 200 8 == .load 2 40 8 && loadSym w483.S0.mem 1 192 8 == .load 2 32 8 &&
    loadSym w483.S0.mem 1 184 8 == .load 2 24 8 && loadSym w483.S0.mem 1 176 8 == .load 2 16 8 &&
    loadSym w483.S0.mem 1 168 8 == .load 2 8 8 && loadSym w483.S0.mem 1 160 8 == .load 2 0 8 &&
    loadSym w483.S0.mem 1 152 8 == .load 0 512 8 && loadSym w483.S0.mem 1 144 8 == .load 0 504 8 &&
    loadSym w483.S0.mem 1 136 8 == .load 0 496 8 && loadSym w483.S0.mem 1 128 8 == .load 0 488 8 &&
    loadSym w483.S0.mem 1 120 8 == .load 0 480 8 && loadSym w483.S0.mem 1 112 8 == .load 0 472 8 &&
    loadSym w483.S0.mem 1 96 8 == .ite (.not (.cmp .ult .W64 (.reg .rbx) (.lit 17))) (.reg .rbx) (.lit 16) &&
    loadSym w483.S0.mem 1 88 8 == .load 0 272 8 && loadSym w483.S0.mem 1 80 8 == .load 0 264 8 &&
    loadSym w483.S0.mem 1 72 8 == .load 0 256 8 && loadSym w483.S0.mem 1 56 8 == .load 0 344 8 &&
    loadSym w483.S0.mem 1 48 8 == .load 0 336 8 && loadSym w483.S0.mem 1 64 8 == .load 0 352 8 &&
    loadSym w483.S0.mem 1 32 8 == .load 0 320 8 && loadSym w483.S0.mem 1 24 8 == .load 0 312 8 &&
    loadSym w483.S0.mem 1 40 8 == .load 0 328 8 && loadSym w483.S0.mem 1 16 8 == .load 0 304 8 &&
    loadSym w483.S0.mem 1 8 8 == .load 0 296 8 && loadSym w483.S0.mem 1 0 8 == .load 0 288 8 &&
    writesWithin w483.S0 [(1, 0, 208)] && w483.S0.regions == [960, 208, 48]) = true := by
  decide +kernel

end

end X86.Pilot.LayoutOfGenWalks
