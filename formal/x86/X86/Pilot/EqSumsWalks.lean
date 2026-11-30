module

public import X86.Spec.Kit
public import X86.Cfg.Tac2Kit
public import X86.Sym.Div
public import X86.Code.F.Multilinear_eq_sums_30834eaa
public import X86.Code.F.New_call_08289a04
public meta import X86.Code.F.Multilinear_eq_sums_30834eaa
public meta import X86.Sym

/-!
# The walks of `Multilinear_eq_sums`, generated

Written by `scripts/walkgen.py Multilinear_eq_sums`: a draft for a pilot's walks module. Walk `wI` starts at directive
`I`; the cuts are the loop heads, the divisions, the frame's restores and joins. Region 0 is the stack: 336 bytes up
to the return address's end, RSP at its offset in each walk. Further regions are the aliases each walk's accesses
need.
-/

namespace X86.Pilot.EqSumsWalks

open X86.Sym X86.Code.F.Multilinear_eq_sums_30834eaa

@[expose] public section

/-- The pool task's label (`New_call_39`). -/
def taskL : Label := X86.Code.F.New_call_08289a04.sym

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry. -/
def S0 : SState := (init [336] [(.rsp, .ptr 0 328)]).withAlign 0 4
/-- Walk `w21` from directive 21, `subq %r13, %r12`. -/
def S21 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w28` from directive 28, `movq 104(%rsp), %rax`. -/
def S28 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w61` from directive 61, `jmp .LMultilinear_eq_sums_30834eaa_4`. -/
def S61 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w66` from directive 66, `.LMultilinear_eq_sums_30834eaa_4:`. -/
def S66 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w81` from directive 81, `.LMultilinear_eq_sums_30834eaa_6:`. -/
def S81 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w84` from directive 84, `testq %rax, %rax`. -/
def S84 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w88` from directive 88, `.LMultilinear_eq_sums_30834eaa_8:`. -/
def S88 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w102` from directive 102, `movq 72(%rsp), %rdx`. -/
def S102 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w122` from directive 122, `testq %rax, %rax`. -/
def S122 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w134` from directive 134, `.LMultilinear_eq_sums_30834eaa_13:`. -/
def S134 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w142` from directive 142, `cmpq %r12, %rbx`. -/
def S142 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w152` from directive 152, `.LMultilinear_eq_sums_30834eaa_21:`; regions 1 at `.reg .rbx`. -/
def S152 : SState := ((init [336, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rbx) 1 0
/-- Walk `w162` from directive 162, `.LMultilinear_eq_sums_30834eaa_23:`; regions 1 at `.bin .add .W64 (.reg .rdi) (.reg
.rdx)`, 2 at `.bin .add .W64 (.reg .r13) (.reg .rdx)`. -/
def S162 : SState := (((init [336, 16, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .rdi)
    (.reg .rdx)) 1 0).withAlias (.bin .add .W64 (.reg .r13) (.reg .rdx)) 2 0
/-- Walk `w180` from directive 180, `jmp .LMultilinear_eq_sums_30834eaa_27`. -/
def S180 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w181` from directive 181, `.LMultilinear_eq_sums_30834eaa_14:`. -/
def S181 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w184` from directive 184, `.LMultilinear_eq_sums_30834eaa_28:`. -/
def S184 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w189` from directive 189, `.LMultilinear_eq_sums_30834eaa_30:`; regions 1 at `.load 0 48 8`. -/
def S189 : SState := ((init [336, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.load 0 48 8) 1 0
/-- Walk `w199` from directive 199, `.LMultilinear_eq_sums_30834eaa_32:`. -/
def S199 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w204` from directive 204, `.LMultilinear_eq_sums_30834eaa_34:`. -/
def S204 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w221` from directive 221, `.LMultilinear_eq_sums_30834eaa_16:`; regions 1 at `.reg .rbx`. -/
def S221 : SState := ((init [336, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rbx) 1 0
/-- Walk `w226` from directive 226, `jmp .LMultilinear_eq_sums_30834eaa_18`. -/
def S226 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w0 := run code jumps [60, 65, 81, 88, 134, 152, 162, 181, 184, 189, 199, 204, 221] 0 S0
sym_walk w21 := run code jumps [60, 65, 81, 88, 134, 152, 162, 181, 184, 189, 199, 204, 221] 21 S21
sym_walk w28 := run code jumps [60, 65, 81, 88, 134, 152, 162, 181, 184, 189, 199, 204, 221] 28 S28
sym_walk w61 := run code jumps [60, 65, 81, 88, 134, 152, 162, 181, 184, 189, 199, 204, 221] 61 S61
sym_walk w66 := run code jumps [60, 65, 81, 88, 134, 152, 162, 181, 184, 189, 199, 204, 221] 66 S66
sym_walk w81 := run code jumps [60, 65, 81, 88, 134, 152, 162, 181, 184, 189, 199, 204, 221] 81 S81
sym_walk w84 := run code jumps [60, 65, 81, 88, 134, 152, 162, 181, 184, 189, 199, 204, 221] 84 S84
sym_walk w88 := run code jumps [60, 65, 81, 88, 134, 152, 162, 181, 184, 189, 199, 204, 221] 88 S88
/-! ## Past the `DIV`s -/

/-- `rows`: `hi.len()` below 8192 points, else 1. -/
def rowsS : Sym :=
  .ite (.cmp .ult .W64 (.bin .mul .W64 (.load 0 120 8) (.load 0 144 8)) (.lit 8192)) (.load 0 144 8) (.lit 1)

/-- The frame words `w28` writes. -/
def t28 : List (Nat × Sym) :=
  [(56, .reg .r13), (64, rowsS), (160, .load 0 104 8), (168, .load 0 112 8), (176, .load 0 120 8),
    (192, .load 0 128 8), (200, .load 0 136 8), (208, .load 0 144 8), (240, .ptr 0 64), (248, .ptr 0 192),
    (256, .ptr 0 56), (264, .ptr 0 224), (272, .ptr 0 160)]

/-- A state past a `DIV`: the quotient, `rows`, `hi.len()`, the frame words. -/
def dOk (D : SState) (raxS : Sym) : Bool :=
  keeps D [.rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] && D.reg .rax == some raxS &&
    D.reg .rbx == some rowsS && D.reg .rsp == some (.ptr 0 16) && D.reg .r12 == some (.load 0 144 8) &&
    X86.Cfg.symsAt D 0 336 t28 && writesWithin D [(0, 56, 72), (0, 160, 184), (0, 192, 216), (0, 240, 280)] &&
    D.regions == [336]

noncomputable def D65 : SState := (divState .W32 .rbx w28.S1).getD S28

/-- From 61 (`jmp`) to 66. -/
def S61b : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
sym_walk w61b := run code jumps [66] 61 S61b

/-- `blocks`, `8 blocks` at 32 bits, `24 blocks`. -/
def bkS : Sym := .ite (.cmp .ult .W64 (.reg .rax) (.lit 128)) (.reg .rax) (.lit 128)
def b8S : Sym := .un .trunc .W32 (.bin .mul .W64 bkS (.lit 8))

end

end X86.Pilot.EqSumsWalks
