module

public import X86.Spec.Kit
public import X86.Cfg.Tac2Kit
public import X86.Sym.Div
public import X86.Code.F.Multilinear_eq_sums
public import X86.Code.F.New_call_39
public meta import X86.Code.F.Multilinear_eq_sums
public meta import X86.Sym

/-!
# The walks of `Multilinear_eq_sums`, generated

Written by `scripts/walkgen.py Multilinear_eq_sums`: a draft for a pilot's walks module. Walk `wI` starts at directive
`I`; the cuts are the loop heads, the divisions, the frame's restores and joins. Region 0 is the stack: 336 bytes up
to the return address's end, RSP at its offset in each walk. Further regions are the aliases each walk's accesses
need.
-/

namespace X86.Pilot.EqSumsWalks

open X86.Sym X86.Code.F.Multilinear_eq_sums

@[expose] public section

/-- The pool task's label (`New_call_39`). -/
def taskL : Label := X86.Code.F.New_call_39.sym

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry. -/
def S0 : SState := (init [336] [(.rsp, .ptr 0 328)]).withAlign 0 4
/-- Walk `w21` from directive 21, `subq %r13, %r12`. -/
def S21 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w28` from directive 28, `movq 104(%rsp), %rax`. -/
def S28 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w61` from directive 61, `jmp .LMultilinear_eq_sums_4`. -/
def S61 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w66` from directive 66, `.LMultilinear_eq_sums_4:`. -/
def S66 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w81` from directive 81, `.LMultilinear_eq_sums_6:`. -/
def S81 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w84` from directive 84, `testq %rax, %rax`. -/
def S84 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w88` from directive 88, `.LMultilinear_eq_sums_8:`. -/
def S88 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w102` from directive 102, `movq 72(%rsp), %rdx`. -/
def S102 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w122` from directive 122, `testq %rax, %rax`. -/
def S122 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w134` from directive 134, `.LMultilinear_eq_sums_13:`. -/
def S134 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w142` from directive 142, `cmpq %r12, %rbx`. -/
def S142 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w152` from directive 152, `.LMultilinear_eq_sums_21:`; regions 1 at `.reg .rbx`. -/
def S152 : SState := ((init [336, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rbx) 1 0
/-- Walk `w162` from directive 162, `.LMultilinear_eq_sums_23:`; regions 1 at `.bin .add .W64 (.reg .rdi) (.reg
.rdx)`, 2 at `.bin .add .W64 (.reg .r13) (.reg .rdx)`. -/
def S162 : SState := (((init [336, 16, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .rdi)
    (.reg .rdx)) 1 0).withAlias (.bin .add .W64 (.reg .r13) (.reg .rdx)) 2 0
/-- Walk `w180` from directive 180, `jmp .LMultilinear_eq_sums_27`. -/
def S180 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w181` from directive 181, `.LMultilinear_eq_sums_14:`. -/
def S181 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w184` from directive 184, `.LMultilinear_eq_sums_28:`. -/
def S184 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w189` from directive 189, `.LMultilinear_eq_sums_30:`; regions 1 at `.load 0 48 8`. -/
def S189 : SState := ((init [336, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.load 0 48 8) 1 0
/-- Walk `w199` from directive 199, `.LMultilinear_eq_sums_32:`. -/
def S199 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w204` from directive 204, `.LMultilinear_eq_sums_34:`. -/
def S204 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w221` from directive 221, `.LMultilinear_eq_sums_16:`; regions 1 at `.reg .rbx`. -/
def S221 : SState := ((init [336, 16] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rbx) 1 0
/-- Walk `w226` from directive 226, `jmp .LMultilinear_eq_sums_18`. -/
def S226 : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w0 := run code jumps [60, 65, 81, 88, 134, 152, 162, 181, 184, 189, 199, 204, 221] 0 S0
sym_walk w21 := run code jumps [60, 65, 81, 88, 134, 152, 162, 181, 184, 189, 199, 204, 221] 21 S21
sym_walk w28 := run code jumps [60, 65, 81, 88, 134, 152, 162, 181, 184, 189, 199, 204, 221] 28 S28
sym_walk w61 := run code jumps [60, 65, 81, 88, 134, 152, 162, 181, 184, 189, 199, 204, 221] 61 S61
sym_walk w66 := run code jumps [60, 65, 81, 88, 134, 152, 162, 181, 184, 189, 199, 204, 221] 66 S66
sym_walk w81 := run code jumps [60, 65, 81, 88, 134, 152, 162, 181, 184, 189, 199, 204, 221] 81 S81
sym_walk w84 := run code jumps [60, 65, 81, 88, 134, 152, 162, 181, 184, 189, 199, 204, 221] 84 S84
sym_walk w88 := run code jumps [60, 65, 81, 88, 134, 152, 162, 181, 184, 189, 199, 204, 221] 88 S88
sym_walk w102 := run code jumps [60, 65, 81, 88, 134, 152, 162, 181, 184, 189, 199, 204, 221] 102 S102
sym_walk w122 := run code jumps [60, 65, 81, 88, 134, 152, 162, 181, 184, 189, 199, 204, 221] 122 S122
sym_walk w134 := run code jumps [60, 65, 81, 88, 134, 152, 162, 181, 184, 189, 199, 204, 221] 134 S134
sym_walk w142 := run code jumps [60, 65, 81, 88, 134, 152, 162, 181, 184, 189, 199, 204, 221] 142 S142
sym_walk w152 := run code jumps [60, 65, 81, 88, 134, 152, 162, 181, 184, 189, 199, 204, 221] 152 S152
sym_walk w162 := run code jumps [60, 65, 81, 88, 134, 152, 162, 181, 184, 189, 199, 204, 221] 162 S162
sym_walk w180 := run code jumps [60, 65, 81, 88, 134, 152, 162, 181, 184, 189, 199, 204, 221] 180 S180
sym_walk w181 := run code jumps [60, 65, 81, 88, 134, 152, 162, 181, 184, 189, 199, 204, 221] 181 S181
sym_walk w184 := run code jumps [60, 65, 81, 88, 134, 152, 162, 181, 184, 189, 199, 204, 221] 184 S184
sym_walk w189 := run code jumps [60, 65, 81, 88, 134, 152, 162, 181, 184, 189, 199, 204, 221] 189 S189
sym_walk w199 := run code jumps [60, 65, 81, 88, 134, 152, 162, 181, 184, 189, 199, 204, 221] 199 S199
sym_walk w204 := run code jumps [60, 65, 81, 88, 134, 152, 162, 181, 184, 189, 199, 204, 221] 204 S204
sym_walk w221 := run code jumps [60, 65, 81, 88, 134, 152, 162, 181, 184, 189, 199, 204, 221] 221 S221
sym_walk w226 := run code jumps [60, 65, 81, 88, 134, 152, 162, 181, 184, 189, 199, 204, 221] 226 S226

theorem w0_ok : (keeps w0.S0 [.rax, .rbx, .rcx, .rsi, .r8, .r9, .r10, .r11] &&
    w0.S0.reg .rdx == some (.ite (.cmp .ult .W64 (.reg .rdx) (.lit 10)) (.reg .rdx) (.lit 10)) &&
    w0.S0.reg .rdi == some (.ptr 0 104) && w0.S0.reg .rbp == some (.reg .rsi) && w0.S0.reg .rsp == some (.ptr 0 8) &&
    w0.S0.reg .r12 == some (.reg .rdx) &&
    w0.S0.reg .r13 == some (.ite (.cmp .ult .W64 (.reg .rdx) (.lit 10)) (.reg .rdx) (.lit 10)) &&
    w0.S0.reg .r14 == some (.reg .r8) && w0.S0.reg .r15 == some (.reg .rcx) && loadSym w0.S0.mem 0 8 8 == .retAddr &&
    loadSym w0.S0.mem 0 232 8 == .reg .r8 && loadSym w0.S0.mem 0 224 8 == .reg .rcx &&
    loadSym w0.S0.mem 0 48 8 == .reg .rdi && loadSym w0.S0.mem 0 280 8 == .reg .rbx &&
    loadSym w0.S0.mem 0 288 8 == .reg .r12 && loadSym w0.S0.mem 0 296 8 == .reg .r13 &&
    loadSym w0.S0.mem 0 304 8 == .reg .r14 && loadSym w0.S0.mem 0 312 8 == .reg .r15 &&
    loadSym w0.S0.mem 0 320 8 == .reg .rbp &&
    writesWithin w0.S0 [(0, 8, 16), (0, 48, 56), (0, 224, 240), (0, 280, 328)] &&
    w0.S0.regions == [336]) = true := by
  decide +kernel

theorem w21_ok : (keeps w21.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w21.S0.reg .rdx == some (.bin .sub .W64 (.reg .r12) (.reg .r13)) &&
    w21.S0.reg .rsi == some (.bin .add .W64 (.reg .rbp) (.bin .shl .W32 (.un .trunc .W32 (.reg .r13)) (.lit 4))) &&
    w21.S0.reg .rdi == some (.ptr 0 128) && w21.S0.reg .rsp == some (.ptr 0 8) &&
    w21.S0.reg .r12 == some (.bin .sub .W64 (.reg .r12) (.reg .r13)) && loadSym w21.S0.mem 0 8 8 == .retAddr &&
    writesWithin w21.S0 [(0, 8, 16)] && w21.S0.regions == [336]) = true := by
  decide +kernel

theorem w28_ok : (keeps w28.S0 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w28.S0.reg .rax == some (.ptr 0 160) &&
w28.S0.reg .rbx == some (.ite (.cmp .ult .W64 (.bin .mul .W64 (.load 0 120 8) (.load 0 144 8)) (.lit 8192)) (.load 0
      144 8) (.lit 1)) && w28.S0.reg .rsp == some (.ptr 0 16) && w28.S0.reg .r12 == some (.load 0 144 8) &&
    loadSym w28.S0.mem 0 272 8 == .ptr 0 160 && loadSym w28.S0.mem 0 264 8 == .ptr 0 224 &&
    loadSym w28.S0.mem 0 256 8 == .ptr 0 56 && loadSym w28.S0.mem 0 248 8 == .ptr 0 192 &&
    loadSym w28.S0.mem 0 240 8 == .ptr 0 64 &&
loadSym w28.S0.mem 0 64 8 == .ite (.cmp .ult .W64 (.bin .mul .W64 (.load 0 120 8) (.load 0 144 8)) (.lit 8192)) (.load
      0 144 8) (.lit 1) && loadSym w28.S0.mem 0 56 8 == .reg .r13 && loadSym w28.S0.mem 0 200 8 == .load 0 136 8 &&
    loadSym w28.S0.mem 0 192 8 == .load 0 128 8 && loadSym w28.S0.mem 0 208 8 == .load 0 144 8 &&
    loadSym w28.S0.mem 0 176 8 == .load 0 120 8 && loadSym w28.S0.mem 0 168 8 == .load 0 112 8 &&
    loadSym w28.S0.mem 0 160 8 == .load 0 104 8 &&
    writesWithin w28.S0 [(0, 56, 72), (0, 160, 184), (0, 192, 216), (0, 240, 280)] && w28.S0.regions == [336] &&
    keeps w28.S1 [.rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w28.S1.reg .rax == some (.un .trunc .W32 (.load 0 144 8)) &&
w28.S1.reg .rbx == some (.ite (.cmp .ult .W64 (.bin .mul .W64 (.load 0 120 8) (.load 0 144 8)) (.lit 8192)) (.load 0
      144 8) (.lit 1)) && w28.S1.reg .rdx == some (.lit 0) && w28.S1.reg .rsp == some (.ptr 0 16) &&
    w28.S1.reg .r12 == some (.load 0 144 8) && loadSym w28.S1.mem 0 272 8 == .ptr 0 160 &&
    loadSym w28.S1.mem 0 264 8 == .ptr 0 224 && loadSym w28.S1.mem 0 256 8 == .ptr 0 56 &&
    loadSym w28.S1.mem 0 248 8 == .ptr 0 192 && loadSym w28.S1.mem 0 240 8 == .ptr 0 64 &&
loadSym w28.S1.mem 0 64 8 == .ite (.cmp .ult .W64 (.bin .mul .W64 (.load 0 120 8) (.load 0 144 8)) (.lit 8192)) (.load
      0 144 8) (.lit 1) && loadSym w28.S1.mem 0 56 8 == .reg .r13 && loadSym w28.S1.mem 0 200 8 == .load 0 136 8 &&
    loadSym w28.S1.mem 0 192 8 == .load 0 128 8 && loadSym w28.S1.mem 0 208 8 == .load 0 144 8 &&
    loadSym w28.S1.mem 0 176 8 == .load 0 120 8 && loadSym w28.S1.mem 0 168 8 == .load 0 112 8 &&
    loadSym w28.S1.mem 0 160 8 == .load 0 104 8 &&
    writesWithin w28.S1 [(0, 56, 72), (0, 160, 184), (0, 192, 216), (0, 240, 280)] && w28.S1.regions == [336] &&
    keeps w28.S2 [.rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    w28.S2.reg .rax == some (.load 0 144 8) &&
w28.S2.reg .rbx == some (.ite (.cmp .ult .W64 (.bin .mul .W64 (.load 0 120 8) (.load 0 144 8)) (.lit 8192)) (.load 0
      144 8) (.lit 1)) && w28.S2.reg .rdx == some (.lit 0) && w28.S2.reg .rsp == some (.ptr 0 16) &&
    w28.S2.reg .r12 == some (.load 0 144 8) && loadSym w28.S2.mem 0 272 8 == .ptr 0 160 &&
    loadSym w28.S2.mem 0 264 8 == .ptr 0 224 && loadSym w28.S2.mem 0 256 8 == .ptr 0 56 &&
    loadSym w28.S2.mem 0 248 8 == .ptr 0 192 && loadSym w28.S2.mem 0 240 8 == .ptr 0 64 &&
loadSym w28.S2.mem 0 64 8 == .ite (.cmp .ult .W64 (.bin .mul .W64 (.load 0 120 8) (.load 0 144 8)) (.lit 8192)) (.load
      0 144 8) (.lit 1) && loadSym w28.S2.mem 0 56 8 == .reg .r13 && loadSym w28.S2.mem 0 200 8 == .load 0 136 8 &&
    loadSym w28.S2.mem 0 192 8 == .load 0 128 8 && loadSym w28.S2.mem 0 208 8 == .load 0 144 8 &&
    loadSym w28.S2.mem 0 176 8 == .load 0 120 8 && loadSym w28.S2.mem 0 168 8 == .load 0 112 8 &&
    loadSym w28.S2.mem 0 160 8 == .load 0 104 8 &&
    writesWithin w28.S2 [(0, 56, 72), (0, 160, 184), (0, 192, 216), (0, 240, 280)] &&
    w28.S2.regions == [336]) = true := by
  decide +kernel

theorem w61_ok : (keeps w61.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
w61.S0.reg .rax == some (.un .trunc .W32 (.bin .mul .W64 (.ite (.cmp .ult .W64 (.reg .rax) (.lit 128)) (.reg .rax)
      (.lit 128)) (.lit 8))) && w61.S0.reg .rsp == some (.ptr 0 16) &&
    w61.S0.reg .r13 == some (.ite (.cmp .ult .W64 (.reg .rax) (.lit 128)) (.reg .rax) (.lit 128)) &&
    loadSym w61.S0.mem 0 96 8 == .ite (.cmp .ult .W64 (.reg .rax) (.lit 128)) (.reg .rax) (.lit 128) &&
    loadSym w61.S0.mem 0 88 8 == .reg .r14 && loadSym w61.S0.mem 0 80 8 == .reg .r15 &&
    loadSym w61.S0.mem 0 72 8 == .reg .rax && writesWithin w61.S0 [(0, 72, 104)] && w61.S0.regions == [336] &&
    keeps w61.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12] &&
w61.S1.reg .rax == some (.un .trunc .W32 (.bin .mul .W64 (.ite (.cmp .ult .W64 (.reg .rax) (.lit 128)) (.reg .rax)
      (.lit 128)) (.lit 8))) && w61.S1.reg .rsp == some (.ptr 0 16) &&
    w61.S1.reg .r13 == some (.ite (.cmp .ult .W64 (.reg .rax) (.lit 128)) (.reg .rax) (.lit 128)) &&
    w61.S1.reg .r15 == some (.lit 8) && loadSym w61.S1.mem 0 40 8 == .lit 0 &&
    loadSym w61.S1.mem 0 96 8 == .ite (.cmp .ult .W64 (.reg .rax) (.lit 128)) (.reg .rax) (.lit 128) &&
    loadSym w61.S1.mem 0 88 8 == .reg .r14 && loadSym w61.S1.mem 0 80 8 == .reg .r15 &&
    loadSym w61.S1.mem 0 72 8 == .reg .rax && writesWithin w61.S1 [(0, 40, 48), (0, 72, 104)] &&
    w61.S1.regions == [336]) = true := by
  decide +kernel

theorem w66_ok : (keeps w66.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
w66.S0.reg .rax == some (.un .trunc .W32 (.bin .mul .W64 (.ite (.cmp .ult .W64 (.reg .rax) (.lit 128)) (.reg .rax)
      (.lit 128)) (.lit 8))) && w66.S0.reg .rsp == some (.ptr 0 16) &&
    w66.S0.reg .r13 == some (.ite (.cmp .ult .W64 (.reg .rax) (.lit 128)) (.reg .rax) (.lit 128)) &&
    loadSym w66.S0.mem 0 96 8 == .ite (.cmp .ult .W64 (.reg .rax) (.lit 128)) (.reg .rax) (.lit 128) &&
    loadSym w66.S0.mem 0 88 8 == .reg .r14 && loadSym w66.S0.mem 0 80 8 == .reg .r15 &&
    loadSym w66.S0.mem 0 72 8 == .reg .rax && writesWithin w66.S0 [(0, 72, 104)] && w66.S0.regions == [336] &&
    keeps w66.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12] &&
w66.S1.reg .rax == some (.un .trunc .W32 (.bin .mul .W64 (.ite (.cmp .ult .W64 (.reg .rax) (.lit 128)) (.reg .rax)
      (.lit 128)) (.lit 8))) && w66.S1.reg .rsp == some (.ptr 0 16) &&
    w66.S1.reg .r13 == some (.ite (.cmp .ult .W64 (.reg .rax) (.lit 128)) (.reg .rax) (.lit 128)) &&
    w66.S1.reg .r15 == some (.lit 8) && loadSym w66.S1.mem 0 40 8 == .lit 0 &&
    loadSym w66.S1.mem 0 96 8 == .ite (.cmp .ult .W64 (.reg .rax) (.lit 128)) (.reg .rax) (.lit 128) &&
    loadSym w66.S1.mem 0 88 8 == .reg .r14 && loadSym w66.S1.mem 0 80 8 == .reg .r15 &&
    loadSym w66.S1.mem 0 72 8 == .reg .rax && writesWithin w66.S1 [(0, 40, 48), (0, 72, 104)] &&
    w66.S1.regions == [336]) = true := by
  decide +kernel

theorem w81_ok : (csOk w81.S0 && keeps w81.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    w81.S0.reg .rdi == some (.reg .r14) && w81.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym w81.S0.mem 0 8 8 == .retAddr && writesWithin w81.S0 [(0, 8, 16)] && w81.S0.regions == [336]) = true := by
  decide +kernel

theorem w84_ok : (csOk w84.S0 && keeps w84.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w84.S0.reg .rsp == some (.ptr 0 16) && w84.S0.mem == [] && w84.S0.regions == [336] &&
    keeps w84.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w84.S1.reg .rsp == some (.ptr 0 16) && w84.S1.reg .r15 == some (.reg .rax) &&
    loadSym w84.S1.mem 0 40 8 == .reg .r13 && writesWithin w84.S1 [(0, 40, 48)] &&
    w84.S1.regions == [336]) = true := by
  decide +kernel

theorem w88_ok : (csOk w88.S0 && keeps w88.S0 [.rax, .r8, .r9, .r10, .r11] && w88.S0.reg .rcx == some (.ptr 0 240) &&
    w88.S0.reg .rdx == some (.ptr 0 104) &&
w88.S0.reg .rsi == some (.un .trunc .W32 (.label taskL)) && w88.S0.reg .rdi == some (.reg .r13) &&
    w88.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym w88.S0.mem 0 8 8 == .retAddr && loadSym w88.S0.mem 0 136 8 == .reg .r15 &&
    loadSym w88.S0.mem 0 128 8 == .ptr 0 240 && loadSym w88.S0.mem 0 120 8 == .ptr 0 96 &&
    loadSym w88.S0.mem 0 112 8 == .ptr 0 72 && loadSym w88.S0.mem 0 104 8 == .ptr 0 80 &&
    writesWithin w88.S0 [(0, 8, 16), (0, 104, 144)] && w88.S0.regions == [336]) = true := by
  decide +kernel

theorem w102_ok : (keeps w102.S0 [.rbx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w102.S0.reg .rax == some (.reg .r15) &&
w102.S0.reg .rcx == some (.bin .merge .W8 (.lit 9223372036854775801) (.ite (.cmp .ult .W64 (.bin .shl .W64 (.load 0 88
      8) (.lit 4)) (.lit 9223372036854775801)) (.lit 1) (.lit 0))) && w102.S0.reg .rdx == some (.load 0 88 8) &&
    w102.S0.reg .rbp == some (.bin .shl .W64 (.load 0 88 8) (.lit 4)) && w102.S0.reg .rsp == some (.ptr 0 16) &&
    w102.S0.reg .r13 == some (.lit 8) && w102.S0.reg .r15 == some (.load 0 88 8) &&
    loadSym w102.S0.mem 0 24 8 == .lit 0 && loadSym w102.S0.mem 0 16 8 == .reg .r15 &&
    loadSym w102.S0.mem 0 32 8 == .load 0 88 8 && writesWithin w102.S0 [(0, 16, 40)] && w102.S0.regions == [336] &&
    keeps w102.S1 [.rbx, .rsi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
w102.S1.reg .rax == some (.bin .merge .W8 (.bin .shr .W64 (.load 0 88 8) (.lit 60)) (.ite (.cmp .eq .W64 (.bin .shr
      .W64 (.load 0 88 8) (.lit 60)) (.lit 0)) (.lit 1) (.lit 0))) &&
w102.S1.reg .rcx == some (.bin .merge .W8 (.lit 9223372036854775801) (.ite (.cmp .ult .W64 (.bin .shl .W64 (.load 0 88
      8) (.lit 4)) (.lit 9223372036854775801)) (.lit 1) (.lit 0))) && w102.S1.reg .rdx == some (.load 0 88 8) &&
    w102.S1.reg .rdi == some (.bin .shl .W64 (.load 0 88 8) (.lit 4)) &&
    w102.S1.reg .rbp == some (.bin .shl .W64 (.load 0 88 8) (.lit 4)) && w102.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym w102.S1.mem 0 8 8 == .retAddr && loadSym w102.S1.mem 0 16 8 == .reg .r15 &&
    loadSym w102.S1.mem 0 32 8 == .load 0 88 8 && writesWithin w102.S1 [(0, 8, 24), (0, 32, 40)] &&
    w102.S1.regions == [336] && keeps w102.S2 [.rbx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
w102.S2.reg .rax == some (.bin .merge .W8 (.bin .shr .W64 (.load 0 88 8) (.lit 60)) (.ite (.cmp .eq .W64 (.bin .shr
      .W64 (.load 0 88 8) (.lit 60)) (.lit 0)) (.lit 1) (.lit 0))) &&
w102.S2.reg .rcx == some (.bin .merge .W8 (.lit 9223372036854775801) (.ite (.cmp .ult .W64 (.bin .shl .W64 (.load 0 88
      8) (.lit 4)) (.lit 9223372036854775801)) (.lit 1) (.lit 0))) && w102.S2.reg .rdx == some (.load 0 88 8) &&
    w102.S2.reg .rbp == some (.bin .shl .W64 (.load 0 88 8) (.lit 4)) && w102.S2.reg .rsp == some (.ptr 0 16) &&
    w102.S2.mem == [] && w102.S2.regions == [336]) = true := by
  decide +kernel

theorem w122_ok : (
    keeps w122.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w122.S0.reg .rsp == some (.ptr 0 16) && w122.S0.reg .r15 == some (.load 0 32 8) && w122.S0.mem == [] &&
    w122.S0.regions == [336] &&
    keeps w122.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r14] &&
    w122.S1.reg .rax == some (.load 0 16 8) && w122.S1.reg .rsp == some (.ptr 0 16) &&
    w122.S1.reg .r13 == some (.reg .rax) && w122.S1.reg .r15 == some (.load 0 32 8) &&
    loadSym w122.S1.mem 0 24 8 == .load 0 32 8 && writesWithin w122.S1 [(0, 24, 32)] &&
    w122.S1.regions == [336]) = true := by
  decide +kernel

theorem w134_ok : (
    keeps w134.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w134.S0.reg .rsp == some (.ptr 0 16) && w134.S0.reg .r14 == some (.bin .add .W64 (.reg .rax) (.reg .r14)) &&
    w134.S0.mem == [] && w134.S0.regions == [336] &&
    keeps w134.S1 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w134.S1.reg .rdx == some (.reg .rbp) && w134.S1.reg .rsi == some (.lit 0) &&
    w134.S1.reg .rdi == some (.reg .r13) && w134.S1.reg .rsp == some (.ptr 0 8) &&
    w134.S1.reg .r14 == some (.bin .add .W64 (.reg .rax) (.reg .r14)) && loadSym w134.S1.mem 0 8 8 == .retAddr &&
    writesWithin w134.S1 [(0, 8, 16)] && w134.S1.regions == [336]) = true := by
  decide +kernel

theorem w142_ok : (csOk w142.S0 && keeps w142.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w142.S0.reg .rsp == some (.ptr 0 16) && w142.S0.mem == [] && w142.S0.regions == [336] &&
    keeps w142.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w142.S1.reg .rbx == some (.load 0 16 8) && w142.S1.reg .rbp == some (.bin .add .W64 (.reg .r13) (.reg .rbp)) &&
    w142.S1.reg .rsp == some (.ptr 0 16) && w142.S1.mem == [] && w142.S1.regions == [336]) = true := by
  decide +kernel

theorem w152_ok : (keeps w152.S0 [.rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w152.S0.reg .rax == some (.load 1 0 8) && w152.S0.reg .rbx == some (.bin .add .W64 (.lit 24) (.reg .rbx)) &&
    w152.S0.reg .rcx == some (.load 1 16 8) && w152.S0.reg .rdi == some (.load 1 8 8) &&
    w152.S0.reg .rsp == some (.ptr 0 16) && w152.S0.mem == [] && w152.S0.regions == [336, 24] && csOk w152.S1 &&
    keeps w152.S1 [.rdx, .rsi, .r8, .r9, .r10, .r11] && w152.S1.reg .rax == some (.load 1 0 8) &&
    w152.S1.reg .rcx == some (.load 1 16 8) && w152.S1.reg .rdi == some (.load 1 8 8) &&
    w152.S1.reg .rsp == some (.ptr 0 8) && loadSym w152.S1.mem 0 8 8 == .retAddr &&
    writesWithin w152.S1 [(0, 8, 16)] && w152.S1.regions == [336, 24] && csOk w152.S2 &&
    keeps w152.S2 [.rsi, .r8, .r9, .r10, .r11] && w152.S2.reg .rax == some (.load 1 0 8) &&
    w152.S2.reg .rcx == some (.bin .add .W64 (.load 1 8 8) (.bin .shl .W64 (.load 1 16 8) (.lit 4))) &&
    w152.S2.reg .rdx == some (.lit 0) && w152.S2.reg .rdi == some (.load 1 8 8) &&
    w152.S2.reg .rsp == some (.ptr 0 16) && w152.S2.mem == [] && w152.S2.regions == [336, 24]) = true := by
  decide +kernel

theorem w162_ok : (keeps w162.S0 [.rax, .rcx, .rdx, .rdi, .rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w162.S0.reg .rbx == some (.bin .add .W64 (.lit 24) (.reg .rbx)) &&
    w162.S0.reg .rsi == some (.bin .add .W64 (.lit 16) (.bin .add .W64 (.reg .rdx) (.reg .r13))) &&
    w162.S0.reg .rsp == some (.ptr 0 16) && w162.S0.reg .r8 == some (.load 1 8 8) &&
    loadSym w162.S0.mem 2 8 8 == .bin .xor .W64 (.load 2 8 8) (.load 1 8 8) &&
    loadSym w162.S0.mem 2 0 8 == .bin .xor .W64 (.load 2 0 8) (.load 1 0 8) && writesWithin w162.S0 [(2, 0, 16)] &&
    w162.S0.regions == [336, 16, 16] && csOk w162.S1 && keeps w162.S1 [.rax, .rcx, .rdx, .rdi, .r9, .r10, .r11] &&
    w162.S1.reg .rsi == some (.bin .add .W64 (.lit 16) (.bin .add .W64 (.reg .rdx) (.reg .r13))) &&
    w162.S1.reg .rsp == some (.ptr 0 8) && w162.S1.reg .r8 == some (.load 1 8 8) &&
    loadSym w162.S1.mem 0 8 8 == .retAddr &&
    loadSym w162.S1.mem 2 8 8 == .bin .xor .W64 (.load 2 8 8) (.load 1 8 8) &&
    loadSym w162.S1.mem 2 0 8 == .bin .xor .W64 (.load 2 0 8) (.load 1 0 8) &&
    writesWithin w162.S1 [(0, 8, 16), (2, 0, 16)] && w162.S1.regions == [336, 16, 16] && csOk w162.S2 &&
    keeps w162.S2 [.rax, .rcx, .rdi, .r9, .r10, .r11] &&
    w162.S2.reg .rdx == some (.bin .add .W64 (.lit 16) (.reg .rdx)) &&
    w162.S2.reg .rsi == some (.bin .add .W64 (.lit 16) (.bin .add .W64 (.reg .rdi) (.reg .rdx))) &&
    w162.S2.reg .rsp == some (.ptr 0 16) && w162.S2.reg .r8 == some (.load 1 8 8) &&
    loadSym w162.S2.mem 2 8 8 == .bin .xor .W64 (.load 2 8 8) (.load 1 8 8) &&
    loadSym w162.S2.mem 2 0 8 == .bin .xor .W64 (.load 2 0 8) (.load 1 0 8) && writesWithin w162.S2 [(2, 0, 16)] &&
    w162.S2.regions == [336, 16, 16] &&
    keeps w162.S3 [.rax, .rcx, .rdi, .rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w162.S3.reg .rbx == some (.bin .add .W64 (.lit 24) (.reg .rbx)) &&
    w162.S3.reg .rdx == some (.bin .add .W64 (.lit 16) (.reg .rdx)) &&
    w162.S3.reg .rsi == some (.bin .add .W64 (.lit 16) (.bin .add .W64 (.reg .rdi) (.reg .rdx))) &&
    w162.S3.reg .rsp == some (.ptr 0 16) && w162.S3.reg .r8 == some (.load 1 8 8) &&
    loadSym w162.S3.mem 2 8 8 == .bin .xor .W64 (.load 2 8 8) (.load 1 8 8) &&
    loadSym w162.S3.mem 2 0 8 == .bin .xor .W64 (.load 2 0 8) (.load 1 0 8) && writesWithin w162.S3 [(2, 0, 16)] &&
    w162.S3.regions == [336, 16, 16] && csOk w162.S4 && keeps w162.S4 [.rax, .rcx, .rdi, .r9, .r10, .r11] &&
    w162.S4.reg .rdx == some (.bin .add .W64 (.lit 16) (.reg .rdx)) &&
    w162.S4.reg .rsi == some (.bin .add .W64 (.lit 16) (.bin .add .W64 (.reg .rdi) (.reg .rdx))) &&
    w162.S4.reg .rsp == some (.ptr 0 8) && w162.S4.reg .r8 == some (.load 1 8 8) &&
    loadSym w162.S4.mem 0 8 8 == .retAddr &&
    loadSym w162.S4.mem 2 8 8 == .bin .xor .W64 (.load 2 8 8) (.load 1 8 8) &&
    loadSym w162.S4.mem 2 0 8 == .bin .xor .W64 (.load 2 0 8) (.load 1 0 8) &&
    writesWithin w162.S4 [(0, 8, 16), (2, 0, 16)] && w162.S4.regions == [336, 16, 16]) = true := by
  decide +kernel

theorem w180_ok : (
    keeps w180.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w180.S0.reg .rbx == some (.bin .add .W64 (.lit 24) (.reg .rbx)) && w180.S0.reg .rsp == some (.ptr 0 16) &&
    w180.S0.mem == [] && w180.S0.regions == [336]) = true := by
  decide +kernel

theorem w181_ok : (
    keeps w181.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w181.S0.reg .rbx == some (.load 0 16 8) && w181.S0.reg .rsp == some (.ptr 0 16) && w181.S0.mem == [] &&
    w181.S0.regions == [336] && csOk w181.S1 && keeps w181.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w181.S1.reg .rsp == some (.ptr 0 16) && w181.S1.mem == [] && w181.S1.regions == [336]) = true := by
  decide +kernel

theorem w184_ok : (csOk w184.S0 && keeps w184.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w184.S0.reg .rsp == some (.ptr 0 16) && w184.S0.mem == [] && w184.S0.regions == [336] && csOk w184.S1 &&
    keeps w184.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w184.S1.reg .rdi == some (.load 0 16 8) &&
    w184.S1.reg .rsp == some (.ptr 0 8) && loadSym w184.S1.mem 0 8 8 == .retAddr &&
    writesWithin w184.S1 [(0, 8, 16)] && w184.S1.regions == [336]) = true := by
  decide +kernel

theorem w189_ok : (csOk w189.S0 && keeps w189.S0 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w189.S0.reg .rax == some (.load 0 48 8) && w189.S0.reg .rcx == some (.load 0 24 8) &&
    w189.S0.reg .rsp == some (.ptr 0 16) && loadSym w189.S0.mem 1 16 8 == .reg .r15 &&
    loadSym w189.S0.mem 1 8 8 == .reg .r13 && loadSym w189.S0.mem 1 0 8 == .load 0 24 8 &&
    writesWithin w189.S0 [(1, 0, 24)] && w189.S0.regions == [336, 24] && csOk w189.S1 &&
    keeps w189.S1 [.rdx, .rsi, .r8, .r9, .r10, .r11] && w189.S1.reg .rax == some (.load 0 48 8) &&
    w189.S1.reg .rcx == some (.load 0 24 8) && w189.S1.reg .rdi == some (.load 0 200 8) &&
    w189.S1.reg .rsp == some (.ptr 0 8) && loadSym w189.S1.mem 0 8 8 == .retAddr &&
    loadSym w189.S1.mem 1 16 8 == .reg .r15 && loadSym w189.S1.mem 1 8 8 == .reg .r13 &&
    loadSym w189.S1.mem 1 0 8 == .load 0 24 8 && writesWithin w189.S1 [(0, 8, 16), (1, 0, 24)] &&
    w189.S1.regions == [336, 24]) = true := by
  decide +kernel

theorem w199_ok : (csOk w199.S0 && keeps w199.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w199.S0.reg .rsp == some (.ptr 0 16) && w199.S0.mem == [] && w199.S0.regions == [336] && csOk w199.S1 &&
    keeps w199.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w199.S1.reg .rdi == some (.load 0 168 8) &&
    w199.S1.reg .rsp == some (.ptr 0 8) && loadSym w199.S1.mem 0 8 8 == .retAddr &&
    writesWithin w199.S1 [(0, 8, 16)] && w199.S1.regions == [336]) = true := by
  decide +kernel

theorem w204_ok : (keeps w204.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w204.S0.reg .rbx == some (.load 0 280 8) && w204.S0.reg .rbp == some (.load 0 320 8) &&
    w204.S0.reg .rsp == some (.ptr 0 336) && w204.S0.reg .r12 == some (.load 0 288 8) &&
    w204.S0.reg .r13 == some (.load 0 296 8) && w204.S0.reg .r14 == some (.load 0 304 8) &&
    w204.S0.reg .r15 == some (.load 0 312 8) && w204.S0.mem == [] && w204.S0.regions == [336]) = true := by
  decide +kernel

theorem w221_ok : (
    keeps w221.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w221.S0.reg .rbx == some (.bin .add .W64 (.lit 24) (.reg .rbx)) && w221.S0.reg .rsp == some (.ptr 0 16) &&
    w221.S0.mem == [] && w221.S0.regions == [336, 16] && csOk w221.S1 &&
    keeps w221.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && w221.S1.reg .rdi == some (.load 1 8 8) &&
    w221.S1.reg .rsp == some (.ptr 0 8) && loadSym w221.S1.mem 0 8 8 == .retAddr &&
    writesWithin w221.S1 [(0, 8, 16)] && w221.S1.regions == [336, 16]) = true := by
  decide +kernel

theorem w226_ok : (
    keeps w226.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w226.S0.reg .rbx == some (.bin .add .W64 (.lit 24) (.reg .rbx)) && w226.S0.reg .rsp == some (.ptr 0 16) &&
    w226.S0.mem == [] && w226.S0.regions == [336]) = true := by
  decide +kernel

/-- `w0`'s frame words: the pushes, the return address, the output, the columns' slice. -/
theorem w0_sy : X86.Cfg.symsAt w0.S0 0 336 [(280, .reg .rbx), (288, .reg .r12), (296, .reg .r13), (304, .reg .r14),
    (312, .reg .r15), (320, .reg .rbp), (328, .load 0 328 8), (48, .reg .rdi), (224, .reg .rcx), (232, .reg .r8)] =
    true := by
  decide +kernel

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

noncomputable def D60 : SState := (divState .W64 .rbx w28.S2).getD S28
noncomputable def D65 : SState := (divState .W32 .rbx w28.S1).getD S28

theorem w28_div : (w28.S2.getR (.low .rdx .W64) == some (.lit 0) && w28.S1.getR (.low .rdx .W32) == some (.lit 0) &&
    w28.S2.reg .rbx == some rowsS && w28.S1.reg .rbx == some rowsS &&
    (divState .W64 .rbx w28.S2).isSome && (divState .W32 .rbx w28.S1).isSome &&
    dOk D60 (.bin .udiv .W64 (.load 0 144 8) rowsS) &&
    dOk D65 (.bin .udiv .W32 (.un .trunc .W32 (.load 0 144 8)) rowsS)) = true := by
  decide +kernel

/-- From 61 (`jmp`) to 66. -/
def S61b : SState := (init [336] [(.rsp, .ptr 0 16)]).withAlign 0 4
sym_walk w61b := run code jumps [66] 61 S61b

theorem w61b_ok : (keeps w61b.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14,
    .r15] && w61b.S0.reg .rsp == some (.ptr 0 16) && w61b.S0.mem == [] && w61b.S0.regions == [336]) = true := by
  decide +kernel

/-- `blocks`, `8 blocks` at 32 bits, `24 blocks`. -/
def bkS : Sym := .ite (.cmp .ult .W64 (.reg .rax) (.lit 128)) (.reg .rax) (.lit 128)
def b8S : Sym := .un .trunc .W32 (.bin .mul .W64 bkS (.lit 8))

theorem w66_r14 : (w66.S0.reg .r14 == some (.bin .add .W64 b8S (.bin .mul .W64 b8S (.lit 2))) &&
    X86.Cfg.symsAt w66.S0 0 336 [(72, .reg .rax), (80, .reg .r15), (88, .reg .r14), (96, bkS)]) = true := by
  decide +kernel

end

end X86.Pilot.EqSumsWalks
