module

public import X86.Spec.Kit
public import X86.Sym.Div
public import X86.Code.F.Deferred_aggregate_deferred_claims
public import X86.Code.F.New_call_20
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s rows: the walks after the division

Walks `vI` from directive `I` (`walkgen`'s, cut at 403, 435, 444, 451 so each reaches one call): `rust_alloc` (378),
the closure and `dispatch` (403), the copy's checks (421), the copy (435), `free` (444), `from_elem` (451), to the
weights' loop (455).
-/

namespace X86.Pilot.ADRw

open X86.Sym X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def T378 : SState := init [1032] [(.rsp, .ptr 0 8)]
def T398 : SState := init [1032] [(.rsp, .ptr 0 8)]
def T403 : SState := init [1032] [(.rsp, .ptr 0 8)]
def T421 : SState := init [1032] [(.rsp, .ptr 0 8)]
def T435 : SState := ((init [1032, 16, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .rcx) 1 0).withAlias (.reg .rax) 2 0
def T444 : SState := init [1032] [(.rsp, .ptr 0 8)]
def T450 : SState := init [1032] [(.rsp, .ptr 0 8)]
def T451 : SState := init [1032] [(.rsp, .ptr 0 8)]
def T455 : SState := init [1032] [(.rsp, .ptr 0 8)]
sym_walk v378 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 306, 314, 326, 377, 403, 435, 444, 451, 472,
    514, 527, 574, 579, 584, 589, 594] 378 T378
sym_walk v398 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 306, 314, 326, 377, 403, 435, 444, 451, 472,
    514, 527, 574, 579, 584, 589, 594] 398 T398
sym_walk v403 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 306, 314, 326, 377, 403, 435, 444, 451, 472,
    514, 527, 574, 579, 584, 589, 594] 403 T403
sym_walk v421 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 306, 314, 326, 377, 403, 435, 444, 451, 472,
    514, 527, 574, 579, 584, 589, 594] 421 T421
sym_walk v435 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 306, 314, 326, 377, 403, 435, 444, 451, 472,
    514, 527, 574, 579, 584, 589, 594] 435 T435
sym_walk v444 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 306, 314, 326, 377, 403, 435, 444, 451, 472,
    514, 527, 574, 579, 584, 589, 594] 444 T444
sym_walk v450 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 306, 314, 326, 377, 403, 435, 444, 451, 472,
    514, 527, 574, 579, 584, 589, 594] 450 T450
sym_walk v451 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 306, 314, 326, 377, 403, 435, 444, 451, 472,
    514, 527, 574, 579, 584, 589, 594] 451 T451
sym_walk v455 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 306, 314, 326, 377, 403, 435, 444, 451, 472,
    514, 527, 574, 579, 584, 589, 594] 455 T455
theorem v378_ok : (keeps v378.S0 [.rcx, .rdx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    v378.S0.reg .rax == some (.lit 576460752303423487) && v378.S0.reg .rbx == some (.reg .rdi) &&
    v378.S0.reg .rsi == some (.lit 8) && v378.S0.reg .rdi == some (.bin .shl .W64 (.reg .rax) (.lit 4)) &&
    v378.S0.reg .rsp == some (.ptr 0 0) && v378.S0.reg .r13 == some (.bin .shl .W64 (.reg .rax) (.lit 4)) &&
    v378.S0.reg .r14 == some (.reg .rax) && loadSym v378.S0.mem 0 0 8 == .retAddr &&
    writesWithin v378.S0 [(0, 0, 8)] && v378.S0.regions == [1032] &&
    keeps v378.S1 [.rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    v378.S1.reg .rax == some (.lit 576460752303423487) && v378.S1.reg .rbx == some (.lit 8) &&
    v378.S1.reg .rsp == some (.ptr 0 8) && v378.S1.reg .r13 == some (.bin .shl .W64 (.reg .rax) (.lit 4)) &&
    v378.S1.reg .r14 == some (.reg .rax) && loadSym v378.S1.mem 0 8 8 == .lit 0 &&
    writesWithin v378.S1 [(0, 8, 16)] && v378.S1.regions == [1032] &&
    keeps v378.S2 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    v378.S2.reg .rax == some (.lit 576460752303423487) && v378.S2.reg .rsp == some (.ptr 0 8) &&
    v378.S2.reg .r14 == some (.reg .rax) && v378.S2.mem == [] && v378.S2.regions == [1032]) = true := by
  decide +kernel

theorem v398_ok : (keeps v398.S0 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    v398.S0.reg .rbx == some (.reg .rax) && v398.S0.reg .rdi == some (.reg .rbx) &&
    v398.S0.reg .rsp == some (.ptr 0 8) && loadSym v398.S0.mem 0 8 8 == .reg .r14 &&
    writesWithin v398.S0 [(0, 8, 16)] && v398.S0.regions == [1032]) = true := by
  decide +kernel

theorem v403_ok : (keeps v403.S0 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] &&
    v403.S0.reg .rax == some (.ptr 0 192) && v403.S0.reg .rcx == some (.reg .r12) &&
    v403.S0.reg .rdx == some (.ptr 0 264) &&
    v403.S0.reg .rsi == some (.un .trunc .W32 (.label X86.Code.F.New_call_20.sym)) &&
    v403.S0.reg .rdi == some (.reg .r14) && v403.S0.reg .rsp == some (.ptr 0 0) &&
    v403.S0.reg .r12 == some (.bin .shl .W64 (.reg .rbp) (.lit 4)) && loadSym v403.S0.mem 0 0 8 == .retAddr &&
    loadSym v403.S0.mem 0 296 8 == .reg .rbx && loadSym v403.S0.mem 0 288 8 == .ptr 0 192 &&
    loadSym v403.S0.mem 0 280 8 == .ptr 0 88 && loadSym v403.S0.mem 0 272 8 == .reg .r12 &&
    loadSym v403.S0.mem 0 264 8 == .bin .add .W64 (.load 0 176 8) (.bin .mul .W64 (.reg .r15) (.lit 8)) &&
    loadSym v403.S0.mem 0 40 8 == .reg .rdi && writesWithin v403.S0 [(0, 0, 8), (0, 40, 48), (0, 264, 304)] &&
    v403.S0.regions == [1032]) = true := by
  decide +kernel

theorem v421_ok : (csOk v421.S0 && keeps v421.S0 [.rax, .rcx, .rdx, .rdi, .r8, .r9, .r10, .r11] &&
    v421.S0.reg .rsi == some (.load 0 152 8) && v421.S0.reg .rsp == some (.ptr 0 8) && v421.S0.mem == [] &&
    v421.S0.regions == [1032] && csOk v421.S1 && keeps v421.S1 [.rcx, .rdx, .rdi, .r8, .r9, .r10, .r11] &&
    v421.S1.reg .rax == some (.bin .add .W64 (.reg .rbp) (.bin .mul .W64 (.reg .rbp) (.lit 2))) &&
    v421.S1.reg .rsi == some (.load 0 152 8) && v421.S1.reg .rsp == some (.ptr 0 8) && v421.S1.mem == [] &&
    v421.S1.regions == [1032] && keeps v421.S2 [.rbx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r14, .r15] &&
    v421.S2.reg .rax == some (.bin .add .W64 (.load 0 144 8) (.bin .shl .W64 (.bin .add .W64 (.reg .rbp) (.bin .mul .W64
      (.reg .rbp) (.lit 2))) (.lit 4))) && v421.S2.reg .rcx == some (.reg .rbx) &&
    v421.S2.reg .rsi == some (.load 0 152 8) && v421.S2.reg .rsp == some (.ptr 0 8) &&
    v421.S2.reg .r12 == some (.bin .add .W64 (.load 0 144 8) (.bin .shl .W64 (.reg .r12) (.lit 4))) &&
    v421.S2.reg .r13 == some (.bin .add .W64 (.reg .rbx) (.reg .r13)) && v421.S2.mem == [] &&
    v421.S2.regions == [1032]) = true := by
  decide +kernel

theorem v435_ok : (csOk v435.S0 && keeps v435.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    v435.S0.reg .rsp == some (.ptr 0 8) && v435.S0.mem == [] && v435.S0.regions == [1032, 16, 16] && csOk v435.S1 &&
    keeps v435.S1 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    v435.S1.reg .rax == some (.bin .add .W64 (.lit 16) (.reg .rax)) &&
    v435.S1.reg .rcx == some (.bin .add .W64 (.lit 16) (.reg .rcx)) && v435.S1.reg .rsp == some (.ptr 0 8) &&
    loadSym v435.S1.mem 2 8 8 == .load 1 8 8 && loadSym v435.S1.mem 2 0 8 == .load 1 0 8 &&
    writesWithin v435.S1 [(2, 0, 16)] && v435.S1.regions == [1032, 16, 16]) = true := by
  decide +kernel

theorem v444_ok : (csOk v444.S0 && keeps v444.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    v444.S0.reg .rsp == some (.ptr 0 8) && v444.S0.mem == [] && v444.S0.regions == [1032] &&
    keeps v444.S1 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    v444.S1.reg .rbx == some (.reg .rsi) && v444.S1.reg .rdi == some (.reg .rbx) &&
    v444.S1.reg .rsp == some (.ptr 0 0) && loadSym v444.S1.mem 0 0 8 == .retAddr &&
    writesWithin v444.S1 [(0, 0, 8)] && v444.S1.regions == [1032]) = true := by
  decide +kernel

theorem v450_ok : (csOk v450.S0 && keeps v450.S0 [.rax, .rcx, .rdx, .rdi, .r8, .r9, .r10, .r11] &&
    v450.S0.reg .rsi == some (.reg .rbx) && v450.S0.reg .rsp == some (.ptr 0 8) && v450.S0.mem == [] &&
    v450.S0.regions == [1032]) = true := by
  decide +kernel

theorem v451_ok : (csOk v451.S0 && keeps v451.S0 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] &&
    v451.S0.reg .rdi == some (.ptr 0 88) && v451.S0.reg .rsp == some (.ptr 0 0) &&
    loadSym v451.S0.mem 0 0 8 == .retAddr && loadSym v451.S0.mem 0 32 8 == .reg .rsi &&
    writesWithin v451.S0 [(0, 0, 8), (0, 32, 40)] && v451.S0.regions == [1032]) = true := by
  decide +kernel

/-- `min(claims, low weights)`, and 40 times it. -/
def mnS : Sym := .ite (.cmp .ult .W64 (.load 0 1016 8) (.load 0 128 8)) (.load 0 1016 8) (.load 0 128 8)
def r13S : Sym := .bin .add .W64 (.bin .shl .W64 mnS (.lit 3)) (.bin .mul .W64 (.bin .shl .W64 mnS (.lit 3)) (.lit 4))

theorem v455_ok : (keeps v455.S0 [.rbx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    v455.S0.reg .rax == some (.load 0 168 8) && v455.S0.reg .rcx == some (.load 0 32 8) &&
    v455.S0.reg .rbp == some (.load 0 1024 8) && v455.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym v455.S0.mem 0 24 8 == .load 0 120 8 && writesWithin v455.S0 [(0, 24, 32)] && v455.S0.regions == [1032] &&
    keeps v455.S1 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    v455.S1.reg .rax == some (.bin .add .W64 (.lit 18446744073709551606) (.load 0 168 8)) &&
    v455.S1.reg .rbx == some (.ptr 0 496) && v455.S1.reg .rcx == some (.load 0 32 8) &&
    v455.S1.reg .rbp == some (.load 0 1024 8) && v455.S1.reg .rsp == some (.ptr 0 8) &&
    v455.S1.reg .r12 == some (.ptr 0 136) && v455.S1.reg .r13 == some (.ptr 0 88) &&
    v455.S1.reg .r14 == some (.ptr 0 240) && v455.S1.reg .r15 == some (.ptr 0 64) &&
    loadSym v455.S1.mem 0 24 8 == .load 0 120 8 && writesWithin v455.S1 [(0, 24, 32)] && v455.S1.regions == [1032] &&
    keeps v455.S2 [.rbx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r14, .r15] &&
    v455.S2.reg .rax == some (.load 0 120 8) && v455.S2.reg .rcx == some (.load 0 104 8) &&
    v455.S2.reg .rbp == some (.lit 0) && v455.S2.reg .rsp == some (.ptr 0 8) &&
    v455.S2.reg .r12 == some (.bin .add .W64 (.load 0 120 8) (.lit 8)) && v455.S2.reg .r13 == some r13S &&
    loadSym v455.S2.mem 0 16 8 == .load 0 104 8 && loadSym v455.S2.mem 0 8 8 == .load 0 96 8 &&
    loadSym v455.S2.mem 0 24 8 == .load 0 120 8 && writesWithin v455.S2 [(0, 8, 32)] &&
    v455.S2.regions == [1032]) = true := by
  decide +kernel

/-- From 360 to the division: the slice's mask and start. -/
def T360 : SState := init [1032] [(.r13, .ptr 0 112), (.r14, .ptr 0 264), (.rsp, .ptr 0 8)]
sym_walk v360 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 306, 314, 326, 377, 403, 435, 444, 451, 472,
    514, 527, 574, 579, 584, 589, 594] 360 T360

def a360 : Sym := .bin .and .W64 (.reg .r12) (.lit 1152921504606715904)
def s360 : Sym := .bin .add .W64 (.bin .shl .W64 (.reg .rbp) (.lit 10))
  (.bin .mul .W64 (.bin .shl .W64 (.reg .rbp) (.lit 10)) (.lit 2))

theorem v360_ok : (keeps v360.S2 [.rbx, .rsi, .rbp, .r8, .r9, .r10, .r11] &&
    v360.S2.reg .rax == some (.bin .sub .W64 a360 s360) && v360.S2.reg .r12 == some (.bin .sub .W64 a360 s360) &&
    v360.S2.reg .rcx == some (.load 0 232 8) && v360.S2.reg .rdx == some (.lit 0) &&
    v360.S2.reg .rdi == some (.load 0 224 8) && v360.S2.reg .rsp == some (.ptr 0 8) &&
    v360.S2.reg .r13 == some (.ptr 0 112) && v360.S2.reg .r14 == some (.ptr 0 264) && v360.S2.reg .r15 == some s360 &&
    loadSym v360.S2.mem 0 88 8 == .load 0 232 8 && loadSym v360.S2.mem 0 200 8 == .load 0 232 8 &&
    loadSym v360.S2.mem 0 192 8 == .load 0 224 8 && writesWithin v360.S2 [(0, 88, 96), (0, 192, 208)] &&
    v360.S2.regions == [1032]) = true := by
  decide +kernel

/-- At the division (377): `rows.len() / low_eq.len()`. -/
def T377 : SState := init [1032] [(.rsp, .ptr 0 8)]
noncomputable def D377 : SState := (divState .W64 .rcx T377).getD T377

theorem v377_div : ((divState .W64 .rcx T377).isSome &&
    keeps D377 [.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    D377.reg .rax == some (.bin .udiv .W64 (.reg .rax) (.reg .rcx)) && D377.reg .rsp == some (.ptr 0 8) &&
    D377.mem == [] && D377.regions == [1032]) = true := by
  decide +kernel

end

end X86.Pilot.ADRw
