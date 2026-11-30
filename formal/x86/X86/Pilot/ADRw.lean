module

public import X86.Spec.Kit
public import X86.Sym.Div
public import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public import X86.Code.F.New_call_69122d05
public meta import X86.Code.F.Deferred_aggregate_deferred_claims_4926358f
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s rows: the walks after the division

Walks `vI` from directive `I` (`walkgen`'s, cut at 403, 435, 444, 451 so each reaches one call): `rust_alloc` (378),
the closure and `dispatch` (403), the copy's checks (421), the copy (435), `free` (444), `from_elem` (451), to the
weights' loop (455).
-/

namespace X86.Pilot.ADRw

open X86.Sym X86.Code.F.Deferred_aggregate_deferred_claims_4926358f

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
/-- `min(claims, low weights)`, and 40 times it. -/
def mnS : Sym := .ite (.cmp .ult .W64 (.load 0 1016 8) (.load 0 128 8)) (.load 0 1016 8) (.load 0 128 8)
def r13S : Sym := .bin .add .W64 (.bin .shl .W64 mnS (.lit 3)) (.bin .mul .W64 (.bin .shl .W64 mnS (.lit 3)) (.lit 4))

/-- From 360 to the division: the slice's mask and start. -/
def T360 : SState := init [1032] [(.r13, .ptr 0 112), (.r14, .ptr 0 264), (.rsp, .ptr 0 8)]
sym_walk v360 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 306, 314, 326, 377, 403, 435, 444, 451, 472,
    514, 527, 574, 579, 584, 589, 594] 360 T360

def a360 : Sym := .bin .and .W64 (.reg .r12) (.lit 1152921504606715904)
def s360 : Sym := .bin .add .W64 (.bin .shl .W64 (.reg .rbp) (.lit 10))
  (.bin .mul .W64 (.bin .shl .W64 (.reg .rbp) (.lit 10)) (.lit 2))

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
