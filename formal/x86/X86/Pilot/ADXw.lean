module

public import X86.Spec.Kit
public import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s exit: the walks from the result's stores

Walks `xI` from directive `I` (`walkgen`'s, cut also at 569 so the stores reach no call): the result's stores (558),
the five frees' tests and calls (569, 574, 579, 584, 589), the returns from `free` (573, 578, 583, 588, 593), the
return (594).
-/

namespace X86.Pilot.ADXw

open X86.Sym X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def X558 : SState := (init [1032, 64] [(.rbx, .ptr 0 192), (.rsp, .ptr 0 8)]).withAlias (.load 0 160 8) 1 0
def X569 : SState := init [1032] [(.rsp, .ptr 0 8)]
def X573 : SState := init [1032] [(.rsp, .ptr 0 8)]
def X574 : SState := init [1032] [(.rsp, .ptr 0 8)]
def X578 : SState := init [1032] [(.rsp, .ptr 0 8)]
def X579 : SState := init [1032] [(.rsp, .ptr 0 8)]
def X583 : SState := init [1032] [(.rsp, .ptr 0 8)]
def X584 : SState := init [1032] [(.rsp, .ptr 0 8)]
def X588 : SState := init [1032] [(.rsp, .ptr 0 8)]
def X589 : SState := (init [1032, 16] [(.rsp, .ptr 0 8)]).withAlias (.reg .rbp) 1 0
def X593 : SState := init [1032] [(.rsp, .ptr 0 8)]
def X594 : SState := init [1032] [(.rsp, .ptr 0 8)]
sym_walk x558 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 306, 314, 326, 377, 403, 435, 444, 451, 472,
    514, 527, 569, 574, 579, 584, 589, 594] 558 X558
sym_walk x569 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 306, 314, 326, 377, 403, 435, 444, 451, 472,
    514, 527, 569, 574, 579, 584, 589, 594] 569 X569
sym_walk x573 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 306, 314, 326, 377, 403, 435, 444, 451, 472,
    514, 527, 569, 574, 579, 584, 589, 594] 573 X573
sym_walk x574 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 306, 314, 326, 377, 403, 435, 444, 451, 472,
    514, 527, 569, 574, 579, 584, 589, 594] 574 X574
sym_walk x578 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 306, 314, 326, 377, 403, 435, 444, 451, 472,
    514, 527, 569, 574, 579, 584, 589, 594] 578 X578
sym_walk x579 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 306, 314, 326, 377, 403, 435, 444, 451, 472,
    514, 527, 569, 574, 579, 584, 589, 594] 579 X579
sym_walk x583 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 306, 314, 326, 377, 403, 435, 444, 451, 472,
    514, 527, 569, 574, 579, 584, 589, 594] 583 X583
sym_walk x584 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 306, 314, 326, 377, 403, 435, 444, 451, 472,
    514, 527, 569, 574, 579, 584, 589, 594] 584 X584
sym_walk x588 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 306, 314, 326, 377, 403, 435, 444, 451, 472,
    514, 527, 569, 574, 579, 584, 589, 594] 588 X588
sym_walk x589 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 306, 314, 326, 377, 403, 435, 444, 451, 472,
    514, 527, 569, 574, 579, 584, 589, 594] 589 X589
sym_walk x593 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 306, 314, 326, 377, 403, 435, 444, 451, 472,
    514, 527, 569, 574, 579, 584, 589, 594] 593 X593
sym_walk x594 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 306, 314, 326, 377, 403, 435, 444, 451, 472,
    514, 527, 569, 574, 579, 584, 589, 594] 594 X594

theorem x558_ok : (keeps x558.S0 [.rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    x558.S0.reg .rax == some (.load 0 208 8) && x558.S0.reg .rbx == some (.ptr 0 192) &&
    x558.S0.reg .rcx == some (.load 0 160 8) && x558.S0.reg .rsp == some (.ptr 0 8) &&
    loadSym x558.S0.mem 1 56 8 == .reg .r12 && loadSym x558.S0.mem 1 48 8 == .reg .r15 &&
    loadSym x558.S0.mem 1 8 8 == .load 0 200 8 && loadSym x558.S0.mem 1 0 8 == .load 0 192 8 &&
    loadSym x558.S0.mem 1 16 8 == .load 0 208 8 && loadSym x558.S0.mem 1 32 8 == .load 0 72 8 &&
    loadSym x558.S0.mem 1 24 8 == .load 0 64 8 && loadSym x558.S0.mem 1 40 8 == .load 0 80 8 &&
    writesWithin x558.S0 [(1, 0, 64)] && x558.S0.regions == [1032, 64]) = true := by
  decide +kernel

theorem x569_ok : (
    keeps x569.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    x569.S0.reg .rsp == some (.ptr 0 8) && x569.S0.mem == [] &&
    x569.S0.regions == [1032] &&
    keeps x569.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    x569.S1.reg .rdi == some (.load 0 96 8) &&
    x569.S1.reg .rsp == some (.ptr 0 0) && loadSym x569.S1.mem 0 0 8 == .retAddr &&
    writesWithin x569.S1 [(0, 0, 8)] && x569.S1.regions == [1032]) = true := by
  decide +kernel

theorem x573_ok : (
    keeps x573.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    x573.S0.reg .rsp == some (.ptr 0 8) && x573.S0.mem == [] &&
    x573.S0.regions == [1032]) = true := by
  decide +kernel

theorem x574_ok : (
    keeps x574.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    x574.S0.reg .rsp == some (.ptr 0 8) && x574.S0.mem == [] &&
    x574.S0.regions == [1032] &&
    keeps x574.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    x574.S1.reg .rdi == some (.load 0 40 8) &&
    x574.S1.reg .rsp == some (.ptr 0 0) && loadSym x574.S1.mem 0 0 8 == .retAddr &&
    writesWithin x574.S1 [(0, 0, 8)] && x574.S1.regions == [1032]) = true := by
  decide +kernel

theorem x578_ok : (
    keeps x578.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    x578.S0.reg .rsp == some (.ptr 0 8) && x578.S0.mem == [] &&
    x578.S0.regions == [1032]) = true := by
  decide +kernel

theorem x579_ok : (
    keeps x579.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    x579.S0.reg .rsp == some (.ptr 0 8) && x579.S0.mem == [] &&
    x579.S0.regions == [1032] &&
    keeps x579.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    x579.S1.reg .rdi == some (.reg .r14) &&
    x579.S1.reg .rsp == some (.ptr 0 0) && loadSym x579.S1.mem 0 0 8 == .retAddr &&
    writesWithin x579.S1 [(0, 0, 8)] && x579.S1.regions == [1032]) = true := by
  decide +kernel

theorem x583_ok : (
    keeps x583.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    x583.S0.reg .rsp == some (.ptr 0 8) && x583.S0.mem == [] &&
    x583.S0.regions == [1032]) = true := by
  decide +kernel

theorem x584_ok : (
    keeps x584.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    x584.S0.reg .rsp == some (.ptr 0 8) && x584.S0.mem == [] &&
    x584.S0.regions == [1032] &&
    keeps x584.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    x584.S1.reg .rdi == some (.load 0 24 8) &&
    x584.S1.reg .rsp == some (.ptr 0 0) && loadSym x584.S1.mem 0 0 8 == .retAddr &&
    writesWithin x584.S1 [(0, 0, 8)] && x584.S1.regions == [1032]) = true := by
  decide +kernel

theorem x588_ok : (
    keeps x588.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    x588.S0.reg .rsp == some (.ptr 0 8) && x588.S0.mem == [] &&
    x588.S0.regions == [1032]) = true := by
  decide +kernel

theorem x589_ok : (
    keeps x589.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    x589.S0.reg .rsp == some (.ptr 0 8) && x589.S0.mem == [] &&
    x589.S0.regions == [1032, 16] &&
    keeps x589.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    x589.S1.reg .rdi == some (.load 1 8 8) &&
    x589.S1.reg .rsp == some (.ptr 0 0) && loadSym x589.S1.mem 0 0 8 == .retAddr &&
    writesWithin x589.S1 [(0, 0, 8)] && x589.S1.regions == [1032, 16]) = true := by
  decide +kernel

theorem x593_ok : (
    keeps x593.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    x593.S0.reg .rsp == some (.ptr 0 8) && x593.S0.mem == [] &&
    x593.S0.regions == [1032]) = true := by
  decide +kernel

theorem x594_ok : (keeps x594.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    x594.S0.reg .rbx == some (.load 0 960 8) && x594.S0.reg .rbp == some (.load 0 1000 8) &&
    x594.S0.reg .rsp == some (.ptr 0 1016) && x594.S0.reg .r12 == some (.load 0 968 8) &&
    x594.S0.reg .r13 == some (.load 0 976 8) && x594.S0.reg .r14 == some (.load 0 984 8) &&
    x594.S0.reg .r15 == some (.load 0 992 8) && x594.S0.mem == [] && x594.S0.regions == [1032]) = true := by
  decide +kernel

end

end X86.Pilot.ADXw
