module

public import X86.Spec.Kit
public import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Code.F.Deferred_aggregate_deferred_claims
public meta import X86.Sym

/-!
# `aggregate_deferred_claims`'s low weights: walks cut at 306 and 314

`ADWalks`' walks from 274 and 302 reach two calls each (`eq_table_serial` or `free` of `powers`; `free` of the table or
of `powers`); these stop at 306 and 314 instead, so each reaches at most one call. Drafted by `walkgen` with the extra
cuts.
-/

namespace X86.Pilot.ADLowW

open X86.Sym X86.Code.F.Deferred_aggregate_deferred_claims

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `wl274` from directive 274, `.LDeferred_aggregate_deferred_claims_18:`; regions 1 at `.bin .add .W64
(.load 0 48 8) (.reg .r13)`, 2 at `.reg .r15`. -/
def S274 : SState := ((init [1032, 24, 16] [(.rsp, .ptr 0 8)]).withAlias (.bin .add .W64 (.load 0 48 8) (.reg .r13)) 1
    0).withAlias (.reg .r15) 2 0
/-- Walk `wl302` from directive 302, `cmpq $0, 256(%rsp)`. -/
def S302 : SState := init [1032] [(.rsp, .ptr 0 8)]
/-- Walk `wl306` from directive 306, `.LDeferred_aggregate_deferred_claims_24:`. -/
def S306 : SState := init [1032] [(.rsp, .ptr 0 8)]
/-- Walk `wl314` from directive 314, `.LDeferred_aggregate_deferred_claims_25:`. -/
def S314 : SState := init [1032] [(.rsp, .ptr 0 8)]

sym_walk wl274 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 306, 314, 326, 377, 435, 472, 514, 527] 274
    S274
sym_walk wl302 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 306, 314, 326, 377, 435, 472, 514, 527] 302
    S302
sym_walk wl306 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 306, 314, 326, 377, 435, 472, 514, 527] 306
    S306
sym_walk wl314 := run code jumps [56, 77, 110, 118, 145, 158, 187, 274, 306, 314, 326, 377, 435, 472, 514, 527] 314
    S314

theorem wl274_ok : (csOk wl274.S0 && keeps wl274.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    wl274.S0.reg .rsp == some (.ptr 0 8) && wl274.S0.mem == [] && wl274.S0.regions == [1032, 24, 16] && csOk wl274.S1 &&
    keeps wl274.S1 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && wl274.S1.reg .rax == some (.load 0 48 8) &&
    wl274.S1.reg .rsp == some (.ptr 0 8) && wl274.S1.mem == [] && wl274.S1.regions == [1032, 24, 16] &&
    keeps wl274.S2 [.rcx, .rbp, .r8, .r9, .r10, .r11, .r13, .r14, .r15] && wl274.S2.reg .rax == some (.load 0 48 8) &&
    wl274.S2.reg .rbx == some (.load 2 0 8) && wl274.S2.reg .rdx == some (.lit 10) &&
    wl274.S2.reg .rsi == some (.load 1 8 8) && wl274.S2.reg .rdi == some (.ptr 0 264) &&
    wl274.S2.reg .rsp == some (.ptr 0 0) && wl274.S2.reg .r12 == some (.load 2 8 8) &&
    loadSym wl274.S2.mem 0 0 8 == .retAddr && writesWithin wl274.S2 [(0, 0, 8)] &&
    wl274.S2.regions == [1032, 24, 16]) = true := by
  decide +kernel

theorem wl302_ok : (csOk wl302.S0 && keeps wl302.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    wl302.S0.reg .rsp == some (.ptr 0 8) && wl302.S0.mem == [] && wl302.S0.regions == [1032] && csOk wl302.S1 &&
    keeps wl302.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && wl302.S1.reg .rdi == some (.reg .rbx) &&
    wl302.S1.reg .rsp == some (.ptr 0 0) && loadSym wl302.S1.mem 0 0 8 == .retAddr &&
    writesWithin wl302.S1 [(0, 0, 8)] && wl302.S1.regions == [1032]) = true := by
  decide +kernel

theorem wl306_ok : (keeps wl306.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12] &&
    wl306.S0.reg .rbp == some (.bin .add .W64 (.lit 1024) (.reg .rbp)) && wl306.S0.reg .rsp == some (.ptr 0 8) &&
    wl306.S0.reg .r13 == some (.bin .add .W64 (.lit 40) (.reg .r13)) &&
    wl306.S0.reg .r14 == some (.bin .add .W64 (.lit 18446744073709551600) (.reg .r14)) &&
    wl306.S0.reg .r15 == some (.bin .add .W64 (.lit 16) (.reg .r15)) &&
    loadSym wl306.S0.mem 0 16 8 == .bin .add .W64 (.lit 16384) (.load 0 16 8) && writesWithin wl306.S0 [(0, 16, 24)] &&
    wl306.S0.regions == [1032]) = true := by
  decide +kernel

theorem wl314_ok : (keeps wl314.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    wl314.S0.reg .rbx == some (.ptr 0 496) && wl314.S0.reg .rbp == some (.load 0 1024 8) &&
    wl314.S0.reg .rsp == some (.ptr 0 8) && wl314.S0.reg .r12 == some (.ptr 0 64) &&
    wl314.S0.reg .r13 == some (.ptr 0 112) && wl314.S0.reg .r14 == some (.ptr 0 240) &&
    wl314.S0.reg .r15 == some (.lit 10) && wl314.S0.mem == [] && wl314.S0.regions == [1032] && csOk wl314.S1 &&
    keeps wl314.S1 [.rax, .rcx, .rdx, .rsi, .r8, .r9, .r10, .r11] && wl314.S1.reg .rdi == some (.load 0 56 8) &&
    wl314.S1.reg .rsp == some (.ptr 0 0) && loadSym wl314.S1.mem 0 0 8 == .retAddr &&
    writesWithin wl314.S1 [(0, 0, 8)] && wl314.S1.regions == [1032]) = true := by
  decide +kernel

end

end X86.Pilot.ADLowW
