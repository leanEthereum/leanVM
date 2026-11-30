module

public import X86.Pilot.WdcWalks2
public meta import X86.Code.F.Whir_derive_config_72b21fcd
public meta import X86.Sym
public meta import X86.Pilot.WdcWalks

/-!
# `derive_config`'s exit walks, recut at the error path (129) and between its frees (137)
-/

namespace X86.Pilot.WdcWalks3

open X86.Sym X86.Cfg X86.Code.F.Whir_derive_config_72b21fcd X86.Pilot.WdcWalks X86.Pilot.WdcWalks2

@[expose] public section

/-- The cuts with the error path's. -/
def cutsQ : List Nat := [36, 68, 84, 91, 129, 137]

/-- The error path (129): `out` (region 1). -/
def SR : SState := ((init [208, 64] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.load 0 40 8) 1 0

sym_walk wQ3 := run code jumps cutsQ 91 SQ
sym_walk wR := run code jumps cutsQ 129 SR

/-- The registers the folds' push keeps. -/
def kpQ : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14]

/-- The success copy into `out`. -/
def outS : List (Nat × Sym) := [(0, .load 0 48 8), (8, .load 0 56 8), (16, .load 0 64 8), (24, .load 0 16 8),
  (32, .load 0 24 8), (40, .reg .r13), (48, .load 0 72 8), (56, .load 0 80 8)]

theorem wQ3_ok : (wQ3.S0.reg .rax == some (.bin .add .W64 (.reg .r13) (.lit 1)) &&
    wQ3.S0.reg .r15 == some (.load 0 24 8) && wQ3.S0.reg .rsp == some (.ptr 0 16) && keeps wQ3.S0 kpQ &&
    symsAt wQ3.S0 0 208 [(32, .reg .r13)] && loadSym wQ3.S0.mem 1 0 8 == .lit 4 &&
    writesWithin wQ3.S0 [(0, 32, 40), (1, 0, 8)] && wQ3.S0.regions == [208, 8, 64] &&
    wQ3.S1.reg .r15 == some (.load 0 24 8) && wQ3.S1.reg .rsp == some (.ptr 0 16) &&
    symsAt wQ3.S1 0 208 [(32, .reg .r13)] && loadSym wQ3.S1.mem 1 0 8 == .lit 4 &&
    writesWithin wQ3.S1 [(0, 32, 40), (1, 0, 8)] && wQ3.S1.regions == [208, 8, 64] &&
    popsOk wQ3.S2 0 popsE && wQ3.S2.reg .rsp == some (.ptr 0 208) && symsAt wQ3.S2 2 64 outS &&
    symsAt wQ3.S2 0 208 [(32, .reg .r13)] && loadSym wQ3.S2.mem 1 0 8 == .lit 4 &&
    writesWithin wQ3.S2 [(0, 32, 40), (0, 96, 144), (1, 0, 8), (2, 0, 64)] && wQ3.S2.regions == [208, 8, 64]) =
    true := by
  decide +kernel

theorem wR_ok : (wR.S1.reg .rdi == some (.load 0 56 8) && wR.S1.reg .rsp == some (.ptr 0 8) && keeps wR.S1 kpP &&
    loadSym wR.S1.mem 1 0 8 == .lit 18446744073709551615 && loadSym wR.S1.mem 1 8 8 == .lit 17 &&
    loadSym wR.S1.mem 0 8 8 == .retAddr && writesWithin wR.S1 [(0, 8, 16), (1, 0, 16)] &&
    wR.S1.regions == [208, 64]) = true := by
  decide +kernel

end

end X86.Pilot.WdcWalks3
