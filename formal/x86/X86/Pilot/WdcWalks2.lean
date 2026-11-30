module

public import X86.Pilot.WdcWalks
public meta import X86.Code.F.Whir_derive_config_72b21fcd
public meta import X86.Sym
public meta import X86.Pilot.WdcWalks

/-!
# `derive_config`'s loop walks, decided
-/

namespace X86.Pilot.WdcWalks2

open X86.Sym X86.Cfg X86.Code.F.Whir_derive_config_72b21fcd X86.Pilot.WdcWalks

@[expose] public section

sym_walk wH2 := run code jumps cuts 68 SH
sym_walk wG2 := run code jumps cuts 82 SG
sym_walk wP2 := run code jumps cuts 84 SP
sym_walk wF12 := run code jumps cuts 137 SF
sym_walk wF22 := run code jumps cuts 142 SF

theorem wG_ok : (wG2.S0.reg .rbp == some (.load 0 48 8) && wG2.S0.reg .r12 == some (.load 0 56 8) &&
    wG2.S0.reg .rsp == some (.ptr 0 16) && keeps wG2.S0 [.rbx, .r13, .r14, .r15] && writesWithin wG2.S0 [] &&
    wG2.S0.regions == [208]) = true := by
  decide +kernel

/-- The rate pushed at the head: `rates[len - 1] + folds[len - 1] - 3` (`- 1` after the first turn). -/
def rbxS : Sym := .bin .add .W64 (.load 2 0 8) (.bin .add .W64 (.load 1 0 8) (.bin .or .W64 (.un .neg .W32
  (.bin .merge .W8 (.lit 0) (.ite (.not (.cmp .eq .W64 (.reg .rax) (.lit 2))) (.lit 1) (.lit 0))))
  (.lit 18446744073709551613)))

/-- `r - 1`. -/
def decS (r : Reg64) : Sym := .bin .add .W64 (.reg r) (.lit 18446744073709551615)

theorem wH_ok : (wH2.S0.reg .rbx == some rbxS && wH2.S1.reg .rbx == some rbxS && wH2.S0.reg .r13 == some (.reg .rax) &&
    wH2.S1.reg .r13 == some (.reg .rax) && wH2.S0.reg .r14 == some (decS .rax) && wH2.S1.reg .r14 == some (decS .rax) &&
    wH2.S0.reg .rsp == some (.ptr 0 16) && wH2.S1.reg .rsp == some (.ptr 0 8) && wH2.S1.reg .rdi == some (.ptr 0 48) &&
    keeps wH2.S0 [.rbp, .r12, .r15] && keeps wH2.S1 [.rbp, .r12, .r15] && writesWithin wH2.S0 [] &&
    writesWithin wH2.S1 [(0, 8, 16)] && loadSym wH2.S1.mem 0 8 8 == .retAddr && wH2.S0.regions == [208, 8, 8] &&
    wH2.S1.regions == [208, 8, 8]) = true := by
  decide +kernel

/-- The registers a turn keeps. -/
def kpP : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

theorem wP_ok : (wP2.S0.reg .rsp == some (.ptr 0 16) && wP2.S1.reg .rsp == some (.ptr 0 8) &&
    wP2.S1.reg .rdi == some (.ptr 0 16) && keeps wP2.S0 kpP && keeps wP2.S1 kpP &&
    symsAt wP2.S0 0 208 [(64, .reg .r13)] &&
    symsAt wP2.S1 0 208 [(64, .reg .r13)] && loadSym wP2.S0.mem 1 0 8 == .reg .rbx &&
    loadSym wP2.S1.mem 1 0 8 == .reg .rbx && writesWithin wP2.S0 [(0, 64, 72), (1, 0, 8)] &&
    writesWithin wP2.S1 [(0, 8, 16), (0, 64, 72), (1, 0, 8)] && loadSym wP2.S1.mem 0 8 8 == .retAddr &&
    wP2.S0.regions == [208, 8] && wP2.S1.regions == [208, 8]) = true := by
  decide +kernel

/-- The pops of the exit. -/
def popsE : List (Reg64 × Nat) := [(.rbx, 152), (.rbp, 192), (.r12, 160), (.r13, 168), (.r14, 176), (.r15, 184)]

theorem wF_ok : (wF12.S1.reg .rdi == some (.reg .r15) && wF12.S1.reg .rsp == some (.ptr 0 8) && keeps wF12.S1 kpP &&
    loadSym wF12.S1.mem 0 8 8 == .retAddr && writesWithin wF12.S1 [(0, 8, 16)] && wF12.S1.regions == [208] &&
    popsOk wF22.S0 0 popsE && wF22.S0.reg .rsp == some (.ptr 0 208) && writesWithin wF22.S0 [] &&
    wF22.S0.regions == [208]) = true := by
  decide +kernel

end

end X86.Pilot.WdcWalks2
