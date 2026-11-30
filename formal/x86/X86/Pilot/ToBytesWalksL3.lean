module

public import X86.Pilot.ToBytesWalksA
public meta import X86.Pilot.ToBytesWalksA
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `write_phase`'s walks: the dedup's scan
-/

namespace X86.Pilot.ToBytesWalksA

open X86.Sym X86.Code.F.To_bytes

@[expose] public section

/-- Walk `w411` from directive 411, `.LTo_bytes_66:`; regions 1 at `.reg .r8`. -/
def S411 : SState := ((init [288, 48] [(.r13, .ptr 0 64), (.r14, .ptr 0 120), (.rsp, .ptr 0 16)]).withAlign 0
    4).withAlias (.reg .r8) 1 0

sym_walk w411 := run code jumps cuts 411 S411

theorem w411_ok : (keeps w411.S0 [.rcx, .rdx, .rsi, .r8, .r10, .r11, .r12] &&
w411.S0.reg .rax == some (.bin .add .W64 (.bin .add .W64 (.reg .rdi) (.lit 1)) (.bin .mul .W64 (.bin .add .W64 (.reg
      .rdi) (.lit 1)) (.lit 4))) && w411.S0.reg .rbx == some (.bin .add .W64 (.reg .rdi) (.lit 1)) &&
    w411.S0.reg .rdi == some (.bin .add .W64 (.lit 2) (.reg .rdi)) && w411.S0.reg .rbp == some (.reg .r12) &&
    w411.S0.reg .rsp == some (.ptr 0 16) && w411.S0.reg .r9 == some (.load 1 40 8) &&
    w411.S0.reg .r13 == some (.ptr 0 64) && w411.S0.reg .r14 == some (.ptr 0 120) &&
w411.S0.reg .r15 == some (.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.bin .add .W64 (.bin .add .W64 (.reg .rdi) (.lit
      1)) (.bin .mul .W64 (.bin .add .W64 (.reg .rdi) (.lit 1)) (.lit 4))) (.lit 8))) && w411.S0.mem == [] &&
    w411.S0.regions == [288, 48] && keeps w411.S1 [.rax, .rcx, .rdx, .rsi, .rbp, .r8, .r10, .r11, .r12, .r15] &&
    w411.S1.reg .rbx == some (.bin .add .W64 (.reg .rdi) (.lit 1)) &&
    w411.S1.reg .rdi == some (.bin .add .W64 (.lit 2) (.reg .rdi)) && w411.S1.reg .rsp == some (.ptr 0 16) &&
    w411.S1.reg .r9 == some (.load 1 40 8) && w411.S1.reg .r13 == some (.ptr 0 64) &&
    w411.S1.reg .r14 == some (.ptr 0 120) && w411.S1.mem == [] && w411.S1.regions == [288, 48] &&
    keeps w411.S2 [.rbx, .rdx, .rsi, .rbp, .r10, .r11, .r12, .r15] &&
    w411.S2.reg .rax == some (.bin .sub .W64 (.reg .rax) (.lit 1)) &&
    w411.S2.reg .rcx == some (.bin .add .W64 (.lit 40) (.reg .rcx)) &&
    w411.S2.reg .rdi == some (.bin .add .W64 (.reg .rdi) (.lit 1)) && w411.S2.reg .rsp == some (.ptr 0 16) &&
    w411.S2.reg .r8 == some (.bin .add .W64 (.lit 40) (.reg .r8)) && w411.S2.reg .r9 == some (.load 1 40 8) &&
    w411.S2.reg .r13 == some (.ptr 0 64) && w411.S2.reg .r14 == some (.ptr 0 120) && w411.S2.mem == [] &&
    w411.S2.regions == [288, 48] && keeps w411.S4 [.rdx, .rsi, .r10, .r11, .r12] &&
    w411.S4.reg .rax == some (.bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.reg .rsi) (.lit 4))) &&
    w411.S4.reg .rbx == some (.reg .rsi) && w411.S4.reg .rcx == some (.bin .add .W64 (.lit 40) (.reg .rcx)) &&
    w411.S4.reg .rdi == some (.bin .add .W64 (.reg .rdi) (.lit 1)) && w411.S4.reg .rbp == some (.reg .r12) &&
    w411.S4.reg .rsp == some (.ptr 0 16) && w411.S4.reg .r8 == some (.bin .add .W64 (.lit 40) (.reg .r8)) &&
    w411.S4.reg .r9 == some (.load 1 40 8) && w411.S4.reg .r13 == some (.ptr 0 64) &&
    w411.S4.reg .r14 == some (.ptr 0 120) &&
w411.S4.reg .r15 == some (.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.reg
      .rsi) (.lit 4))) (.lit 8))) && w411.S4.mem == [] && w411.S4.regions == [288, 48]) = true := by
  decide +kernel

end

end X86.Pilot.ToBytesWalksA
