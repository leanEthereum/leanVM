module

public import X86.Pilot.ToBytesWalksA
public meta import X86.Pilot.ToBytesWalksA
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `write_phase`'s walks: a level's head and `nodes`' allocation
-/

namespace X86.Pilot.ToBytesWalksA

open X86.Sym X86.Code.F.To_bytes

@[expose] public section

/-- Walk `w351` from directive 351, `.LTo_bytes_56:`. -/
def S351 : SState := (init [288] [(.r13, .ptr 0 64), (.r14, .ptr 0 120), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w362` from directive 362, `movq 64(%rsp), %r11`. -/
def S362 : SState := (init [288] [(.r13, .ptr 0 64), (.r14, .ptr 0 120), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w351 := run code jumps cuts 351 S351
sym_walk w362 := run code jumps cuts 362 S362

theorem w351_ok : (keeps w351.S2 [.rbx, .rcx, .rdx, .rbp, .r8, .r9, .r10, .r12, .r15] &&
    w351.S2.reg .rsi == some (.lit 8) && w351.S2.reg .rdi == some (.reg .rbp) && w351.S2.reg .rsp == some (.ptr 0 8) &&
    w351.S2.reg .r13 == some (.ptr 0 64) && w351.S2.reg .r14 == some (.ptr 0 120) &&
    loadSym w351.S2.mem 0 8 8 == .retAddr && writesWithin w351.S2 [(0, 8, 16)] && w351.S2.regions == [288]) = true := by
  decide +kernel

theorem w362_ok : (
    keeps w362.S1 [.rdx, .rbp, .r9, .r15] && w362.S1.reg .rax == some (.load 0 88 8) &&
    w362.S1.reg .rbx == some (.bin .add .W64 (.reg .r15) (.lit 1)) &&
    w362.S1.reg .rcx == some (.bin .and .W32 (.un .trunc .W32 (.reg .r15)) (.lit 63)) &&
    w362.S1.reg .rsi == some (.lit 0) && w362.S1.reg .rdi == some (.bin .add .W64 (.reg .rax) (.lit 8)) &&
    w362.S1.reg .rsp == some (.ptr 0 16) && w362.S1.reg .r8 == some (.lit 18446744073709551615) &&
    w362.S1.reg .r10 == some (.load 0 88 8) && w362.S1.reg .r11 == some (.load 0 80 8) &&
    w362.S1.reg .r12 == some (.reg .rax) && w362.S1.reg .r13 == some (.ptr 0 64) &&
    w362.S1.reg .r14 == some (.ptr 0 120) && loadSym w362.S1.mem 0 224 8 == .lit 0 &&
    loadSym w362.S1.mem 0 216 8 == .reg .rax && loadSym w362.S1.mem 0 208 8 == .load 0 88 8 &&
    writesWithin w362.S1 [(0, 208, 232)] && w362.S1.regions == [288]) = true := by
  decide +kernel

end

end X86.Pilot.ToBytesWalksA
