module

public import X86.Pilot.ToBytesWalksA
public meta import X86.Pilot.ToBytesWalksA
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `write_phase`'s walks: a level's collection
-/

namespace X86.Pilot.ToBytesWalksA

open X86.Sym X86.Code.F.To_bytes

@[expose] public section

/-- Walk `w382` from directive 382, `.LTo_bytes_61:`; regions 1 at `.bin .add .W64 (.reg .r11) (.bin .mul .W64
(.reg .rsi) (.lit 8))`, 2 at `.load 1 0 8`, 3 at `.bin .add .W64 (.load 2 32 8) (.bin .shl .W64 (.reg .r15)
(.lit 5))`, 4 at `.reg .rdi` -8. -/
def S382 : SState := (((((init [288, 8, 56, 32, 40] [(.r13, .ptr 0 64), (.r14, .ptr 0 120), (.rsp, .ptr 0
    16)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .r11) (.bin .mul .W64 (.reg .rsi) (.lit 8))) 1 0).withAlias
    (.load 1 0 8) 2 0).withAlias (.bin .add .W64 (.load 2 32 8) (.bin .shl .W64 (.reg .r15) (.lit 5))) 3 0).withAlias
    (.reg .rdi) 4 8

sym_walk w382 := run code jumps cuts 382 S382

theorem w382_ok : (keeps w382.S1 [.rbx, .rcx, .rbp, .r10, .r11, .r12, .r15] &&
    w382.S1.reg .rsi == some (.bin .add .W64 (.reg .rsi) (.lit 1)) &&
    w382.S1.reg .rdi == some (.bin .add .W64 (.lit 40) (.reg .rdi)) && w382.S1.reg .rsp == some (.ptr 0 16) &&
    w382.S1.reg .r8 == some (.bin .add .W64 (.reg .r8) (.lit 1)) && w382.S1.reg .r13 == some (.ptr 0 64) &&
    w382.S1.reg .r14 == some (.ptr 0 120) &&
    loadSym w382.S1.mem 4 0 8 == .bin .shr .W64 (.load 2 48 8) (.reg .rcx) &&
    loadSym w382.S1.mem 4 8 8 == .load 3 0 8 && loadSym w382.S1.mem 4 16 8 == .load 3 8 8 &&
    loadSym w382.S1.mem 4 24 8 == .load 3 16 8 && loadSym w382.S1.mem 4 32 8 == .load 3 24 8 &&
    writesWithin w382.S1 [(0, 32, 64), (4, 0, 40)] && w382.S1.regions == [288, 8, 56, 32, 40] &&
    keeps w382.S3 [.rcx, .r11, .r12] && w382.S3.reg .rbx == some (.bin .add .W64 (.reg .rsi) (.lit 1)) &&
    w382.S3.reg .rbp == some (.reg .r12) && w382.S3.reg .rsp == some (.ptr 0 16) &&
    w382.S3.reg .r13 == some (.ptr 0 64) && w382.S3.reg .r14 == some (.ptr 0 120) &&
w382.S3.reg .r15 == some (.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.bin .add .W64 (.bin .add .W64 (.reg .rsi) (.lit
      1)) (.bin .mul .W64 (.bin .add .W64 (.reg .rsi) (.lit 1)) (.lit 4))) (.lit 8))) &&
    loadSym w382.S3.mem 0 112 8 == .reg .rbx && loadSym w382.S3.mem 0 72 8 == .load 0 208 8 &&
    loadSym w382.S3.mem 0 24 8 == .reg .rbp &&
    loadSym w382.S3.mem 4 0 8 == .bin .shr .W64 (.load 2 48 8) (.reg .rcx) &&
    loadSym w382.S3.mem 4 8 8 == .load 3 0 8 && loadSym w382.S3.mem 4 16 8 == .load 3 8 8 &&
    loadSym w382.S3.mem 4 24 8 == .load 3 16 8 && loadSym w382.S3.mem 4 32 8 == .load 3 24 8 &&
    writesWithin w382.S3 [(0, 24, 64), (0, 72, 80), (0, 112, 120), (4, 0, 40)] &&
    w382.S3.regions == [288, 8, 56, 32, 40] &&
    keeps w382.S4 [.rbx, .rbp, .r11, .r12, .r15] && w382.S4.reg .rax == some (.reg .r8) &&
    w382.S4.reg .rcx == some (.bin .add .W64 (.reg .r12) (.lit 80)) && w382.S4.reg .rdx == some (.reg .rsi) &&
    w382.S4.reg .rsi == some (.bin .add .W64 (.reg .rsi) (.lit 1)) && w382.S4.reg .rdi == some (.lit 0) &&
    w382.S4.reg .rsp == some (.ptr 0 16) && w382.S4.reg .r8 == some (.reg .r12) &&
    w382.S4.reg .r13 == some (.ptr 0 64) && w382.S4.reg .r14 == some (.ptr 0 120) &&
    loadSym w382.S4.mem 0 112 8 == .reg .rbx && loadSym w382.S4.mem 0 72 8 == .load 0 208 8 &&
    loadSym w382.S4.mem 0 24 8 == .reg .rbp &&
    loadSym w382.S4.mem 4 0 8 == .bin .shr .W64 (.load 2 48 8) (.reg .rcx) &&
    loadSym w382.S4.mem 4 8 8 == .load 3 0 8 && loadSym w382.S4.mem 4 16 8 == .load 3 8 8 &&
    loadSym w382.S4.mem 4 24 8 == .load 3 16 8 && loadSym w382.S4.mem 4 32 8 == .load 3 24 8 &&
    writesWithin w382.S4 [(0, 24, 64), (0, 72, 80), (0, 112, 120), (4, 0, 40)] &&
    w382.S4.regions == [288, 8, 56, 32, 40]) = true := by
  decide +kernel

end

end X86.Pilot.ToBytesWalksA
