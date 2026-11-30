module

public import X86.Pilot.ToBytesWalksA
public meta import X86.Pilot.ToBytesWalksA
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `write_phase`'s walks: the dedup's compaction
-/

namespace X86.Pilot.ToBytesWalksA

open X86.Sym X86.Code.F.To_bytes

@[expose] public section

/-- Walk `w485` from directive 485, `.LTo_bytes_69:`; regions 1 at `.reg .rcx`, 2 at `.bin .add .W64 (.reg .r12)
(.bin .mul .W64 (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg .rbx) (.lit 4))) (.lit 8))` -40. -/
def S485 : SState := (((init [288, 40, 80] [(.r13, .ptr 0 64), (.r14, .ptr 0 120), (.rsp, .ptr 0 16)]).withAlign 0
    4).withAlias (.reg .rcx) 1 0).withAlias (.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.bin .add .W64 (.reg .rbx)
    (.bin .mul .W64 (.reg .rbx) (.lit 4))) (.lit 8))) 2 40

sym_walk w485 := run code jumps cuts 485 S485

theorem w485_ok : (keeps w485.S0 [.rbx, .r12] &&
    w485.S0.reg .rax == some (.bin .sub .W64 (.reg .rax) (.lit 1)) &&
    w485.S0.reg .rcx == some (.bin .add .W64 (.lit 40) (.reg .rcx)) && w485.S0.reg .rsp == some (.ptr 0 16) &&
    w485.S0.reg .r13 == some (.ptr 0 64) && w485.S0.reg .r14 == some (.ptr 0 120) && w485.S0.mem == [] &&
    keeps w485.S2 [.rbx, .r12] && w485.S2.reg .rbp == some (.reg .r12) &&
    w485.S2.reg .rsp == some (.ptr 0 16) && w485.S2.reg .r13 == some (.ptr 0 64) &&
    w485.S2.reg .r14 == some (.ptr 0 120) &&
w485.S2.reg .r15 == some (.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.bin .add .W64 (.reg .rbx) (.bin .mul .W64 (.reg
      .rbx) (.lit 4))) (.lit 8))) && w485.S2.mem == [] &&
    keeps w485.S3 [.r12] && w485.S3.reg .rax == some (.bin .sub .W64 (.reg .rax) (.lit 1)) &&
    w485.S3.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    w485.S3.reg .rcx == some (.bin .add .W64 (.lit 40) (.reg .rcx)) &&
    w485.S3.reg .rsp == some (.ptr 0 16) && w485.S3.reg .r13 == some (.ptr 0 64) &&
    w485.S3.reg .r14 == some (.ptr 0 120) && loadSym w485.S3.mem 2 64 8 == .load 1 24 8 &&
    loadSym w485.S3.mem 2 56 8 == .load 1 16 8 && loadSym w485.S3.mem 2 48 8 == .load 1 8 8 &&
    loadSym w485.S3.mem 2 40 8 == .load 1 0 8 && loadSym w485.S3.mem 2 72 8 == .load 1 32 8 &&
    writesWithin w485.S3 [(2, 40, 80)] && w485.S3.regions == [288, 40, 80] &&
    keeps w485.S5 [.r12] && w485.S5.reg .rbx == some (.bin .add .W64 (.reg .rbx) (.lit 1)) &&
    w485.S5.reg .rbp == some (.reg .r12) && w485.S5.reg .rsp == some (.ptr 0 16) &&
    w485.S5.reg .r13 == some (.ptr 0 64) && w485.S5.reg .r14 == some (.ptr 0 120) &&
w485.S5.reg .r15 == some (.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.bin .add .W64 (.bin .add .W64 (.reg .rbx) (.lit
      1)) (.bin .mul .W64 (.bin .add .W64 (.reg .rbx) (.lit 1)) (.lit 4))) (.lit 8))) &&
    loadSym w485.S5.mem 2 64 8 == .load 1 24 8 && loadSym w485.S5.mem 2 56 8 == .load 1 16 8 &&
    loadSym w485.S5.mem 2 48 8 == .load 1 8 8 && loadSym w485.S5.mem 2 40 8 == .load 1 0 8 &&
    loadSym w485.S5.mem 2 72 8 == .load 1 32 8 && writesWithin w485.S5 [(2, 40, 80)] &&
    w485.S5.regions == [288, 40, 80]) = true := by
  decide +kernel

end

end X86.Pilot.ToBytesWalksA
