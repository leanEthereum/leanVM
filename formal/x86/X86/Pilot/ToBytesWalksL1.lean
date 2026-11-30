module

public import X86.Pilot.ToBytesWalksA
public meta import X86.Pilot.ToBytesWalksA
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# `write_phase`'s walks: the nodes' loop, its search and probe, the level's end
-/

namespace X86.Pilot.ToBytesWalksA

open X86.Sym X86.Code.F.To_bytes

@[expose] public section

/-- Walk `w430` from directive 430, `.LTo_bytes_74:`; regions 1 at `.reg .rbp`. -/
def S430 : SState := ((init [288, 40] [(.r13, .ptr 0 64), (.r14, .ptr 0 120), (.rsp, .ptr 0 16)]).withAlign 0
    4).withAlias (.reg .rbp) 1 0
/-- Walk `w442` from directive 442, `.LTo_bytes_81:`; regions 1 at `.bin .add .W64 (.reg .r12) (.bin .mul .W64
(.bin .add .W64 (.bin .add .W64 (.bin .shr .W64 (.reg .rcx) (.lit 1)) (.reg .rdx)) (.bin .mul .W64 (.bin .add
.W64 (.bin .shr .W64 (.reg .rcx) (.lit 1)) (.reg .rdx)) (.lit 4))) (.lit 8))`. -/
def S442 : SState := ((init [288, 8] [(.r13, .ptr 0 64), (.r14, .ptr 0 120), (.rsp, .ptr 0 16)]).withAlign 0
    4).withAlias (.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.bin .add .W64 (.bin .add .W64 (.bin .shr .W64 (.reg
    .rcx) (.lit 1)) (.reg .rdx)) (.bin .mul .W64 (.bin .add .W64 (.bin .shr .W64 (.reg .rcx) (.lit 1)) (.reg .rdx))
    (.lit 4))) (.lit 8))) 1 0
/-- Walk `w453` from directive 453, `.LTo_bytes_82:`; regions 1 at `.bin .add .W64 (.reg .r12) (.bin .mul .W64
(.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .rdx) (.lit 4))) (.lit 8))`. -/
def S453 : SState := ((init [288, 8] [(.r13, .ptr 0 64), (.r14, .ptr 0 120), (.rsp, .ptr 0 16)]).withAlign 0
    4).withAlias (.bin .add .W64 (.reg .r12) (.bin .mul .W64 (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .rdx)
    (.lit 4))) (.lit 8))) 1 0
/-- Walk `w462` from directive 462, `.LTo_bytes_84:`. -/
def S462 : SState := (init [288] [(.r13, .ptr 0 64), (.r14, .ptr 0 120), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w466` from directive 466, `.LTo_bytes_85:`. -/
def S466 : SState := (init [288] [(.r13, .ptr 0 64), (.r14, .ptr 0 120), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w472` from directive 472, `.LTo_bytes_87:`. -/
def S472 : SState := (init [288] [(.r13, .ptr 0 64), (.r14, .ptr 0 120), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w430 := run code jumps cuts 430 S430
sym_walk w442 := run code jumps cuts 442 S442
sym_walk w453 := run code jumps cuts 453 S453
sym_walk w462 := run code jumps cuts 462 S462
sym_walk w466 := run code jumps cuts 466 S466
sym_walk w472 := run code jumps cuts 472 S472

theorem w430_ok : (keeps w430.S0 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w430.S0.reg .rax == some (.bin .xor .W64 (.load 1 0 8) (.lit 1)) && w430.S0.reg .rcx == some (.reg .rbx) &&
    w430.S0.reg .rdx == some (.lit 0) && w430.S0.reg .rsp == some (.ptr 0 16) &&
    w430.S0.reg .r13 == some (.ptr 0 64) && w430.S0.reg .r14 == some (.ptr 0 120) &&
    loadSym w430.S0.mem 0 56 8 == .load 1 32 8 && loadSym w430.S0.mem 0 48 8 == .load 1 24 8 &&
    loadSym w430.S0.mem 0 40 8 == .load 1 16 8 && loadSym w430.S0.mem 0 32 8 == .load 1 8 8 &&
    writesWithin w430.S0 [(0, 32, 64)] && w430.S0.regions == [288, 40] &&
    keeps w430.S1 [.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w430.S1.reg .rax == some (.bin .xor .W64 (.load 1 0 8) (.lit 1)) && w430.S1.reg .rdx == some (.lit 0) &&
    w430.S1.reg .rsp == some (.ptr 0 16) && w430.S1.reg .r13 == some (.ptr 0 64) &&
    w430.S1.reg .r14 == some (.ptr 0 120) && loadSym w430.S1.mem 0 56 8 == .load 1 32 8 &&
    loadSym w430.S1.mem 0 48 8 == .load 1 24 8 && loadSym w430.S1.mem 0 40 8 == .load 1 16 8 &&
    loadSym w430.S1.mem 0 32 8 == .load 1 8 8 && writesWithin w430.S1 [(0, 32, 64)] &&
    w430.S1.regions == [288, 40]) = true := by
  decide +kernel

theorem w442_ok : (keeps w442.S0 [.rax, .rbx, .rbp, .r9, .r10, .r11, .r12, .r15] &&
    w442.S0.reg .rcx == some (.bin .sub .W64 (.reg .rcx) (.bin .shr .W64 (.reg .rcx) (.lit 1))) &&
    w442.S0.reg .rdx == some (.ite (.and (.not (.cmp .ult .W64 (.load 1 0 8) (.reg .rax))) (.not (.cmp .eq .W64
      (.load 1 0 8) (.reg .rax)))) (.reg .rdx) (.bin .add .W64 (.bin .shr .W64 (.reg .rcx) (.lit 1)) (.reg .rdx))) &&
    w442.S0.reg .rsi == some (.reg .rdx) && w442.S0.reg .rdi == some (.bin .shr .W64 (.reg .rcx) (.lit 1)) &&
    w442.S0.reg .rsp == some (.ptr 0 16) && w442.S0.reg .r13 == some (.ptr 0 64) &&
    w442.S0.reg .r14 == some (.ptr 0 120) && w442.S0.mem == [] && w442.S0.regions == [288, 8]) = true := by
  decide +kernel

theorem w453_ok : (keeps w453.S0 [.rax, .rbx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w453.S0.reg .rcx == some (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .rdx) (.lit 4))) &&
    w453.S0.reg .rbp == some (.bin .add .W64 (.lit 40) (.reg .rbp)) && w453.S0.reg .rsp == some (.ptr 0 16) &&
    w453.S0.reg .r13 == some (.ptr 0 64) && w453.S0.reg .r14 == some (.ptr 0 120) && w453.S0.mem == [] &&
    w453.S0.regions == [288, 8] && keeps w453.S1 [.rax, .rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w453.S1.reg .rcx == some (.bin .add .W64 (.reg .rdx) (.bin .mul .W64 (.reg .rdx) (.lit 4))) &&
    w453.S1.reg .rdx == some (.ptr 0 64) && w453.S1.reg .rsi == some (.ptr 0 32) &&
    w453.S1.reg .rdi == some (.ptr 0 120) && w453.S1.reg .rsp == some (.ptr 0 8) &&
    w453.S1.reg .r13 == some (.ptr 0 64) && w453.S1.reg .r14 == some (.ptr 0 120) &&
    loadSym w453.S1.mem 0 8 8 == .retAddr && writesWithin w453.S1 [(0, 8, 16)] &&
    w453.S1.regions == [288, 8]) = true := by
  decide +kernel

theorem w462_ok : (keeps w462.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w462.S0.reg .rbp == some (.bin .add .W64 (.lit 40) (.reg .rbp)) && w462.S0.reg .rsp == some (.ptr 0 16) &&
    w462.S0.reg .r13 == some (.ptr 0 64) && w462.S0.reg .r14 == some (.ptr 0 120) && w462.S0.mem == [] &&
    w462.S0.regions == [288]) = true := by
  decide +kernel

theorem w466_ok : (keeps w466.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r11, .r12] &&
    w466.S0.reg .rax == some (.load 0 112 8) && w466.S0.reg .rbp == some (.load 0 24 8) &&
    w466.S0.reg .rsp == some (.ptr 0 16) && w466.S0.reg .r10 == some (.load 0 88 8) &&
    w466.S0.reg .r13 == some (.ptr 0 64) && w466.S0.reg .r14 == some (.ptr 0 120) &&
    w466.S0.reg .r15 == some (.load 0 112 8) && w466.S0.mem == [] && w466.S0.regions == [288] &&
    keeps w466.S1 [.rax, .rbx, .rcx, .rdx, .rsi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w466.S1.reg .rdi == some (.reg .r12) && w466.S1.reg .rsp == some (.ptr 0 8) &&
    w466.S1.reg .r13 == some (.ptr 0 64) && w466.S1.reg .r14 == some (.ptr 0 120) &&
    loadSym w466.S1.mem 0 8 8 == .retAddr && writesWithin w466.S1 [(0, 8, 16)] &&
    w466.S1.regions == [288]) = true := by
  decide +kernel

theorem w472_ok : (keeps w472.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r11, .r12] &&
    w472.S0.reg .rax == some (.load 0 112 8) && w472.S0.reg .rbp == some (.load 0 24 8) &&
    w472.S0.reg .rsp == some (.ptr 0 16) && w472.S0.reg .r10 == some (.load 0 88 8) &&
    w472.S0.reg .r13 == some (.ptr 0 64) && w472.S0.reg .r14 == some (.ptr 0 120) &&
    w472.S0.reg .r15 == some (.load 0 112 8) && w472.S0.mem == [] && w472.S0.regions == [288]) = true := by
  decide +kernel

end

end X86.Pilot.ToBytesWalksA
