module

public import X86.Pilot.ToBytesWalksA
public meta import X86.Pilot.ToBytesWalksA
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# The walks of `write_phase`'s leaves
-/

namespace X86.Pilot.ToBytesWalksA

open X86.Sym X86.Code.F.To_bytes

@[expose] public section

/-- Walk `w314` from directive 314, `.LTo_bytes_51:`; regions 1 at `.reg .rdx`, 2 at `.load 1 0 8`. -/
def S314 : SState := (((init [288, 8, 24] [(.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .rdx) 1 0).withAlias
    (.load 1 0 8) 2 0
/-- Walk `w328` from directive 328, `.LTo_bytes_89:`; regions 1 at `.bin .add .W64 (.reg .r14) (.reg .rbx)`. -/
def S328 : SState := ((init [288, 8] [(.r12, .ptr 0 32), (.r13, .ptr 0 120), (.rsp, .ptr 0 16), (.rbp, .ptr 0
    40)]).withAlign 0 4).withAlias (.bin .add .W64 (.reg .r14) (.reg .rbx)) 1 0
/-- Walk `w335` from directive 335, `addq $8, %rbx`. -/
def S335 : SState := (init [288] [(.r12, .ptr 0 32), (.r13, .ptr 0 120), (.rsp, .ptr 0 16), (.rbp, .ptr 0
    40)]).withAlign 0 4
/-- Walk `w343` from directive 343, `cmpq $0, 80(%rsp)` (only RSP known at `A343`). -/
def S343 : SState := (init [288] [(.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w314 := run code jumps cuts 314 S314
sym_walk w328 := run code jumps cuts 328 S328
sym_walk w335 := run code jumps cuts 335 S335
sym_walk w343 := run code jumps cuts 343 S343

theorem w314_ok : (keeps w314.S0 [.rbx, .rcx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w314.S0.reg .rax == some (.load 1 0 8) && w314.S0.reg .rdx == some (.bin .add .W64 (.lit 8) (.reg .rdx)) &&
    w314.S0.reg .rsp == some (.ptr 0 16) && w314.S0.reg .r15 == some (.load 2 16 8) &&
    loadSym w314.S0.mem 0 24 8 == .bin .add .W64 (.lit 8) (.reg .rdx) && writesWithin w314.S0 [(0, 24, 32)] &&
    w314.S0.regions == [288, 8, 24] && keeps w314.S1 [.rbx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r14] &&
    w314.S1.reg .rax == some (.load 1 0 8) && w314.S1.reg .rcx == some (.load 0 72 8) &&
    w314.S1.reg .rdx == some (.bin .add .W64 (.lit 8) (.reg .rdx)) && w314.S1.reg .rbp == some (.ptr 0 40) &&
    w314.S1.reg .rsp == some (.ptr 0 16) && w314.S1.reg .r12 == some (.ptr 0 32) &&
    w314.S1.reg .r13 == some (.ptr 0 120) && w314.S1.reg .r15 == some (.load 2 16 8) &&
    loadSym w314.S1.mem 0 24 8 == .bin .add .W64 (.lit 8) (.reg .rdx) && writesWithin w314.S1 [(0, 24, 32)] &&
    w314.S1.regions == [288, 8, 24] && keeps w314.S2 [.rcx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w314.S2.reg .rax == some (.load 1 0 8) && w314.S2.reg .rbx == some (.load 0 104 8) &&
    w314.S2.reg .rdx == some (.bin .add .W64 (.lit 8) (.reg .rdx)) && w314.S2.reg .rbp == some (.ptr 0 40) &&
    w314.S2.reg .rsp == some (.ptr 0 16) && w314.S2.reg .r12 == some (.ptr 0 32) &&
    w314.S2.reg .r13 == some (.ptr 0 120) && w314.S2.reg .r14 == some (.load 2 8 8) &&
    w314.S2.reg .r15 == some (.bin .shl .W64 (.load 2 16 8) (.lit 3)) &&
    loadSym w314.S2.mem 0 24 8 == .bin .add .W64 (.lit 8) (.reg .rdx) && writesWithin w314.S2 [(0, 24, 32)] &&
    w314.S2.regions == [288, 8, 24]) = true := by
  decide +kernel

theorem w328_ok : (keeps w328.S0 [.rbx, .rcx, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w328.S0.reg .rax == some (.load 1 0 8) && w328.S0.reg .rdx == some (.ptr 0 40) &&
    w328.S0.reg .rsi == some (.ptr 0 32) && w328.S0.reg .rdi == some (.ptr 0 120) &&
    w328.S0.reg .rbp == some (.ptr 0 40) && w328.S0.reg .rsp == some (.ptr 0 8) &&
    w328.S0.reg .r12 == some (.ptr 0 32) && w328.S0.reg .r13 == some (.ptr 0 120) &&
    loadSym w328.S0.mem 0 8 8 == .retAddr && loadSym w328.S0.mem 0 32 8 == .load 1 0 8 &&
    writesWithin w328.S0 [(0, 8, 16), (0, 32, 40)] && w328.S0.regions == [288, 8]) = true := by
  decide +kernel

theorem w335_ok : (keeps w335.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w335.S0.reg .rbx == some (.bin .add .W64 (.lit 8) (.reg .rbx)) && w335.S0.reg .rbp == some (.ptr 0 40) &&
    w335.S0.reg .rsp == some (.ptr 0 16) && w335.S0.reg .r12 == some (.ptr 0 32) &&
    w335.S0.reg .r13 == some (.ptr 0 120) && w335.S0.mem == [] && w335.S0.regions == [288] &&
    keeps w335.S1 [.rax, .rsi, .rdi, .r8, .r9, .r10, .r11, .r14, .r15] &&
    w335.S1.reg .rbx == some (.bin .add .W64 (.lit 8) (.reg .rbx)) && w335.S1.reg .rcx == some (.load 0 72 8) &&
    w335.S1.reg .rdx == some (.load 0 24 8) && w335.S1.reg .rbp == some (.ptr 0 40) &&
    w335.S1.reg .rsp == some (.ptr 0 16) && w335.S1.reg .r12 == some (.ptr 0 32) &&
    w335.S1.reg .r13 == some (.ptr 0 120) && w335.S1.mem == [] && w335.S1.regions == [288]) = true := by
  decide +kernel

theorem w343_ok : (keeps w343.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r11, .r15] &&
    w343.S0.reg .rsp == some (.ptr 0 16) && w343.S0.reg .r10 == some (.load 0 88 8) &&
    w343.S0.reg .r13 == some (.ptr 0 64) && w343.S0.reg .r14 == some (.ptr 0 120) && w343.S0.mem == [] &&
    keeps w343.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r11] && w343.S1.reg .rax == some (.load 0 192 8) &&
    w343.S1.reg .rbp == some (.bin .add .W64 (.load 0 192 8) (.bin .mul .W64 (.load 0 192 8) (.lit 4))) &&
    w343.S1.reg .rsp == some (.ptr 0 16) && w343.S1.reg .r10 == some (.load 0 88 8) &&
    w343.S1.reg .r13 == some (.ptr 0 64) && w343.S1.reg .r14 == some (.ptr 0 120) &&
    w343.S1.reg .r15 == some (.lit 0) && w343.S1.mem == []) = true := by
  decide +kernel

end

end X86.Pilot.ToBytesWalksA
