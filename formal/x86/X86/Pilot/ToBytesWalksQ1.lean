module

public import X86.Pilot.ToBytesWalksA
public meta import X86.Pilot.ToBytesWalksA
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# The walks of `write_phase`'s zeros
-/

namespace X86.Pilot.ToBytesWalksA

open X86.Sym X86.Code.F.To_bytes

@[expose] public section

/-- Walk `w191` from directive 191, `movq (%r10), %rcx`; regions 1 at `.reg .r10`, 2 at `.load 1 0 8`. -/
def S191 : SState := (((init [288, 8, 24] [(.r14, .ptr 0 36), (.rsp, .ptr 0 16)]).withAlign 0 4).withAlias (.reg .r10)
    1 0).withAlias (.load 1 0 8) 2 0
/-- Walk `w203` from directive 203, `.LTo_bytes_33:`; regions 1 at `.bin .add .W64 (.reg .rcx) (.bin .mul .W64
(.reg .r11) (.lit 8))`. -/
def S203 : SState := ((init [288, 8] [(.r13, .ptr 0 32), (.r14, .ptr 0 36), (.rsp, .ptr 0 16)]).withAlign 0
    4).withAlias (.bin .add .W64 (.reg .rcx) (.bin .mul .W64 (.reg .r11) (.lit 8))) 1 0
/-- Walk `w215` from directive 215, `.LTo_bytes_36:`. -/
def S215 : SState := (init [288] [(.r13, .ptr 0 32), (.r14, .ptr 0 36), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w223` from directive 223, `.LTo_bytes_38:`; regions 1 at `.bin .add .W64 (.reg .r10) (.bin .mul .W64
(.reg .rcx) (.lit 8))`, 2 at `.load 1 8 8`. -/
def S223 : SState := (((init [288, 16, 24] [(.r13, .ptr 0 32), (.r14, .ptr 0 36), (.rsp, .ptr 0 16)]).withAlign 0
    4).withAlias (.bin .add .W64 (.reg .r10) (.bin .mul .W64 (.reg .rcx) (.lit 8))) 1 0).withAlias (.load 1 8 8) 2 0
/-- Walk `w234` from directive 234, `.LTo_bytes_41:`; regions 1 at `.bin .add .W64 (.reg .rsi) (.bin .mul .W64
(.reg .r8) (.lit 8))`. -/
def S234 : SState := ((init [288, 8] [(.r13, .ptr 0 32), (.r14, .ptr 0 36), (.rsp, .ptr 0 16)]).withAlign 0
    4).withAlias (.bin .add .W64 (.reg .rsi) (.bin .mul .W64 (.reg .r8) (.lit 8))) 1 0

sym_walk w191 := run code jumps cuts 191 S191
sym_walk w203 := run code jumps cuts 203 S203
sym_walk w215 := run code jumps cuts 215 S215
sym_walk w223 := run code jumps cuts 223 S223
sym_walk w234 := run code jumps cuts 234 S234

theorem w191_ok : (keeps w191.S0 [.rbx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r12, .r15] &&
    w191.S0.reg .rax == some (.load 2 16 8) && w191.S0.reg .rcx == some (.load 1 0 8) &&
    w191.S0.reg .rbp == some (.lit 513) && w191.S0.reg .rsp == some (.ptr 0 16) &&
    w191.S0.reg .r11 == some (.lit 0) && w191.S0.reg .r13 == some (.ptr 0 32) &&
    w191.S0.reg .r14 == some (.ptr 0 36) && w191.S0.mem == [] && w191.S0.regions == [288, 8, 24] &&
    keeps w191.S1 [.rbx, .rsi, .rdi, .r8, .r9, .r10, .r12, .r15] &&
    w191.S1.reg .rax == some (.bin .shl .W64 (.load 2 16 8) (.lit 3)) && w191.S1.reg .rcx == some (.load 2 8 8) &&
w191.S1.reg .rdx == some (.bin .add .W64 (.bin .shr .W64 (.bin .add .W64 (.bin .shl .W64 (.load 2 16 8) (.lit 3))
      (.lit 18446744073709551608)) (.lit 3)) (.lit 1)) && w191.S1.reg .rbp == some (.lit 513) &&
    w191.S1.reg .rsp == some (.ptr 0 16) && w191.S1.reg .r11 == some (.lit 0) &&
    w191.S1.reg .r13 == some (.ptr 0 32) && w191.S1.reg .r14 == some (.ptr 0 36) && w191.S1.mem == [] &&
    w191.S1.regions == [288, 8, 24]) = true := by
  decide +kernel

theorem w203_ok : (keeps w203.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w203.S0.reg .rsp == some (.ptr 0 16) && w203.S0.reg .r13 == some (.ptr 0 32) &&
    w203.S0.reg .r14 == some (.ptr 0 36) && w203.S0.mem == [] && w203.S0.regions == [288, 8] &&
    keeps w203.S1 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r12, .r15] &&
    w203.S1.reg .rax == some (.bin .add .W64 (.lit 18446744073709551608) (.reg .rax)) &&
    w203.S1.reg .rsp == some (.ptr 0 16) && w203.S1.reg .r11 == some (.bin .add .W64 (.reg .r11) (.lit 1)) &&
    w203.S1.reg .r13 == some (.ptr 0 32) && w203.S1.reg .r14 == some (.ptr 0 36) && w203.S1.mem == [] &&
    w203.S1.regions == [288, 8] && keeps w203.S2 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r12, .r15] &&
    w203.S2.reg .rax == some (.bin .add .W64 (.lit 18446744073709551608) (.reg .rax)) &&
    w203.S2.reg .rsp == some (.ptr 0 16) && w203.S2.reg .r11 == some (.reg .rdx) &&
    w203.S2.reg .r13 == some (.ptr 0 32) && w203.S2.reg .r14 == some (.ptr 0 36) && w203.S2.mem == [] &&
    w203.S2.regions == [288, 8]) = true := by
  decide +kernel

theorem w215_ok : (keeps w215.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w215.S0.reg .rax == some (.bin .mul .W64 (.reg .r9) (.lit 8)) && w215.S0.reg .rsp == some (.ptr 0 16) &&
    w215.S0.reg .r13 == some (.ptr 0 32) && w215.S0.reg .r14 == some (.ptr 0 36) &&
    loadSym w215.S0.mem 0 192 8 == .bin .mul .W64 (.reg .r9) (.lit 8) && writesWithin w215.S0 [(0, 192, 200)] &&
    w215.S0.regions == [288] && keeps w215.S1 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
w215.S1.reg .rax == some (.bin .shr .W64 (.bin .add .W64 (.lit 18446744073709551608) (.bin .mul .W64 (.reg .r9) (.lit
      8))) (.lit 3)) && w215.S1.reg .rcx == some (.lit 0) && w215.S1.reg .rsp == some (.ptr 0 16) &&
    w215.S1.reg .r13 == some (.ptr 0 32) && w215.S1.reg .r14 == some (.ptr 0 36) &&
    loadSym w215.S1.mem 0 192 8 == .bin .mul .W64 (.reg .r9) (.lit 8) && writesWithin w215.S1 [(0, 192, 200)] &&
    w215.S1.regions == [288]) = true := by
  decide +kernel

theorem w223_ok : (keeps w223.S0 [.rax, .rbx, .rdi, .rbp, .r8, .r9, .r10, .r12, .r15] &&
    w223.S0.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) && w223.S0.reg .rdx == some (.load 2 16 8) &&
    w223.S0.reg .rsi == some (.load 1 8 8) && w223.S0.reg .rsp == some (.ptr 0 16) &&
    w223.S0.reg .r11 == some (.lit 0) && w223.S0.reg .r13 == some (.ptr 0 32) &&
    w223.S0.reg .r14 == some (.ptr 0 36) && w223.S0.mem == [] && w223.S0.regions == [288, 16, 24] &&
    keeps w223.S1 [.rax, .rbx, .rcx, .rbp, .r9, .r10, .r11, .r12, .r15] &&
    w223.S1.reg .rdx == some (.bin .shl .W64 (.load 2 16 8) (.lit 3)) && w223.S1.reg .rsi == some (.load 2 8 8) &&
w223.S1.reg .rdi == some (.bin .add .W64 (.bin .shr .W64 (.bin .add .W64 (.bin .shl .W64 (.load 2 16 8) (.lit 3))
      (.lit 18446744073709551608)) (.lit 3)) (.lit 1)) && w223.S1.reg .rsp == some (.ptr 0 16) &&
    w223.S1.reg .r8 == some (.lit 0) && w223.S1.reg .r13 == some (.ptr 0 32) &&
    w223.S1.reg .r14 == some (.ptr 0 36) && w223.S1.mem == [] && w223.S1.regions == [288, 16, 24]) = true := by
  decide +kernel

theorem w234_ok : (keeps w234.S0 [.rax, .rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r12, .r15] &&
    w234.S0.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) && w234.S0.reg .rsp == some (.ptr 0 16) &&
    w234.S0.reg .r11 == some (.ite (.not (.cmp .ult .W64 (.reg .r11) (.reg .r8))) (.reg .r8) (.reg .r11)) &&
    w234.S0.reg .r13 == some (.ptr 0 32) && w234.S0.reg .r14 == some (.ptr 0 36) && w234.S0.mem == [] &&
    w234.S0.regions == [288, 8] && keeps w234.S1 [.rax, .rbx, .rcx, .rsi, .rdi, .rbp, .r9, .r10, .r11, .r12, .r15] &&
    w234.S1.reg .rdx == some (.bin .add .W64 (.lit 18446744073709551608) (.reg .rdx)) &&
    w234.S1.reg .rsp == some (.ptr 0 16) && w234.S1.reg .r8 == some (.bin .add .W64 (.reg .r8) (.lit 1)) &&
    w234.S1.reg .r13 == some (.ptr 0 32) && w234.S1.reg .r14 == some (.ptr 0 36) && w234.S1.mem == [] &&
    w234.S1.regions == [288, 8] && keeps w234.S2 [.rax, .rbx, .rsi, .rdi, .rbp, .r9, .r10, .r12, .r15] &&
    w234.S2.reg .rcx == some (.bin .add .W64 (.reg .rcx) (.lit 1)) &&
    w234.S2.reg .rdx == some (.bin .add .W64 (.lit 18446744073709551608) (.reg .rdx)) &&
    w234.S2.reg .rsp == some (.ptr 0 16) && w234.S2.reg .r8 == some (.reg .rdi) &&
    w234.S2.reg .r11 == some (.ite (.not (.cmp .ult .W64 (.reg .r11) (.reg .rdi))) (.reg .rdi) (.reg .r11)) &&
    w234.S2.reg .r13 == some (.ptr 0 32) && w234.S2.reg .r14 == some (.ptr 0 36) && w234.S2.mem == [] &&
    w234.S2.regions == [288, 8]) = true := by
  decide +kernel

end

end X86.Pilot.ToBytesWalksA
