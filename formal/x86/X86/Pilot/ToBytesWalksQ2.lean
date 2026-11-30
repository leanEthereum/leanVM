module

public import X86.Pilot.ToBytesWalksA
public meta import X86.Pilot.ToBytesWalksA
public meta import X86.Code.F.To_bytes
public meta import X86.Sym

/-!
# The walks of `write_phase`'s positions and header
-/

namespace X86.Pilot.ToBytesWalksA

open X86.Sym X86.Code.F.To_bytes

@[expose] public section

/-- Walk `w251` from directive 251, `.LTo_bytes_46:`. -/
def S251 : SState := (init [288] [(.r13, .ptr 0 32), (.r14, .ptr 0 36), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w265` from directive 265, `xorl %r15d, %r15d`. -/
def S265 : SState := (init [288] [(.r13, .ptr 0 32), (.r14, .ptr 0 120), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w266` from directive 266, `.LTo_bytes_47:`; regions 1 at `.bin .add .W64 (.reg .rbx) (.reg .r15)`. -/
def S266 : SState := ((init [288, 56] [(.r13, .ptr 0 32), (.r14, .ptr 0 120), (.rsp, .ptr 0 16)]).withAlign 0
    4).withAlias (.bin .add .W64 (.reg .rbx) (.reg .r15)) 1 0
/-- Walk `w281` from directive 281, `addq $56, %r15`. -/
def S281 : SState := (init [288] [(.r13, .ptr 0 32), (.r14, .ptr 0 120), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w284` from directive 284, `movq 80(%rsp), %rax`. -/
def S284 : SState := (init [288] [(.r13, .ptr 0 32), (.r14, .ptr 0 120), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w290` from directive 290, `movq 184(%rsp), %r15`. -/
def S290 : SState := (init [288] [(.r13, .ptr 0 32), (.r14, .ptr 0 120), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w296` from directive 296, `subq 56(%rsp), %r15`. -/
def S296 : SState := (init [288] [(.r13, .ptr 0 32), (.r14, .ptr 0 120), (.rsp, .ptr 0 16)]).withAlign 0 4
/-- Walk `w310` from directive 310, `movq 56(%rsp), %rcx`. -/
def S310 : SState := (init [288] [(.r13, .ptr 0 32), (.r14, .ptr 0 120), (.rsp, .ptr 0 16)]).withAlign 0 4

sym_walk w251 := run code jumps cuts 251 S251
sym_walk w265 := run code jumps cuts 265 S265
sym_walk w266 := run code jumps cuts 266 S266
sym_walk w281 := run code jumps cuts 281 S281
sym_walk w284 := run code jumps cuts 284 S284
sym_walk w290 := run code jumps cuts 290 S290
sym_walk w296 := run code jumps cuts 296 S296
sym_walk w310 := run code jumps cuts 310 S310

/-- The binary's `u32` conversion, its fallback in a register. -/
def cvtR (x : Sym) (r : Reg64) : Sym :=
  .ite (.not (.cmp .eq .W64 (.bin .and .W64 (.bin .shr .W64 x (.lit 32)) (.bin .shr .W64 x (.lit 32))) (.lit 0)))
    (.reg r) (.bin .shl .W64 x (.lit 32))

theorem w251_ok : (keeps w251.S0 [.rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w251.S0.reg .rax == some (.load 0 104 8) && w251.S0.reg .rdx == some (.ptr 0 36) &&
    w251.S0.reg .rsi == some (.ptr 0 32) && w251.S0.reg .rdi == some (.ptr 0 120) &&
    w251.S0.reg .rsp == some (.ptr 0 8) && w251.S0.reg .r13 == some (.ptr 0 32) &&
    w251.S0.reg .r14 == some (.ptr 0 120) && loadSym w251.S0.mem 0 8 8 == .retAddr &&
    loadSym w251.S0.mem 0 32 4 == .un .trunc .W32 (.load 0 104 8) &&
    loadSym w251.S0.mem 0 112 8 == .bin .add .W64 (.reg .r10) (.bin .mul .W64 (.reg .r9) (.lit 8)) &&
    loadSym w251.S0.mem 0 80 8 == .reg .r10 && loadSym w251.S0.mem 0 88 8 == .reg .r9 &&
    loadSym w251.S0.mem 0 72 8 == .reg .r11 &&
    writesWithin w251.S0 [(0, 8, 16), (0, 32, 36), (0, 72, 96), (0, 112, 120)] &&
    w251.S0.regions == [288]) = true := by
  decide +kernel

theorem w265_ok : (keeps w265.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12] &&
    w265.S0.reg .rsp == some (.ptr 0 16) && w265.S0.reg .r13 == some (.ptr 0 32) &&
    w265.S0.reg .r14 == some (.ptr 0 120) && w265.S0.reg .r15 == some (.lit 0) && w265.S0.mem == [] &&
    w265.S0.regions == [288]) = true := by
  decide +kernel

theorem w266_ok : (keeps w266.S0 [.rbx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
w266.S0.reg .rax == some (.ite (.not (.cmp .eq .W64 (.bin .and .W64 (.bin .shr .W64 (.load 1 48 8) (.lit 32)) (.bin
      .shr .W64 (.load 1 48 8) (.lit 32))) (.lit 0))) (.reg .rbp) (.bin .shl .W64 (.load 1 48 8) (.lit 32))) &&
    w266.S0.reg .rcx == some (.bin .shr .W64 (.load 1 48 8) (.lit 32)) && w266.S0.reg .rsp == some (.ptr 0 16) &&
    w266.S0.reg .r13 == some (.ptr 0 32) && w266.S0.reg .r14 == some (.ptr 0 120) && w266.S0.mem == [] &&
    w266.S0.regions == [288, 56] && keeps w266.S1 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w266.S1.reg .rcx == some (.bin .shr .W64 (.load 1 48 8) (.lit 32)) && w266.S1.reg .rdx == some (.ptr 0 36) &&
    w266.S1.reg .rsi == some (.ptr 0 32) && w266.S1.reg .rdi == some (.ptr 0 120) &&
    w266.S1.reg .rsp == some (.ptr 0 8) && w266.S1.reg .r13 == some (.ptr 0 32) &&
    w266.S1.reg .r14 == some (.ptr 0 120) && loadSym w266.S1.mem 0 8 8 == .retAddr &&
    loadSym w266.S1.mem 0 32 4 == .un .trunc .W32 (.bin .shr .W64 (cvtR (.load 1 48 8) .rbp) (.lit 32)) &&
    writesWithin w266.S1 [(0, 8, 16), (0, 32, 36)] && w266.S1.regions == [288, 56]) = true := by
  decide +kernel

theorem w281_ok : (keeps w281.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12] &&
    w281.S0.reg .rsp == some (.ptr 0 16) && w281.S0.reg .r13 == some (.ptr 0 32) &&
    w281.S0.reg .r14 == some (.ptr 0 120) && w281.S0.reg .r15 == some (.bin .add .W64 (.lit 56) (.reg .r15)) &&
    w281.S0.mem == [] && w281.S0.regions == [288]) = true := by
  decide +kernel

theorem w284_ok : (keeps w284.S0 [.rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w284.S0.reg .rax == some (.load 0 96 8) && w284.S0.reg .rdx == some (.ptr 0 36) &&
    w284.S0.reg .rsi == some (.ptr 0 32) && w284.S0.reg .rdi == some (.ptr 0 120) &&
    w284.S0.reg .rsp == some (.ptr 0 8) && w284.S0.reg .r13 == some (.ptr 0 32) &&
    w284.S0.reg .r14 == some (.ptr 0 120) && loadSym w284.S0.mem 0 8 8 == .retAddr &&
    loadSym w284.S0.mem 0 32 4 == .un .trunc .W32 (.load 0 96 8) && writesWithin w284.S0 [(0, 8, 16), (0, 32, 36)] &&
    w284.S0.regions == [288]) = true := by
  decide +kernel

theorem w290_ok : (keeps w290.S0 [.rax, .rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12] &&
    w290.S0.reg .rdx == some (.ptr 0 36) && w290.S0.reg .rsi == some (.ptr 0 32) &&
    w290.S0.reg .rdi == some (.ptr 0 120) && w290.S0.reg .rsp == some (.ptr 0 8) &&
    w290.S0.reg .r13 == some (.ptr 0 32) && w290.S0.reg .r14 == some (.ptr 0 120) &&
    w290.S0.reg .r15 == some (.load 0 200 8) && loadSym w290.S0.mem 0 8 8 == .retAddr &&
    loadSym w290.S0.mem 0 32 4 == .un .trunc .W32 (.load 0 200 8) &&
    writesWithin w290.S0 [(0, 8, 16), (0, 32, 36)] && w290.S0.regions == [288]) = true := by
  decide +kernel

theorem w296_ok : (keeps w296.S0 [.rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12] &&
    w296.S0.reg .rax == some (.bin .shr .W64 (.bin .sub .W64 (.reg .r15) (.load 0 72 8)) (.lit 32)) &&
    w296.S0.reg .rsp == some (.ptr 0 16) && w296.S0.reg .r13 == some (.ptr 0 32) &&
    w296.S0.reg .r14 == some (.ptr 0 120) && w296.S0.mem == [] && w296.S0.regions == [288] &&
    keeps w296.S1 [.rbx, .rcx, .rbp, .r8, .r9, .r10, .r11, .r12] &&
    w296.S1.reg .rax == some (.bin .shr .W64 (.bin .sub .W64 (.reg .r15) (.load 0 72 8)) (.lit 32)) &&
    w296.S1.reg .rdx == some (.ptr 0 36) && w296.S1.reg .rsi == some (.ptr 0 32) &&
    w296.S1.reg .rdi == some (.ptr 0 120) && w296.S1.reg .rsp == some (.ptr 0 8) &&
    w296.S1.reg .r13 == some (.ptr 0 32) && w296.S1.reg .r14 == some (.ptr 0 120) &&
    w296.S1.reg .r15 == some (.bin .shr .W64 (cvtR (.bin .sub .W64 (.reg .r15) (.load 0 72 8)) .rbp) (.lit 32)) &&
    loadSym w296.S1.mem 0 32 4 ==
      .un .trunc .W32 (.bin .shr .W64 (cvtR (.bin .sub .W64 (.reg .r15) (.load 0 72 8)) .rbp) (.lit 32)) &&
    loadSym w296.S1.mem 0 8 8 == .retAddr && writesWithin w296.S1 [(0, 8, 16), (0, 32, 36)] &&
    w296.S1.regions == [288]) = true := by
  decide +kernel

theorem w310_ok : (keeps w310.S0 [.rbx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w310.S0.reg .rax == some (.bin .mul .W64 (.load 0 72 8) (.lit 8)) && w310.S0.reg .rcx == some (.load 0 72 8) &&
    w310.S0.reg .rdx == some (.load 0 80 8) && w310.S0.reg .rsp == some (.ptr 0 16) &&
    w310.S0.reg .r13 == some (.ptr 0 32) && w310.S0.reg .r14 == some (.ptr 0 120) &&
    loadSym w310.S0.mem 0 104 8 == .bin .mul .W64 (.load 0 72 8) (.lit 8) && writesWithin w310.S0 [(0, 104, 112)] &&
    w310.S0.regions == [288]) = true := by
  decide +kernel

end

end X86.Pilot.ToBytesWalksA
