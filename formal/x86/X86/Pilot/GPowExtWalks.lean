module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Extend_3632611c
public meta import X86.Code.F.Extend_3632611c
public meta import X86.Sym

/-!
# The walks of `GPow::extend` (`Extend_2`)

Written by `scripts/walkgen.py Extend_2`: a draft for a pilot's walks module. Walk `wI` starts at directive `I`; the
cuts are the loop heads, the divisions, the frame's restores and joins. Region 0 is the stack: 56 bytes up to the
return address's end, RSP at its offset in each walk. Further regions are the aliases each walk's accesses need.
-/

namespace X86.Pilot.GPowExtWalks

open X86.Sym X86.Code.F.Extend_3632611c

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry; regions 1 at `.reg .rdi`. -/
def S0 : SState := (init [56, 24] [(.rsp, .ptr 0 48)]).withAlias (.reg .rdi) 1 0
/-- Walk `w22` from directive 22, `leaq 56(%rbx), %r15`. -/
def S22 : SState := init [56] [(.rsp, .ptr 0 8)]
/-- Walk `w23` from directive 23, `.LExtend_3632611c_5:`; regions 1 at `.reg .rbx`, 2 at `.bin .add .W64 (.load 1 8 8)
(.bin .mul .W64 (.bin .add .W64 (.reg .r14) (.lit 1)) (.lit 8))` -16 (8 bytes), 3 at `.bin .add .W64 (.load 1 8 8) (.bin
.mul .W64 (.reg .r14) (.lit 8))`. -/
def S23 : SState := (((init [56, 24, 8, 8] [(.rsp, .ptr 0 8)]).withAlias (.reg .rbx) 1 0).withAlias (.bin .add .W64
    (.load 1 8 8) (.bin .mul .W64 (.bin .add .W64 (.reg .r14) (.lit 1)) (.lit 8))) 2 16).withAlias (.bin .add .W64
    (.load 1 8 8) (.bin .mul .W64 (.reg .r14) (.lit 8))) 3 0
/-- Walk `w43` from directive 43, `.LExtend_3632611c_8:`. -/
def S43 : SState := init [56] [(.rsp, .ptr 0 8)]

sym_walk w0 := run code jumps [23] 0 S0
sym_walk w22 := run code jumps [23] 22 S22
sym_walk w23 := run code jumps [23] 23 S23
sym_walk w43 := run code jumps [23] 43 S43

theorem w0_ok : (csOk w0.S0 && keeps w0.S0 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w0.S0.reg .rsp == some (.ptr 0 8) && loadSym w0.S0.mem 0 8 8 == .reg .rbx &&
    loadSym w0.S0.mem 0 16 8 == .reg .r12 && loadSym w0.S0.mem 0 24 8 == .reg .r13 &&
    loadSym w0.S0.mem 0 32 8 == .reg .r14 && loadSym w0.S0.mem 0 40 8 == .reg .r15 &&
    writesWithin w0.S0 [(0, 8, 48)] && w0.S0.regions == [56, 24] &&
    keeps w0.S1 [.rax, .rcx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r13, .r15] &&
    w0.S1.reg .rbx == some (.reg .rdi) &&
    w0.S1.reg .rsi == some (.bin .sub .W64 (.bin .add .W64 (.reg .rsi) (.lit 1)) (.load 1 16 8)) &&
    w0.S1.reg .rsp == some (.ptr 0 0) && w0.S1.reg .r12 == some (.bin .add .W64 (.reg .rsi) (.lit 1)) &&
    w0.S1.reg .r14 == some (.load 1 16 8) && loadSym w0.S1.mem 0 0 8 == .retAddr &&
    loadSym w0.S1.mem 0 8 8 == .reg .rbx && loadSym w0.S1.mem 0 16 8 == .reg .r12 &&
    loadSym w0.S1.mem 0 24 8 == .reg .r13 && loadSym w0.S1.mem 0 32 8 == .reg .r14 &&
    loadSym w0.S1.mem 0 40 8 == .reg .r15 && writesWithin w0.S1 [(0, 0, 48)] && w0.S1.regions == [56, 24] &&
    csOk w0.S2 && keeps w0.S2 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w0.S2.reg .rsp == some (.ptr 0 56) && loadSym w0.S2.mem 0 8 8 == .reg .rbx &&
    loadSym w0.S2.mem 0 16 8 == .reg .r12 && loadSym w0.S2.mem 0 24 8 == .reg .r13 &&
    loadSym w0.S2.mem 0 32 8 == .reg .r14 && loadSym w0.S2.mem 0 40 8 == .reg .r15 &&
    writesWithin w0.S2 [(0, 8, 48)] && w0.S2.regions == [56, 24] && csOk w0.S3 &&
    keeps w0.S3 [.rax, .rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w0.S3.reg .rsp == some (.ptr 0 56) &&
    loadSym w0.S3.mem 1 16 8 == .bin .add .W64 (.reg .rsi) (.lit 1) && loadSym w0.S3.mem 0 8 8 == .reg .rbx &&
    loadSym w0.S3.mem 0 16 8 == .reg .r12 && loadSym w0.S3.mem 0 24 8 == .reg .r13 &&
    loadSym w0.S3.mem 0 32 8 == .reg .r14 && loadSym w0.S3.mem 0 40 8 == .reg .r15 &&
    writesWithin w0.S3 [(0, 8, 48), (1, 16, 24)] && w0.S3.regions == [56, 24]) = true := by
  decide +kernel

theorem w22_ok : (keeps w22.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14] &&
    w22.S0.reg .rsp == some (.ptr 0 8) && w22.S0.reg .r15 == some (.bin .add .W64 (.reg .rbx) (.lit 56)) &&
    w22.S0.mem == [] && w22.S0.regions == [56]) = true := by
  decide +kernel

theorem w23_ok : (csOk w23.S0 && keeps w23.S0 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w23.S0.reg .rax == some (.load 1 16 8) &&
    w23.S0.reg .rcx == some (.bin .add .W64 (.reg .r14) (.lit 18446744073709551615)) &&
    w23.S0.reg .rsp == some (.ptr 0 8) && w23.S0.mem == [] && w23.S0.regions == [56, 24, 8, 8] && csOk w23.S1 &&
    keeps w23.S1 [.rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w23.S1.reg .rax == some (.load 1 16 8) &&
    w23.S1.reg .rcx == some (.bin .add .W64 (.reg .r14) (.lit 18446744073709551615)) &&
    w23.S1.reg .rsp == some (.ptr 0 8) && w23.S1.mem == [] && w23.S1.regions == [56, 24, 8, 8] &&
    keeps w23.S2 [.rbx, .rdx, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r15] &&
    w23.S2.reg .rax == some (.load 1 8 8) && w23.S2.reg .rcx == some (.bin .add .W64 (.load 2 0 8) (.load 2 0 8)) &&
w23.S2.reg .rsi == some (.bin .xor .W64 (.bin .and .W32 (.bin .sar .W64 (.load 2 0 8) (.lit 63)) (.lit 27)) (.bin .add
      .W64 (.load 2 0 8) (.load 2 0 8))) && w23.S2.reg .rsp == some (.ptr 0 8) &&
    w23.S2.reg .r13 == some (.bin .add .W64 (.reg .r14) (.lit 1)) &&
    w23.S2.reg .r14 == some (.bin .add .W64 (.reg .r14) (.lit 1)) &&
loadSym w23.S2.mem 3 0 8 == .bin .xor .W64 (.bin .and .W32 (.bin .sar .W64 (.load 2 0 8) (.lit 63)) (.lit 27)) (.bin
      .add .W64 (.load 2 0 8) (.load 2 0 8)) && writesWithin w23.S2 [(3, 0, 8)] &&
    w23.S2.regions == [56, 24, 8, 8] && keeps w23.S3 [.rdx, .rdi, .rbp, .r8, .r9, .r10, .r11] &&
    w23.S3.reg .rax == some (.load 1 8 8) && w23.S3.reg .rbx == some (.load 0 8 8) &&
    w23.S3.reg .rcx == some (.bin .add .W64 (.load 2 0 8) (.load 2 0 8)) &&
w23.S3.reg .rsi == some (.bin .xor .W64 (.bin .and .W32 (.bin .sar .W64 (.load 2 0 8) (.lit 63)) (.lit 27)) (.bin .add
      .W64 (.load 2 0 8) (.load 2 0 8))) && w23.S3.reg .rsp == some (.ptr 0 56) &&
    w23.S3.reg .r12 == some (.load 0 16 8) && w23.S3.reg .r13 == some (.load 0 24 8) &&
    w23.S3.reg .r14 == some (.load 0 32 8) && w23.S3.reg .r15 == some (.load 0 40 8) &&
loadSym w23.S3.mem 3 0 8 == .bin .xor .W64 (.bin .and .W32 (.bin .sar .W64 (.load 2 0 8) (.lit 63)) (.lit 27)) (.bin
      .add .W64 (.load 2 0 8) (.load 2 0 8)) && writesWithin w23.S3 [(3, 0, 8)] &&
    w23.S3.regions == [56, 24, 8, 8] && keeps w23.S4 [.rbx, .rbp, .r8, .r9, .r10, .r11, .r12, .r14, .r15] &&
    w23.S4.reg .rax == some (.load 1 8 8) && w23.S4.reg .rcx == some (.bin .add .W64 (.load 2 0 8) (.load 2 0 8)) &&
    w23.S4.reg .rdx == some (.un .trunc .W32 (.reg .r14)) &&
w23.S4.reg .rsi == some (.bin .xor .W64 (.bin .and .W32 (.bin .sar .W64 (.load 2 0 8) (.lit 63)) (.lit 27)) (.bin .add
      .W64 (.load 2 0 8) (.load 2 0 8))) && w23.S4.reg .rdi == some (.reg .r15) &&
    w23.S4.reg .rsp == some (.ptr 0 0) && w23.S4.reg .r13 == some (.bin .add .W64 (.reg .r14) (.lit 1)) &&
    loadSym w23.S4.mem 0 0 8 == .retAddr &&
loadSym w23.S4.mem 3 0 8 == .bin .xor .W64 (.bin .and .W32 (.bin .sar .W64 (.load 2 0 8) (.lit 63)) (.lit 27)) (.bin
      .add .W64 (.load 2 0 8) (.load 2 0 8)) && writesWithin w23.S4 [(0, 0, 8), (3, 0, 8)] &&
    w23.S4.regions == [56, 24, 8, 8]) = true := by
  decide +kernel

theorem w43_ok : (keeps w43.S0 [.rax, .rbx, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r15] &&
    w43.S0.reg .rsp == some (.ptr 0 8) && w43.S0.reg .r14 == some (.reg .r13) && w43.S0.mem == [] &&
    w43.S0.regions == [56] && keeps w43.S1 [.rax, .rcx, .rdx, .rsi, .rdi, .rbp, .r8, .r9, .r10, .r11] &&
    w43.S1.reg .rbx == some (.load 0 8 8) && w43.S1.reg .rsp == some (.ptr 0 56) &&
    w43.S1.reg .r12 == some (.load 0 16 8) && w43.S1.reg .r13 == some (.load 0 24 8) &&
    w43.S1.reg .r14 == some (.load 0 32 8) && w43.S1.reg .r15 == some (.load 0 40 8) && w43.S1.mem == [] &&
    w43.S1.regions == [56]) = true := by
  decide +kernel

/-- The pops of the exits. -/
def pops : List (Reg64 × Nat) := [(.rbx, 8), (.r12, 16), (.r13, 24), (.r14, 32), (.r15, 40)]

theorem w23S3_pops : popsOk w23.S3 0 pops = true := by
  decide +kernel

theorem w43S1_pops : popsOk w43.S1 0 pops = true := by
  decide +kernel

theorem w0S2_lim : writesWithin w0.S2 [(0, 8, 48), (1, 16, 24)] = true := by
  decide +kernel

end

end X86.Pilot.GPowExtWalks
