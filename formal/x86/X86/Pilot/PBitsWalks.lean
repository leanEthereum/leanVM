module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Execute_put_bits_5c09a072
public meta import X86.Code.F.Execute_put_bits_5c09a072
public meta import X86.Sym

/-!
# `cpu::execute::put_bits`: the walks

Written by `scripts/walkgen.py Execute_put_bits`. Walk `wI` starts at directive `I`; the cut is the loop head (14).
Region 0 is the stack: 72 bytes up to the return address's end (`put`'s return slot at 0, the pushes at 8..64), RSP
at its offset in each walk.
-/

namespace X86.Pilot.PBitsWalks

open X86.Sym X86.Code.F.Execute_put_bits_5c09a072

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

/-- Walk `w0` from directive 0, the entry. -/
def S0 : SState := init [72] [(.rsp, .ptr 0 64)]
/-- Walk `w14` from directive 14, `.LExecute_put_bits_5c09a072_1:`. -/
def S14 : SState := init [72] [(.rsp, .ptr 0 8)]
/-- Walk `w27` from directive 27, `movl %ebx, %ecx`. -/
def S27 : SState := init [72] [(.rsp, .ptr 0 8)]

sym_walk w0 := run code jumps [14] 0 S0
sym_walk w14 := run code jumps [14] 14 S14
sym_walk w27 := run code jumps [14] 27 S27

theorem w0_ok : (keeps w0.S0 [.rax, .rbx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w0.S0.reg .rcx == some (.lit 0) && w0.S0.reg .rbp == some (.un .trunc .W32 (.reg .rdx)) &&
    w0.S0.reg .rsp == some (.ptr 0 8) && w0.S0.reg .r12 == some (.un .trunc .W32 (.reg .rsi)) &&
    w0.S0.reg .r13 == some (.reg .rdi) && w0.S0.reg .r14 == some (.reg .r8) && w0.S0.reg .r15 == some (.reg .rcx) &&
    loadSym w0.S0.mem 0 8 8 == .reg .rax && loadSym w0.S0.mem 0 16 8 == .reg .rbx &&
    loadSym w0.S0.mem 0 24 8 == .reg .r12 && loadSym w0.S0.mem 0 32 8 == .reg .r13 &&
    loadSym w0.S0.mem 0 40 8 == .reg .r14 && loadSym w0.S0.mem 0 48 8 == .reg .r15 &&
    loadSym w0.S0.mem 0 56 8 == .reg .rbp && writesWithin w0.S0 [(0, 8, 64)] && w0.S0.regions == [72]) = true := by
  decide +kernel

theorem w14_ok : (keeps w14.S0 [.rcx, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] && w14.S0.reg .rax == some (.lit 0) &&
    w14.S0.reg .rbx == some (.load 0 16 8) && w14.S0.reg .rbp == some (.load 0 56 8) &&
    w14.S0.reg .rsp == some (.ptr 0 72) && w14.S0.reg .r12 == some (.load 0 24 8) &&
    w14.S0.reg .r13 == some (.load 0 32 8) && w14.S0.reg .r14 == some (.load 0 40 8) &&
    w14.S0.reg .r15 == some (.load 0 48 8) && w14.S0.mem == [] && w14.S0.regions == [72] &&
    keeps w14.S1 [.rbp, .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15] &&
    w14.S1.reg .rax == some (.bin .shr .W64 (.reg .r14) (.reg .rcx)) &&
    w14.S1.reg .rbx == some (.un .trunc .W32 (.bin .add .W64 (.reg .rcx) (.lit 1))) &&
    w14.S1.reg .rcx == some (.lit 0) &&
    w14.S1.reg .rsi == some (.un .trunc .W32 (.bin .add .W64 (.reg .r12) (.reg .rcx))) &&
    w14.S1.reg .rdi == some (.reg .r13) && w14.S1.reg .rsp == some (.ptr 0 0) &&
    loadSym w14.S1.mem 0 0 8 == .retAddr && writesWithin w14.S1 [(0, 0, 8)] && w14.S1.regions == [72]) = true := by
  decide +kernel

theorem w27_ok : (csOk w27.S0 && keeps w27.S0 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w27.S0.reg .rcx == some (.un .trunc .W32 (.reg .rbx)) && w27.S0.reg .rsp == some (.ptr 0 8) &&
    w27.S0.mem == [] && w27.S0.regions == [72] && keeps w27.S1 [.rax, .rdx, .rsi, .rdi, .r8, .r9, .r10, .r11] &&
    w27.S1.reg .rbx == some (.load 0 16 8) && w27.S1.reg .rcx == some (.un .trunc .W32 (.reg .rbx)) &&
    w27.S1.reg .rbp == some (.load 0 56 8) && w27.S1.reg .rsp == some (.ptr 0 72) &&
    w27.S1.reg .r12 == some (.load 0 24 8) && w27.S1.reg .r13 == some (.load 0 32 8) &&
    w27.S1.reg .r14 == some (.load 0 40 8) && w27.S1.reg .r15 == some (.load 0 48 8) && w27.S1.mem == [] &&
    w27.S1.regions == [72]) = true := by
  decide +kernel

theorem w14_rdx : (w14.S1.reg .rdx == some (.bin .and .W32 (.ite (.not (.cmp .eq .W8 (.bin .and .W8 (.reg .rcx)
    (.lit 64)) (.lit 0))) (.bin .shr .W64 (.reg .r14) (.reg .rcx)) (.bin .shr .W64 (.reg .r15) (.reg .rcx)))
    (.lit 1))) = true := by
  decide +kernel

/-- The pops of every return. -/
def pops : List (Reg64 × Nat) := [(.rbx, 16), (.r12, 24), (.r13, 32), (.r14, 40), (.r15, 48), (.rbp, 56)]

theorem rets_ok : (popsOk w14.S0 0 pops && popsOk w27.S1 0 pops) = true := by
  decide +kernel

end

end X86.Pilot.PBitsWalks
