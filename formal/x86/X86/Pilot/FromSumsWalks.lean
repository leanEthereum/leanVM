module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.From_sums_9778c5b9
public meta import X86.Code.F.From_sums_9778c5b9
public meta import X86.Sym

/-!
# The walks of `DeferredBytecodeClaim::from_sums`

Region 0 is the frame, 88 bytes from 80 below the return address: the callees' return slot, the `eq` table's `Vec`
at 8, the pushes of RBX, R12, R13, R14, R15, RBP from 32, the return address at 80. Region 1 is the point's `Vec`
(RSI at the entry, R14 after), region 2 the output (RBX). `w0` runs from the entry to `eq_table_serial` (or the
length check's `ud2`), `w19` from its return to `field::dot`, `w25` from that return to `free` (or, for a zero
capacity, the return), `w31` from `free`'s return to the return.
-/

namespace X86.Pilot.FromSums

open X86 X86.Sym X86.Code.F.From_sums_9778c5b9

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def S0 : SState := (init [88, 24] [(.rsp, .ptr 0 80)]).withAlias (.reg .rsi) 1 0
def S19 : SState := init [88] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 8)]
def S25 : SState := ((init [88, 24, 40] [(.rsp, .ptr 0 8), (.rbp, .ptr 0 8)]).withAlias (.reg .r14) 1 0).withAlias
  (.reg .rbx) 2 0

sym_walk w0 := run code jumps [] 0 S0
sym_walk w19 := run code jumps [] 19 S19
sym_walk w25 := run code jumps [] 25 S25
sym_walk w31 := run code jumps [] 31 S25

/-- The length check's trap: `point.len() ≤ 9`. -/
def cLen : SBool := .or (.cmp .ult .W64 (.load 1 16 8) (.lit 9)) (.cmp .eq .W64 (.load 1 16 8) (.lit 9))

/-- The pushed registers' slots. -/
def pops : List (Reg64 × Nat) := [(.rbx, 32), (.r12, 40), (.r13, 48), (.r14, 56), (.r15, 64), (.rbp, 72)]

theorem w0_ok : (keeps w0.S1 [.r13] && w0.S1.reg .rbx == some (.reg .rdi) &&
    w0.S1.reg .rdx == some (.lit 10) && w0.S1.reg .rsi == some (.load 1 8 8) && w0.S1.reg .rdi == some (.ptr 0 8) &&
    w0.S1.reg .rbp == some (.ptr 0 8) && w0.S1.reg .rsp == some (.ptr 0 0) && w0.S1.reg .r12 == some (.reg .rdx) &&
    w0.S1.reg .r14 == some (.reg .rsi) && w0.S1.reg .r15 == some (.reg .rcx) &&
    loadSym w0.S1.mem 0 32 8 == .reg .rbx &&
    loadSym w0.S1.mem 0 40 8 == .reg .r12 && loadSym w0.S1.mem 0 48 8 == .reg .r13 &&
    loadSym w0.S1.mem 0 56 8 == .reg .r14 && loadSym w0.S1.mem 0 64 8 == .reg .r15 &&
    loadSym w0.S1.mem 0 72 8 == .reg .rbp && loadSym w0.S1.mem 0 80 8 == .load 0 80 8 &&
    writesWithin w0.S1 [(0, 0, 8), (0, 32, 80)] && w0.S1.regions == [88, 24]) = true := by
  decide +kernel

theorem w19_ok : (keeps w19.S0 [.rbx, .r12, .r14, .r15] &&
    w19.S0.reg .rcx == some (.reg .r15) && w19.S0.reg .rdx == some (.reg .r12) &&
    w19.S0.reg .rsi == some (.load 0 24 8) && w19.S0.reg .rdi == some (.load 0 16 8) &&
    w19.S0.reg .rbp == some (.ptr 0 8) && w19.S0.reg .rsp == some (.ptr 0 0) &&
    w19.S0.reg .r13 == some (.load 0 16 8) && writesWithin w19.S0 [(0, 0, 8)] && w19.S0.regions == [88]) = true := by
  decide +kernel

/-- The capacity test: zero skips `free`. -/
def cCap : SBool := .cmp .eq .W64 (.load 0 8 8) (.lit 0)

theorem w25_ok : (keeps w25.S1 [.rbx, .r13, .r14] && w25.S1.reg .rdi == some (.reg .r13) &&
    w25.S1.reg .rbp == some (.ptr 0 8) && w25.S1.reg .rsp == some (.ptr 0 0) && w25.S1.reg .r12 == some (.reg .rdx) &&
    w25.S1.reg .r15 == some (.reg .rax) && writesWithin w25.S1 [(0, 0, 8)] && w25.S1.regions == [88, 24, 40]) =
    true := by
  decide +kernel

theorem w31_ok : (w31.S0.reg .rsp == some (.ptr 0 88) && popsOk w31.S0 0 pops &&
    loadSym w31.S0.mem 2 32 8 == .reg .r12 && loadSym w31.S0.mem 2 24 8 == .reg .r15 &&
    loadSym w31.S0.mem 2 8 8 == .load 1 8 8 && loadSym w31.S0.mem 2 0 8 == .load 1 0 8 &&
    loadSym w31.S0.mem 2 16 8 == .load 1 16 8 && writesWithin w31.S0 [(2, 0, 40)] &&
    w31.S0.regions == [88, 24, 40]) = true := by
  decide +kernel

end

end X86.Pilot.FromSums
