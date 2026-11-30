module

public import X86.Pilot.GrindFrom0
public import X86.Code.F.Add_round_poly_7884dce4
public meta import X86.Code.F.Add_round_poly_7884dce4
public meta import X86.Sym

/-!
# `ProverState::add_round_poly`: walks

The entry to the loop's head 14; the head to the call of `add_scalar`, or past it at the fixed coefficient (to 21);
from 21 to the head or the tail call of `grind`. Region 0: the call's return slot, the
pushes, the return address (56 bytes from RSP - 48 at the entry); region 1 the coefficient, at `R15 + R13`.
-/

namespace X86.Pilot.RoundPolyWalks

open X86 X86.Sym X86.Code.F.Add_round_poly_7884dce4
open X86.Pilot.GrindFrom0 (keeps)

@[expose] public section

def elS : Sym := .bin .add .W64 (.reg .r15) (.reg .r13)
/-- `16 * (CL ^ 1)` as the binary computes it. -/
def fixS : Sym :=
  .bin .shl .W32 (.un (.zext .W8) .W32 (.bin .merge .W8 (.reg .rcx) (.bin .xor .W8 (.reg .rcx) (.lit 1)))) (.lit 4)

def S0 : SState := init [56] [(.rsp, .ptr 0 48)]
def SH : SState := (init [56, 16] [(.rsp, .ptr 0 8)]).withAlias elS 1 0
def SA : SState := init [56] [(.rsp, .ptr 0 8)]

sym_walk w0 := run code jumps [14] 0 S0
sym_walk wH := run code jumps [14, 21] 14 SH
sym_walk wA := run code jumps [14] 21 SA

def pops : List (Reg64 × Nat) := [(.rbx, 8), (.r12, 16), (.r13, 24), (.r14, 32), (.r15, 40)]
def nxS : Sym := .bin .add .W64 (.lit 16) (.reg .r13)

theorem w0_ok : (w0.S0.reg .rsp == some (.ptr 0 8) && w0.S0.reg .rbx == some (.bin .shl .W64 (.reg .rdx) (.lit 4)) &&
    w0.S0.reg .r15 == some (.reg .rsi) && w0.S0.reg .r14 == some (.reg .rdi) && w0.S0.reg .r13 == some (.lit 0) &&
    w0.S0.reg .r12 == some fixS && keeps w0.S0 [.rbp] && loadSym w0.S0.mem 0 8 8 == .reg .rbx &&
    loadSym w0.S0.mem 0 16 8 == .reg .r12 && loadSym w0.S0.mem 0 24 8 == .reg .r13 &&
    loadSym w0.S0.mem 0 32 8 == .reg .r14 && loadSym w0.S0.mem 0 40 8 == .reg .r15 &&
    writesWithin w0.S0 [(0, 8, 48)] && w0.S0.regions == [56]) = true := by
  decide +kernel

theorem wH_ok : (keeps wH.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] && wH.S0.reg .rsp == some (.ptr 0 8) &&
    writesWithin wH.S0 [] &&
    wH.S1.reg .rsi == some (.load 1 0 8) && wH.S1.reg .rdx == some (.load 1 8 8) &&
    wH.S1.reg .rdi == some (.reg .r14) && wH.S1.reg .rsp == some (.ptr 0 0) &&
    keeps wH.S1 [.rbx, .rbp, .r12, .r13, .r14, .r15] && loadSym wH.S1.mem 0 0 8 == .retAddr &&
    writesWithin wH.S1 [(0, 0, 8)] && wH.S1.regions == [56, 16]) = true := by
  decide +kernel

theorem wA_ok : (wA.S0.reg .r13 == some nxS && keeps wA.S0 [.rbx, .rbp, .r12, .r14, .r15] &&
    wA.S0.reg .rsp == some (.ptr 0 8) && writesWithin wA.S0 [] &&
    popsOk wA.S1 0 pops && wA.S1.reg .rsp == some (.ptr 0 48) && wA.S1.reg .rdi == some (.reg .r14) &&
    wA.S1.reg .rsi == some (.lit 0) && writesWithin wA.S1 []) = true := by
  decide +kernel

end

end X86.Pilot.RoundPolyWalks
