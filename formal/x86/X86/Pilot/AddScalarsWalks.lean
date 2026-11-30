module

public import X86.Pilot.AddScalarWalks
public import X86.Code.F.Add_scalars_7c6020c4
public meta import X86.Code.F.Add_scalars_7c6020c4
public meta import X86.Sym

/-!
# `ProverState::add_scalars`: walks

The entry (to the loop's head 10, or the return when `xs` is empty); the head to the call of `add_scalar`; back from
it (17) to the head or through the pops to the return. Frame region 0: the pushes and the return address (32 bytes
from the last push), or 40 from the call's return slot; region 1 the element.
-/

namespace X86.Pilot.AddScalarsWalks

open X86.Sym X86.Code.F.Add_scalars_7c6020c4 X86.Pilot.AddScalarWalks

@[expose] public section

def S0 : SState := init [32] [(.rsp, .ptr 0 24)]
def SL : SState := init [40, 16] [(.rsp, .ptr 0 8), (.rsi, .ptr 1 0)]
def SR : SState := init [32] [(.rsp, .ptr 0 0)]

sym_walk w0 := run code jumps [10] 0 S0
sym_walk wL := run code jumps [10] 10 SL
sym_walk wR := run code jumps [10] 17 SR

def pops : List (Reg64 × Nat) := [(.rbx, 0), (.r14, 8), (.r15, 16)]

def endS : Sym := .bin .add .W64 (.reg .rsi) (.bin .shl .W64 (.reg .rdx) (.lit 4))

theorem w0_ok : (keeps w0.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] && w0.S0.reg .rsp == some (.ptr 0 32) &&
    w0.S0.mem == [] && keeps w0.S1 [.rbp, .rsi, .r12, .r13] && w0.S1.reg .rbx == some endS &&
    w0.S1.reg .r14 == some (.reg .rdi) && w0.S1.reg .rsp == some (.ptr 0 0) &&
    loadSym w0.S1.mem 0 0 8 == .reg .rbx && loadSym w0.S1.mem 0 8 8 == .reg .r14 &&
    loadSym w0.S1.mem 0 16 8 == .reg .r15 && writesWithin w0.S1 [(0, 0, 24)] && w0.S1.regions == [32]) = true := by
  decide +kernel

theorem wL_ok : (keeps wL.S0 [.rbx, .rbp, .r12, .r13, .r14] && wL.S0.reg .rdi == some (.reg .r14) &&
    wL.S0.reg .rsi == some (.load 1 0 8) && wL.S0.reg .rdx == some (.load 1 8 8) &&
    wL.S0.reg .r15 == some (.ptr 1 16) && wL.S0.reg .rsp == some (.ptr 0 0) &&
    loadSym wL.S0.mem 0 0 8 == .retAddr && writesWithin wL.S0 [(0, 0, 8)] && wL.S0.regions == [40, 16]) = true := by
  decide +kernel

theorem wR_ok : (keeps wR.S0 [.rbx, .rbp, .r12, .r13, .r14, .r15] && wR.S0.reg .rsi == some (.reg .r15) &&
    wR.S0.reg .rsp == some (.ptr 0 0) && wR.S0.mem == [] && popsOk wR.S1 0 pops &&
    wR.S1.reg .rsp == some (.ptr 0 32) && wR.S1.mem == []) = true := by
  decide +kernel

theorem w0_ww : writesWithin w0.S0 [] = true := by decide +kernel
theorem wR_ww : writesWithin wR.S0 [] = true ∧ writesWithin wR.S1 [] = true := by decide +kernel

end

end X86.Pilot.AddScalarsWalks
