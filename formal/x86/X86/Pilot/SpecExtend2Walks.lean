module

public import X86.Spec.CallStep
public import X86.Code.F.Spec_extend_a429291e
public meta import X86.Code.F.Spec_extend_a429291e
public meta import X86.Sym

/-!
# `Vec<F128>::spec_extend` from a slice: the walks

From the entry to `reserve`'s call (`wA`); back from `reserve` to the return (no bytes) or `memcpy`'s call (`wB`);
back from `memcpy` to the return (`wC`). The frame from the callees' return address up is region 0 (56 bytes), the
vector's header region 1.
-/

namespace X86.Pilot.SpecExtend2

open X86.Sym X86.Code.F.Spec_extend_a429291e

@[expose] public section

def SA : SState := init [56, 24] [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0)]
def SB : SState := init [56, 24] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

sym_walk wA := run code jumps [] 0 SA
sym_walk wB := run code jumps [] 14 SB
sym_walk wC := run code jumps [] 23 SB

/-- `end - start`. -/
def bS : Sym := .bin .sub .W64 (.reg .rdx) (.reg .rsi)
/-- `(end - start) >> 4`, the element count. -/
def nS : Sym := .bin .shr .W64 bS (.lit 4)

def pops : List (Reg64 × Nat) := [(.rbx, 8), (.r12, 16), (.r13, 24), (.r14, 32), (.r15, 40)]

theorem wA_ok : (wA.S0.reg .rdi == some (.ptr 1 0) && wA.S0.reg .rsi == some nS && wA.S0.reg .rsp == some (.ptr 0 0) &&
    wA.S0.reg .rbx == some (.ptr 1 0) && wA.S0.reg .r12 == some (.reg .rsi) && wA.S0.reg .r13 == some (.reg .r13) &&
    wA.S0.reg .r14 == some nS && wA.S0.reg .r15 == some (.reg .rdx) && wA.S0.reg .rbp == some (.reg .rbp) &&
    loadSym wA.S0.mem 0 8 8 == .reg .rbx && loadSym wA.S0.mem 0 16 8 == .reg .r12 &&
    loadSym wA.S0.mem 0 24 8 == .reg .r13 && loadSym wA.S0.mem 0 32 8 == .reg .r14 &&
    loadSym wA.S0.mem 0 40 8 == .reg .r15 && loadSym wA.S0.mem 0 48 8 == .load 0 48 8 &&
    writesWithin wA.S0 [(0, 0, 48)] && wA.S0.regions == [56, 24]) = true := by decide +kernel

theorem wB_ok : (wB.S0.reg .rsp == some (.ptr 0 56) && popsOk wB.S0 0 pops &&
    loadSym wB.S0.mem 1 16 8 == .bin .add .W64 (.reg .r14) (.load 1 16 8) &&
    writesWithin wB.S0 [(1, 16, 24)] && wB.S0.regions == [56, 24] &&
    wB.S1.reg .rdi == some (.bin .add .W64 (.load 1 8 8) (.bin .shl .W64 (.load 1 16 8) (.lit 4))) &&
    wB.S1.reg .rsi == some (.reg .r12) && wB.S1.reg .rdx == some (.bin .sub .W64 (.reg .r15) (.reg .r12)) &&
    wB.S1.reg .rsp == some (.ptr 0 0) && wB.S1.reg .rbx == some (.ptr 1 0) && wB.S1.reg .r12 == some (.reg .r12) &&
    wB.S1.reg .r13 == some (.load 1 16 8) && wB.S1.reg .r14 == some (.reg .r14) &&
    wB.S1.reg .rbp == some (.reg .rbp) && writesWithin wB.S1 [(0, 0, 8)] && wB.S1.regions == [56, 24]) = true := by
  decide +kernel

theorem wC_ok : (wC.S0.reg .rsp == some (.ptr 0 56) && popsOk wC.S0 0 pops &&
    loadSym wC.S0.mem 1 16 8 == .bin .add .W64 (.reg .r14) (.reg .r13) &&
    writesWithin wC.S0 [(1, 16, 24)] && wC.S0.regions == [56, 24]) = true := by decide +kernel

end

end X86.Pilot.SpecExtend2
