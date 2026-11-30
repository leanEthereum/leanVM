module

public import X86.Spec.CallStep
public import X86.Code.F.Spec_extend_with_c4986e68
public meta import X86.Code.F.Spec_extend_with_c4986e68
public meta import X86.Sym

/-!
# `Vec<F128>::spec_extend_with`: the walks

From the entry to the return (`n = 0`), `grow_amortized`'s call or the fill loop's head (`wA`); back from
`grow_amortized` to its `ud2` or the loop's head (`wG`); one turn of the loop, back to its head or to the return
(`wL`). The frame from the callee's return address up is region 0 (40 bytes), the header region 1, the turn's
16-byte slot region 2 (RAX at its offset 8).
-/

namespace X86.Pilot.SpecExtendWith

open X86.Sym X86.Code.F.Spec_extend_with_c4986e68

@[expose] public section

def SA : SState := init [40, 24] [(.rsp, .ptr 0 32), (.rdi, .ptr 1 0)]
def SB : SState := init [40, 24] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]
def SL : SState := (init [40, 24, 16] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]).withAlias (.reg .rax) 2 8

sym_walk wA := run code jumps [21] 0 SA
sym_walk wG := run code jumps [21] 40 SB
sym_walk wL := run code jumps [21] 21 SL

/-- `8 + (16 len + ptr)`, the first slot's second word. -/
def endS : Sym := .bin .add .W64 (.lit 8) (.bin .add .W64 (.bin .shl .W64 (.load 1 16 8) (.lit 4)) (.load 1 8 8))
/-- `cap - len`. -/
def dS : Sym := .bin .sub .W64 (.load 1 0 8) (.load 1 16 8)
/-- `n > cap - len`, unsigned. -/
def grC : SBool := .and (.not (.cmp .ult .W64 (.reg .rsi) dS)) (.not (.cmp .eq .W64 (.reg .rsi) dS))

def kept3 : List Reg64 := [.rbp, .r12, .r13]

/-- The frame's words as the entry walk writes them. -/
def frameOk (S : SState) : Bool :=
  loadSym S.mem 0 8 8 == .reg .rbx && loadSym S.mem 0 16 8 == .reg .r14 && loadSym S.mem 0 24 8 == .reg .r15 &&
    loadSym S.mem 0 32 8 == .load 0 32 8

theorem wA0_ok : (wA.S0.reg .rsp == some (.ptr 0 40) && popsOk wA.S0 0 [] && writesWithin wA.S0 [(0, 8, 32)] &&
    wA.S0.regions == [40, 24]) = true := by decide +kernel

theorem wA1_ok : (wA.S1.reg .rdi == some (.ptr 1 0) && wA.S1.reg .rsi == some (.load 1 16 8) &&
    wA.S1.reg .rdx == some (.reg .rsi) && wA.S1.reg .rcx == some (.lit 8) && wA.S1.reg .r8 == some (.lit 16) &&
    wA.S1.reg .rsp == some (.ptr 0 0) && wA.S1.reg .rbx == some (.ptr 1 0) && wA.S1.reg .r14 == some (.reg .rsi) &&
    wA.S1.reg .r15 == some (.reg .rdx) && kept3.all (fun q => wA.S1.reg q == some (.reg q)) && frameOk wA.S1 &&
    writesWithin wA.S1 [(0, 0, 32)] && wA.S1.regions == [40, 24]) = true := by decide +kernel

/-- The registers at the loop's head, first entered. -/
def at21 (S : SState) (r14 r15 : Sym) : Bool :=
  S.reg .rax == some endS && S.reg .rcx == some r14 && S.reg .rsi == some (.load 1 16 8) &&
    S.reg .rsp == some (.ptr 0 8) && S.reg .rbx == some (.ptr 1 0) && S.reg .r14 == some r14 &&
    S.reg .r15 == some r15 && kept3.all (fun q => S.reg q == some (.reg q)) && S.regions == [40, 24]

theorem wA2_ok : (at21 wA.S2 (.reg .rsi) (.reg .rdx) && frameOk wA.S2 && writesWithin wA.S2 [(0, 8, 32)]) = true := by
  decide +kernel

theorem wG_ok : (at21 wG.S1 (.reg .r14) (.reg .r15) && writesWithin wG.S1 []) = true := by decide +kernel

theorem wL0_ok : (wL.S0.reg .rax == some (.bin .add .W64 (.lit 16) (.reg .rax)) &&
    wL.S0.reg .rcx == some (.bin .sub .W64 (.reg .rcx) (.lit 1)) &&
    wL.S0.reg .rsi == some (.reg .rsi) && wL.S0.reg .rsp == some (.ptr 0 8) && wL.S0.reg .rbx == some (.ptr 1 0) &&
    wL.S0.reg .r14 == some (.reg .r14) && wL.S0.reg .r15 == some (.reg .r15) &&
    kept3.all (fun q => wL.S0.reg q == some (.reg q)) && loadSym wL.S0.mem 2 0 8 == .reg .r15 &&
    loadSym wL.S0.mem 2 8 8 == .lit 0 && writesWithin wL.S0 [(2, 0, 16)] && wL.S0.regions == [40, 24, 16]) = true := by
  decide +kernel

theorem wL1_ok : (wL.S1.reg .rsp == some (.ptr 0 40) && popsOk wL.S1 0 [(.rbx, 8), (.r14, 16), (.r15, 24)] &&
    loadSym wL.S1.mem 1 16 8 == .bin .add .W64 (.reg .r14) (.reg .rsi) && loadSym wL.S1.mem 2 0 8 == .reg .r15 &&
    loadSym wL.S1.mem 2 8 8 == .lit 0 && writesWithin wL.S1 [(1, 16, 24), (2, 0, 16)] &&
    wL.S1.regions == [40, 24, 16]) = true := by decide +kernel

end

end X86.Pilot.SpecExtendWith
