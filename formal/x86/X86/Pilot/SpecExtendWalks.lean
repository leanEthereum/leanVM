module

public import X86.Spec.CallStep
public import X86.Code.F.Spec_extend_0f894c1a
public meta import X86.Code.F.Spec_extend_0f894c1a
public meta import X86.Sym

/-!
# `Vec<u8>::spec_extend` from a slice: the walks

From the entry to `grow_amortized`'s call, the return (`n = 0`) or `memcpy`'s call (`wA`); back from
`grow_amortized` to its `ud2` or `memcpy`'s call (`wG`); back from `memcpy` to the return (`wC`). The frame from the
callees' return address up is region 0 (56 bytes), the vector's header region 1.
-/

namespace X86.Pilot.SpecExtend

open X86.Sym X86.Code.F.Spec_extend_0f894c1a

@[expose] public section

def SA : SState := init [56, 24] [(.rsp, .ptr 0 48), (.rdi, .ptr 1 0)]
def SB : SState := init [56, 24] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]

sym_walk wA := run code jumps [17] 0 SA
sym_walk wG := run code jumps [17] 39 SB
sym_walk wM := run code jumps [] 17 SB
sym_walk wC := run code jumps [] 23 SB

/-- `end - begin`, the slice's length. -/
def nS : Sym := .bin .sub .W64 (.reg .rdx) (.reg .rsi)
/-- `cap - len`. -/
def dS : Sym := .bin .sub .W64 (.load 1 0 8) (.load 1 16 8)
/-- `n > cap - len`, unsigned. -/
def grC : SBool := .and (.not (.cmp .ult .W64 nS dS)) (.not (.cmp .eq .W64 nS dS))

def kept2 : List Reg64 := [.rbp, .r13]

/-- The frame's words as the entry walk writes them. -/
def frameOk (S : SState) : Bool :=
  loadSym S.mem 0 16 8 == .reg .rbx && loadSym S.mem 0 24 8 == .reg .r12 && loadSym S.mem 0 32 8 == .reg .r14 &&
    loadSym S.mem 0 40 8 == .reg .r15 && loadSym S.mem 0 48 8 == .load 0 48 8

theorem wA0_ok : (wA.S0.reg .rdi == some (.ptr 1 0) && wA.S0.reg .rsi == some (.load 1 16 8) &&
    wA.S0.reg .rdx == some nS && wA.S0.reg .rcx == some (.lit 1) && wA.S0.reg .r8 == some (.lit 1) &&
    wA.S0.reg .rsp == some (.ptr 0 0) && wA.S0.reg .rbx == some (.ptr 1 0) && wA.S0.reg .r12 == some (.load 1 16 8) &&
    wA.S0.reg .r14 == some nS && wA.S0.reg .r15 == some (.reg .rsi) &&
    kept2.all (fun q => wA.S0.reg q == some (.reg q)) && frameOk wA.S0 && writesWithin wA.S0 [(0, 0, 48)] &&
    wA.S0.regions == [56, 24]) = true := by decide +kernel

theorem wA1_ok : (wA.S1.reg .rsp == some (.ptr 0 56) && popsOk wA.S1 0 [] &&
    loadSym wA.S1.mem 1 16 8 == .bin .add .W64 nS (.load 1 16 8) &&
    writesWithin wA.S1 [(0, 8, 48), (1, 16, 24)] && wA.S1.regions == [56, 24]) = true := by decide +kernel

/-- The registers at `.LSpec_extend_0f894c1a_4`. -/
def at17 (S : SState) (r12 r14 r15 : Sym) : Bool :=
  S.reg .rsp == some (.ptr 0 8) && S.reg .rbx == some (.ptr 1 0) && S.reg .r12 == some r12 &&
    S.reg .r14 == some r14 && S.reg .r15 == some r15 && kept2.all (fun q => S.reg q == some (.reg q)) &&
    S.regions == [56, 24]

theorem wA2_ok : (at17 wA.S2 (.load 1 16 8) nS (.reg .rsi) && frameOk wA.S2 && writesWithin wA.S2 [(0, 8, 48)]) =
    true := by decide +kernel

theorem wG_ok : (at17 wG.S1 (.load 1 16 8) (.reg .r14) (.reg .r15) && writesWithin wG.S1 []) = true := by
  decide +kernel

theorem wM_ok : (wM.S0.reg .rdi == some (.bin .add .W64 (.reg .r12) (.load 1 8 8)) &&
    wM.S0.reg .rsi == some (.reg .r15) && wM.S0.reg .rdx == some (.reg .r14) && wM.S0.reg .rsp == some (.ptr 0 0) &&
    wM.S0.reg .rbx == some (.ptr 1 0) && wM.S0.reg .r12 == some (.reg .r12) && wM.S0.reg .r14 == some (.reg .r14) &&
    wM.S0.reg .r15 == some (.reg .r15) && kept2.all (fun q => wM.S0.reg q == some (.reg q)) &&
    writesWithin wM.S0 [(0, 0, 8)] && wM.S0.regions == [56, 24]) = true := by decide +kernel

theorem wC_ok : (wC.S0.reg .rsp == some (.ptr 0 56) &&
    popsOk wC.S0 0 [(.rbx, 16), (.r12, 24), (.r14, 32), (.r15, 40)] &&
    loadSym wC.S0.mem 1 16 8 == .bin .add .W64 (.reg .r14) (.reg .r12) &&
    writesWithin wC.S0 [(1, 16, 24)] && wC.S0.regions == [56, 24]) = true := by decide +kernel

end

end X86.Pilot.SpecExtend
