module

public import X86.Pilot.Drop2
public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Drop_f81826c4
public meta import X86.Code.F.Drop_f81826c4
public meta import X86.Sym

/-!
# `<Vec<Result<(F128, Hints), AggregateError>> as Drop>::drop`: the walks

Region 0 is the frame (40 bytes from 32 below the return address: the pushes at 8 to 32, a call's return address at
0), region 1 the current element (R14 at its offset 40). Cuts: the head (9), after the string (17), after the inner
slice's drop (21), the element's end (25).
-/

namespace X86.Pilot.Drop2

open X86.Sym X86.Code.F.Drop_f81826c4

@[expose] public section

def cuts : List Nat := [9, 17, 21, 25]

def eS : SState := init [40] [(.rsp, .ptr 0 32)]
def hS : SState := init [40, 48] [(.rsp, .ptr 0 8), (.r14, .ptr 1 40)]

sym_walk wE := run code jumps cuts 0 eS
sym_walk wH := run code jumps cuts 9 hS
sym_walk wS := run code jumps cuts 17 hS
sym_walk wC := run code jumps cuts 21 hS
sym_walk wU := run code jumps cuts 25 hS

def saves : List (Reg64 × Nat) := [(.rbx, 16), (.r14, 24)]

/-- The callee-saved registers the function does not save, untouched; RBX the count. -/
def com (S : SState) : Bool :=
  S.reg .rbp == some (.reg .rbp) && S.reg .r12 == some (.reg .r12) && S.reg .r13 == some (.reg .r13) &&
    S.reg .r15 == some (.reg .r15)

def savesOk (S : SState) : Bool := saves.all fun p => loadSym S.mem 0 p.2 8 == .reg p.1

/-- A walk between points: RSP above the call slot, R14 and RBX kept, at most a return address written. -/
def mid (S : SState) : Bool := com S && S.reg .rsp == some (.ptr 0 8) && writesWithin S [(0, 0, 8)] &&
  S.reg .r14 == some (.ptr 1 40) && S.reg .rbx == some (.reg .rbx) && S.regions == [40, 48]

def cl (S : SState) : Bool := com S && S.reg .rsp == some (.ptr 0 0) && writesWithin S [(0, 0, 8)] &&
  S.reg .r14 == some (.ptr 1 40) && S.reg .rbx == some (.reg .rbx) && S.regions == [40, 48]

theorem wE_ok : (wE.S0.reg .rsp == some (.ptr 0 40) && wE.S0.mem == [] && popsOk wE.S0 0 [] &&
    com wE.S1 && wE.S1.reg .rsp == some (.ptr 0 8) && wE.S1.reg .rbx == some (.reg .rsi) &&
    wE.S1.reg .r14 == some (.bin .add .W64 (.lit 40) (.reg .rdi)) && writesWithin wE.S1 [(0, 8, 32)] &&
    savesOk wE.S1 && wE.S0.regions == [40] && wE.S1.regions == [40]) = true := by decide +kernel

theorem wH_ok : (mid wH.S0 && mid wH.S1 && cl wH.S2 && wH.S2.reg .rdi == some (.load 1 8 8)) = true := by
  decide +kernel

theorem wS_ok : (cl wS.S0 && wS.S0.reg .rdi == some (.load 1 32 8) && wS.S0.reg .rsi == some (.load 1 40 8)) =
    true := by decide +kernel

theorem wC_ok : (mid wC.S0 && cl wC.S1 && wC.S1.reg .rdi == some (.load 1 32 8)) = true := by decide +kernel

theorem wU_ok : (com wU.S0 && wU.S0.reg .rsp == some (.ptr 0 8) && wU.S0.mem == [] &&
    wU.S0.reg .r14 == some (.ptr 1 88) && wU.S0.reg .rbx == some (.bin .sub .W64 (.reg .rbx) (.lit 1)) &&
    wU.S1.reg .rsp == some (.ptr 0 40) && wU.S1.mem == [] && popsOk wU.S1 0 saves &&
    wU.S0.regions == [40, 48] && wU.S1.regions == [40, 48]) = true := by decide +kernel

end

end X86.Pilot.Drop2
