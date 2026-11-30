module

public import X86.Spec.Kit
public import X86.Code.F.Stack_open_open_f2283302
public meta import X86.Code.F.Stack_open_open_f2283302
public meta import X86.Sym

/-!
# `stack_open::open`: the basis' walks (281 to 798)

`w281b`, `w283b`, `w288b`: the generated `w281`, `w283`, `w288` from states that assume nothing of RBX and R14 (the
cuts do not hold them), RBX frame 1128 from 288; `w331b` cut at `.LStack_open_open_f2283302_58` (449); `w309b` from a state
assuming nothing of RBX.
-/

namespace X86.Pilot.StackOpenWalksB

open X86.Sym X86.Code.F.Stack_open_open_f2283302

@[expose] public section

/-- The registers a state leaves as they were. -/
def keeps (S : SState) (qs : List Reg64) : Bool := qs.all fun q => S.reg q == some (.reg q)

def S281b : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4

def S283b : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4

def S288b : SState := (init [5456] [(.rbx, .ptr 0 1160), (.rsp, .ptr 0 32)]).withAlign 0 4

def S331b : SState := (init [5456] [(.r12, .ptr 0 656), (.rsp, .ptr 0 32)]).withAlign 0 4

def S309b : SState := (init [5456] [(.rsp, .ptr 0 32)]).withAlign 0 4

end

end X86.Pilot.StackOpenWalksB
