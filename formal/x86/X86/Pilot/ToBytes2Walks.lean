module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Spec_extend_0f894c1a
public import X86.Code.F.Grow_one_73dce839
public meta import X86.Sym

/-!
# Walks of `AggregateClaims::to_bytes`

Region 0 is the stack: 192 bytes from 8 below the callees' return slot up to the end of the return address (the
vector at 24, the scratch at 48 to 80, `out` at 80, `self` at 88, the key's copy at 96 to 128, pushes at 136 to 184).
The cuts: the loops' heads (29, 66), the second count (49), the tail (86), the two pushes (96, 112). The loops' walks
are the same from either head (`wL66`, `wM66`, `wE66`, `wC58`): one turn lemma serves both.
-/

namespace X86.Pilot.ToBytes2

open X86.Sym

@[expose] public section

/-- `<Vec<u8> as SpecExtend<&u8, slice::Iter<u8>>>::spec_extend`. -/
def seL : Label := X86.Code.F.Spec_extend_0f894c1a.sym
/-- `RawVec<u8>::grow_one`. -/
def goL : Label := X86.Code.F.Grow_one_73dce839.sym

def cuts : List Nat := [29, 49, 66, 86, 96, 112, 130, 135]

/-- The count is zero. -/
def zC : SBool := .cmp .eq .W64 (.bin .and .W64 (.reg .rbx) (.reg .rbx)) (.lit 0)
/-- The cursor is not the end. -/
def eC : SBool := (SBool.cmp .eq .W64 (.reg .r15) (.reg .rbx)).not
/-- The vector is full. -/
def fC : SBool := .cmp .eq .W64 (.load 0 40 8) (.load 0 24 8)
/-- The DA tag is not `1`. -/
def tC : SBool := (SBool.cmp .eq .W8 (.load 1 48 1) (.lit 1)).not

/-! The second loop's walks are the first's. -/

/-- The pops of the exit. -/
def pops : List (Reg64 × Nat) := [(.rbx, 136), (.r12, 144), (.r13, 152), (.r14, 160), (.r15, 168), (.rbp, 176)]

end

end X86.Pilot.ToBytes2
