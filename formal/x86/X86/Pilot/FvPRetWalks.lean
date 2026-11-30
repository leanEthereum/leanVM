module

public import X86.Spec.Kit
public import X86.Spec.CallFrame
public import X86.Code.F.Leanvm_fv_prove
public meta import X86.Code.F.Leanvm_fv_prove
public meta import X86.Sym

/-!
# `leanvm_fv_prove`: the exit's walks

`wR` from the epilogue (1104): the answer moved to RAX, RSP back past the frame, the six saves popped, the return. The
frame from RSP to the return address's end is region 0 (19664 bytes). `wE i` from the code table's load (1102) with
error index `i` in RAX, to the epilogue: the table is region 0 at its label.
-/

namespace X86.Pilot.FvPRetWalks

open X86.Sym X86.Code.F.Leanvm_fv_prove

@[expose] public section

/-- The error codes' table. -/
def swL : Label := ".Lswitch.table.leanvm_fv_prove"

/-- At the epilogue: the frame (region 0), RSP at its start. -/
def SR : SState := init [19664] [(.rsp, .ptr 0 0)]

/-- At the code table's load: the table (region 0), the index `i` in RAX. -/
def SE (i : Nat) : SState := init [32] [(.rax, .lit i)] [(swL, 0)]

sym_walk wR := run code jumps [] 1104 SR

/-- The saves the epilogue pops, at their frame offsets. -/
def pops : List (Reg64 × Nat) :=
  [(.rbx, 19608), (.r12, 19616), (.r13, 19624), (.r14, 19632), (.r15, 19640), (.rbp, 19648)]

theorem wR_ok : (wR.S0.reg .rsp == some (.ptr 0 19664) && popsOk wR.S0 0 pops && wR.S0.mem == [] &&
    wR.S0.reg .rax == some (.reg .rbx)) = true := by
  decide +kernel

/-- The code table's load: at the epilogue, RSP kept, RBX the table's word `i`, memory unchanged. -/
def eLeafOk (i : Nat) (lf : Leaf) : Bool :=
  decide (lf.stop = .at 1104) && lf.S.reg .rsp == some (.reg .rsp) && lf.S.reg .rbx == some (.load 0 (8 * i) 8) &&
    lf.S.mem == []

def eOkB (i : Nat) : Bool :=
  match run code jumps [1104] 1102 (SE i) with
  | some lv => lv.all (eLeafOk i)
  | none => false

theorem e_ok : ∀ i < 4, eOkB i = true := by decide +kernel

end

end X86.Pilot.FvPRetWalks
