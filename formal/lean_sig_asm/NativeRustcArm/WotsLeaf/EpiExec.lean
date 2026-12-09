module

public import Elf.Arm.Sym
public import NativeRustcArm.Code.Sphincs.WotsLeaf
public import NativeRustcArm.WotsLeaf.Exec
public import NativeRustcArm.WotsLeaf.Bytes
public meta import NativeRustcArm.Code.Sphincs.WotsLeaf

/-!
# The exits' blocks

`b34` writes the tag `0` at the output (region 1, through the pointer in the frame at 384);
`b35` is the epilogue: the callee-saved registers and the return address are loaded from the
frame's slots, SP goes back to the entry's.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustcArm.Sym NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- At `b34`: the frame and the output. -/
def s34 : SState :=
  init [(3648, true), (91, false)] (.ptr 0 0) [] [] [] [(.load 0 384 8, 1, 0)]

/-- At `b35`: the frame. -/
def s35 : SState := init [(3648, true)] (.ptr 0 0)

end

set_option Elab.async false

sym_block run_b34 := exec b34 s34
sym_block run_b35 := exec b35 s35

public theorem b34_mem : (after b34 s34).mem = [⟨1, 0, 1, .lit 0⟩] := by decide +kernel

public theorem b34_cov : covers (after b34 s34).mem 1 0 1 (.lit 0) = true := by decide +kernel

public theorem b34_sp : (after b34 s34).sp = .ptr 0 0 := by decide +kernel

public theorem b35_mem : (after b35 s35).mem = [] := by decide +kernel

public theorem b35_regs : (∀ p ∈ slotList, (after b35 s35).reg p.2 = some (.load 0 p.1 8)) ∧
    (after b35 s35).sp = .ptr 0 3648 := by
  decide +kernel

end NativeRustcArm.WotsLeaf
