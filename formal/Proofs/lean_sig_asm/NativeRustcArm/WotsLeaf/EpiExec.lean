module

public import Elf.Arm.Sym
public import Bridge.NativeRustcArm.Code.Sphincs.WotsLeaf
public import NativeRustcArm.WotsLeaf.Exec
public import NativeRustcArm.WotsLeaf.Bytes
public meta import Bridge.NativeRustcArm.Code.Sphincs.WotsLeaf
public meta import NativeRustcArm.WotsLeaf.Exec

/-!
# The exits' blocks

`b32` writes the tag `0` at the output (region 1, through the pointer in the frame at 96);
`b33` is the epilogue: the callee-saved registers and the return address are loaded from the
frame's slots, SP goes back to the entry's.
-/

namespace NativeRustcArm.WotsLeaf

open NativeRustcArm.Sym NativeRustcArm.Sphincs.WotsLeaf

@[expose] public section

/-- At `b32`: the frame and the output. -/
def s32 : SState :=
  init [(2336, true), (61, false)] (.ptr 0 0) [] [] [] [(.load 0 96 8, 1, 0)]

/-- At `b33`: the frame. -/
def s33 : SState := init [(2336, true)] (.ptr 0 0)

end

set_option Elab.async false

sym_block run_b32 := exec b32 s32
sym_block run_b33 := exec b33 s33

public theorem b32_mem : (after b32 s32).mem = [⟨1, 0, 1, .lit 0⟩] := by native_decide

public theorem b32_cov : covers (after b32 s32).mem 1 0 1 (.lit 0) = true := by native_decide

public theorem b32_sp : (after b32 s32).sp = .ptr 0 0 := by native_decide

public theorem b33_mem : (after b33 s33).mem = [] := by native_decide

public theorem b33_regs : (∀ p ∈ slotList, (after b33 s33).reg p.2 = some (.load 0 p.1 8)) ∧
    (after b33 s33).sp = .ptr 0 2336 := by
  native_decide

end NativeRustcArm.WotsLeaf
