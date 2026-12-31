module

public import Elf.Arm.Sym
public import Bridge.NativeRustcArm.Wrapper.Code.XmssBool
public meta import Bridge.NativeRustcArm.Wrapper.Code.XmssBool
public import Bridge.NativeRustcArm.Wrapper.Code.XmssChecked
public meta import Bridge.NativeRustcArm.Wrapper.Code.XmssChecked

/-!
# Symbolic execution of AArch64 wrapper blocks (`xmss_verify_bool`, `xmss_verify_checked`)
-/

namespace NativeRustcArm.Wrapper.Xmss

open NativeRustcArm.Sym

@[expose] public section

/-- Register-only symbolic state (no data-memory accesses). -/
def sNone : SState := init [] .sp

/-- Wrapper prologue/call state: 16-byte frame below entry SP. -/
def sCall : SState := init [(16, true)] (.ptr 0 16)

/-- Wrapper epilogue state: 16-byte frame at SP. -/
def sAfterCall : SState := init [(16, true)] (.ptr 0 0)

end

-- One declaration at a time, to bound the memory of this module's kernel checks, as the generated modules do (`RustcIngest.Core.sequential`).
set_option Elab.async false

sym_block bool_b0 := exec XmssBool.b0 sCall
sym_block bool_b1 := exec XmssBool.b1 sAfterCall

sym_block chk_b0 := exec XmssChecked.b0 sNone
sym_block chk_b1 := exec XmssChecked.b1 sNone
sym_block chk_b2 := exec XmssChecked.b2 sNone
sym_block chk_b3 := exec XmssChecked.b3 sNone
sym_block chk_b4 := exec XmssChecked.b4 sNone
sym_block chk_b5 := exec XmssChecked.b5 sNone
sym_block chk_b6 := exec XmssChecked.b6 sNone
sym_block chk_b7 := exec XmssChecked.b7 sNone
sym_block chk_b8 := exec XmssChecked.b8 sNone
sym_block chk_b9 := exec XmssChecked.b9 sCall
sym_block chk_b10 := exec XmssChecked.b10 sAfterCall
sym_block chk_b11 := exec XmssChecked.b11 sNone
sym_block chk_b12 := exec XmssChecked.b12 sNone
sym_block chk_b13 := exec XmssChecked.b13 sNone
sym_block chk_b14 := exec XmssChecked.b14 sNone
sym_block chk_b15 := exec XmssChecked.b15 sNone
sym_block chk_b16 := exec XmssChecked.b16 sNone

end NativeRustcArm.Wrapper.Xmss
