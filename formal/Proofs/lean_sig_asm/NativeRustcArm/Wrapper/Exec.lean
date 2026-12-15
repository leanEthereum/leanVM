module

public import Elf.Arm.Sym
public import Bridge.NativeRustcArm.Wrapper.Code.Bool
public meta import Bridge.NativeRustcArm.Wrapper.Code.Bool
public import Bridge.NativeRustcArm.Wrapper.Code.Checked
public meta import Bridge.NativeRustcArm.Wrapper.Code.Checked

/-!
# Symbolic execution of AArch64 wrapper blocks (`sphincs_verify_bool`, `sphincs_verify_checked`)
-/

namespace NativeRustcArm.Wrapper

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

sym_block bool_b0 := exec Bool.b0 sCall
sym_block bool_b1 := exec Bool.b1 sAfterCall

sym_block chk_b0 := exec Checked.b0 sNone
sym_block chk_b1 := exec Checked.b1 sNone
sym_block chk_b2 := exec Checked.b2 sNone
sym_block chk_b3 := exec Checked.b3 sNone
sym_block chk_b4 := exec Checked.b4 sNone
sym_block chk_b5 := exec Checked.b5 sNone
sym_block chk_b6 := exec Checked.b6 sNone
sym_block chk_b7 := exec Checked.b7 sNone
sym_block chk_b8 := exec Checked.b8 sNone
sym_block chk_b9 := exec Checked.b9 sCall
sym_block chk_b10 := exec Checked.b10 sAfterCall
sym_block chk_b11 := exec Checked.b11 sNone
sym_block chk_b12 := exec Checked.b12 sNone
sym_block chk_b13 := exec Checked.b13 sNone
sym_block chk_b14 := exec Checked.b14 sNone
sym_block chk_b15 := exec Checked.b15 sNone
sym_block chk_b16 := exec Checked.b16 sNone

end NativeRustcArm.Wrapper
