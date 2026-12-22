module

public import Elf.X64.Sym
public import Bridge.NativeRustcX64.Wrapper.Code.Bool
public meta import Bridge.NativeRustcX64.Wrapper.Code.Bool
public import Bridge.NativeRustcX64.Wrapper.Code.Checked
public meta import Bridge.NativeRustcX64.Wrapper.Code.Checked

/-!
# Symbolic execution of x86-64 wrapper blocks (`sphincs_verify_bool`, `sphincs_verify_checked`)
-/

namespace NativeRustcX64.Wrapper

open NativeRustcX64.Sym

@[expose] public section

/-- Register-only symbolic state (no data-memory accesses). -/
def sNone : SState := init []

/-- Return-only symbolic state: 8-byte return address at entry RSP. -/
def sRet : SState := init [8] [(.rsp, .ptr 0 0)]

/-- Wrapper call-site state: 24-byte frame (`[rsp - 16, rsp + 8)`, with `rsp` at offset 16)
and the 8-byte `sphincs_verify` GOT slot. -/
def sCall : SState :=
  (init [24, 8] [(.rsp, .ptr 0 16)]
    (aliases := [(.label "sphincs_verify@GOTPCREL", 1, 0)])).withKnownBytes 1 0 8 (.label "sphincs_verify")

/-- Post-call state: 24-byte frame with `rsp` at offset 8 (return address popped by callee). -/
def sAfterCall : SState := init [24] [(.rsp, .ptr 0 8)]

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
sym_block chk_b12 := exec Checked.b12 sRet
sym_block chk_b13 := exec Checked.b13 sRet
sym_block chk_b14 := exec Checked.b14 sRet

end NativeRustcX64.Wrapper
