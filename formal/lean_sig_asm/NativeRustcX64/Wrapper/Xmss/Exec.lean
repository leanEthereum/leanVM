module

public import Elf.X64.Sym
public import NativeRustcX64.Wrapper.Code.XmssBool
public meta import NativeRustcX64.Wrapper.Code.XmssBool
public import NativeRustcX64.Wrapper.Code.XmssChecked
public meta import NativeRustcX64.Wrapper.Code.XmssChecked

/-!
# Symbolic execution of x86-64 wrapper blocks (`xmss_verify_bool`, `xmss_verify_checked`)
-/

namespace NativeRustcX64.Wrapper.Xmss

open NativeRustcX64.Sym

@[expose] public section

/-- Register-only symbolic state (no data-memory accesses). -/
def sNone : SState := init []

/-- Return-only symbolic state: 8-byte return address at entry RSP. -/
def sRet : SState := init [8] [(.rsp, .ptr 0 0)]

/-- Wrapper call-site state: 24-byte frame (`[rsp - 16, rsp + 8)`, with `rsp` at offset 16)
and the 8-byte `xmss_verify` GOT slot. -/
def sCall : SState :=
  (init [24, 8] [(.rsp, .ptr 0 16)]
    (aliases := [(.gotSlot "xmss_verify", 1, 0)])).withKnownBytes 1 0 8 (.label "xmss_verify")

/-- `xmss_verify_checked`'s call-site state: `sCall`'s frame and `xmss_verify` GOT slot, and the 8-byte
seventh argument (the leaf index) at `rsp + 8`, which `movl 16(%rsp), %ecx` reads once `pushq %rax` has
lowered `rsp`: `ptr 0 24` aliases its base. The slot and the argument are read-only, so they need not be
apart from each other. -/
def sCallLeaf : SState :=
  (initRo [1, 2] [24, 8, 8] [(.rsp, .ptr 0 16)] [] []
    [(.gotSlot "xmss_verify", 1, 0), (.ptr 0 24, 2, 0)]).withKnownBytes 1 0 8 (.label "xmss_verify")

/-- Post-call state: 24-byte frame with `rsp` at offset 8 (return address popped by callee). -/
def sAfterCall : SState := init [24] [(.rsp, .ptr 0 8)]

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
sym_block chk_b9 := exec XmssChecked.b9 sCallLeaf
sym_block chk_b10 := exec XmssChecked.b10 sAfterCall
sym_block chk_b11 := exec XmssChecked.b11 sNone
sym_block chk_b12 := exec XmssChecked.b12 sRet
sym_block chk_b13 := exec XmssChecked.b13 sRet
sym_block chk_b14 := exec XmssChecked.b14 sRet

end NativeRustcX64.Wrapper.Xmss
