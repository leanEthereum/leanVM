module

public import NativeRustcVmX64.Whir.Common
public import NativeRustcVmX64.Field.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.QueryBits
public meta import Bridge.NativeRustcVmX64.Code.Vm.QueryBits
public meta import NativeRustcVmX64.Whir.Common
public meta import NativeRustcVmX64.Field.Frame

/-!
# `query_bits`'s blocks, run by the symbolic executor (x86-64)

Region 0 is the return address at RSP; region 1 is the three challenge limbs at RDI.
The assembly dispatches to the direct limb loads at shifts 0 and 64, two `shrd`
windows, the final limb's `shr`, or zero.
-/

namespace NativeRustcVmX64.Whir.QueryBits

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.QueryBits NativeRustcVmX64.Field

@[expose] public section

/-- The 24-byte challenge is passed by reference. -/
def entryS : SState := init [8, 24] [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0)]

def s0 : SState := after b0 entryS
def s1 : SState := after b1 s0
def s4 : SState := after b4 s1
def s6 : SState := after b6 s4
def s10 : SState := after b10 s6

/-- The mask: all ones for a depth (RDX) of `64` or more, else `!(-1 << depth)`. -/
def maskS : Sym :=
  .ite (.not (.cmp .ult .W64 (.reg .rdx) (.lit 64))) (.lit 18446744073709551615)
    (.un .not .W64 (.bin .shl .W64 (.lit 18446744073709551615) (.un .trunc .W32 (.reg .rdx))))

/-- RAX at the return: the mask and the value `v`. -/
def retS (v : Sym) : Sym := .bin .and .W64 maskS v

/-- The low bits of RSI provide the shift count. -/
def shS : Sym := .un .trunc .W32 (.reg .rsi)

/-- In the middle window only SIL is adjusted before taking the shift count. -/
def midShS : Sym :=
  .un .trunc .W32 (.bin .merge .W8 (.reg .rsi)
    (.bin .add .W8 (.lit 18446744073709551552) (.reg .rsi)))

def crossLo : Sym := .tern .shrd .W64 (.load 1 0 8) (.load 1 8 8) shS
def crossHi : Sym := .tern .shrd .W64 (.load 1 8 8) (.load 1 16 8) midShS
def top : Sym := .bin .shr .W64 (.load 1 16 8) shS

/-- A path's end: RAX `retS v`, the callee-saved registers kept, no write, RSP above the return
address. -/
def finOk (S : SState) (v : Sym) : Bool :=
  S.reg .rax == some (retS v) && keeps entryS S && S.mem.isEmpty &&
    S.reg .rsp == some (.ptr 0 ((0 + 8 : Nat) : Int))

end

set_option Elab.async false

sym_block run_b0 := exec b0 entryS
sym_block run_b1 := exec b1 s0
sym_block run_b2 := exec b2 s1
sym_block run_b3 := exec b3 s0
sym_block run_b4 := exec b4 s1
sym_block run_b5 := exec b5 s4
sym_block run_b6 := exec b6 s4
sym_block run_b7 := exec b7 s6
sym_block run_b8lo := exec b8 (after b5 s4)
sym_block run_b8hi := exec b8 (after b7 s6)
sym_block run_b9zero := exec b9 (after b3 s0)
sym_block run_b9word := exec b9 (after b2 s1)
sym_block run_b9lo := exec b9 (after b8 (after b5 s4))
sym_block run_b9hi := exec b9 (after b8 (after b7 s6))
sym_block run_b10 := exec b10 s6
sym_block run_b11 := exec b11 s10
sym_block run_b12 := exec b12 s10
sym_block run_b9top := exec b9 (after b11 s10)
sym_block run_b9end := exec b9 (after b12 s10)

public theorem fin_zero : finOk (after b9 (after b3 s0)) (.load 1 0 8) = true := by decide +kernel
public theorem fin_word : finOk (after b9 (after b2 s1)) (.load 1 8 8) = true := by decide +kernel
public theorem fin_lo : finOk (after b9 (after b8 (after b5 s4))) crossLo = true := by decide +kernel
public theorem fin_hi : finOk (after b9 (after b8 (after b7 s6))) crossHi = true := by decide +kernel
public theorem fin_top : finOk (after b9 (after b11 s10)) top = true := by decide +kernel
public theorem fin_end : finOk (after b9 (after b12 s10)) (.lit 0) = true := by decide +kernel

end NativeRustcVmX64.Whir.QueryBits
