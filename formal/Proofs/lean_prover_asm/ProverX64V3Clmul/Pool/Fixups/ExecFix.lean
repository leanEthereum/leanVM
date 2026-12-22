module

public import ProverX64V3Clmul.Pool.Fixups.States
public meta import ProverX64V3Clmul.Pool.Fixups.States
public meta import Elf.X64.Sym.WalkCmd
import ProverAsm.Heavy

namespace ProverX64V3Clmul.Pool.Fixups

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool
open ProverX64V3Clmul.Execute.ExecuteRunClosure02

set_option Elab.async false

sym_walk wFix := run code (jumpTable code) cuts 94 fixS
sym_walk wGrp := run code (jumpTable code) cuts 102 grpS
sym_walk wBit := run code (jumpTable code) cuts 109 bitS
sym_walk wCmp := run code (jumpTable code) cuts 116 cmpS
sym_walk wDisp := run code (jumpTable code) cuts 133 dispS
sym_walk wArm0 := run code (jumpTable code) cuts 147 (armS 112)
sym_walk wArm1 := run code (jumpTable code) cuts 231 (armS 120)
sym_walk wArm2 := run code (jumpTable code) cuts 193 arm2S
sym_walk wArm3 := run code (jumpTable code) cuts 208 (armS 128)
sym_walk wArm4 := run code (jumpTable code) cuts 170 (armS 136)
sym_walk wArm5 := run code (jumpTable code) cuts 256 (armS 104)
sym_walk wPick := run code (jumpTable code) cuts 253 pickS
sym_walk wCnt := run code (jumpTable code) cuts 277 cntS

public section

/-- The count's update (`L32`): R8 past the fixup, the delta added to the count, the other registers
kept. -/
theorem wCnt_S : wCnt.S0.reg .r8 = some (.bin .add .W64 (.lit 12) (.reg .r8)) ∧
    wCnt.S0.reg .rsp = some (.ptr 0 8) ∧
    keepsAll wCnt.S0 [.rax, .rbx, .rcx, .rsi, .rbp, .r9, .r10, .r11, .r12, .r13, .r14, .r15] = true ∧
    wCnt.S0.mem = [⟨1, 0, 4, .bin .add .W32 (.load 0 20 4) (.load 1 0 4)⟩] := by
  heavy_decide

end

end ProverX64V3Clmul.Pool.Fixups
