module

public import NativeRustcVmX64.Arrays.Common
public import NativeRustcVmX64.Field.Parts
public meta import NativeRustcVmX64.Field.Parts
public import Bridge.NativeRustcVmX64.Code.Vm.ScaledMul
public meta import Bridge.NativeRustcVmX64.Code.Vm.ScaledMul
public meta import NativeRustcVmX64.Arrays.Common

/-! Symbolic blocks of the cubic `Scaled::mul`, using a fresh table base per iteration. -/

namespace NativeRustcVmX64.Field.ScaledMul

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.ScaledMul NativeRustcVmX64.Arrays

@[expose] public section

/-- The window after `%cl` bits, as a 32-bit mask of the shifted input. -/
def windowS (r : Reg64) : Sym :=
  .bin .and .W32 (.bin .shr .W64 (.reg r) (.reg .rcx)) (.lit 63)

/-- `lea (r,r,2)`, before the memory operand scales it by eight. -/
def tripleS (r : Reg64) : Sym :=
  .bin .add .W64 (windowS r) (.bin .mul .W64 (windowS r) (.lit 2))

/-- Byte offset of one cubic entry within a table. -/
def indexS (r : Reg64) : Sym := .bin .mul .W64 (tripleS r) (.lit 8)

/-- RSI points eight bytes into the current table of limb one. -/
def loopS : SState := init [35328] [(.rsi, .ptr 0 16904)] []
  [ (tripleS .r8, 190), (tripleS .rdx, 190), (tripleS .rax, 190) ]

/-- The three saved registers occupy the 24 bytes starting at the loop's RSP. -/
def slots : List (Nat × Reg64) := [(0, .rbx), (8, .r14), (16, .r15)]

/-- The argument region is read only in the prologue. -/
def entryS : SState := init [32, 24] [(.rsp, .ptr 0 24), (.rdx, .ptr 1 0)]

/-- The result region is used only in the epilogue. -/
def resultS : SState := init [32, 24] [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0)]

/-- One step of the three parallel accumulators. -/
def sumS (r : Reg64) (o : Nat) : Sym :=
  .bin .xor .W64
    (.bin .xor .W64
      (.bin .xor .W64 (.reg r) (.loadx 0 o (indexS .r8) 8))
      (.loadx 0 (16896 + o) (indexS .rdx) 8))
    (.loadx 0 (33792 + o) (indexS .rax) 8)

end

set_option Elab.async false

sym_part start := exec b0 entryS
sym_part loop := exec b1 loopS
sym_part result := exec b2 resultS

public theorem entry_cert :
    start.exit = .fall ∧ start.out.reg .rsp = some (.ptr 0 0) ∧
    start.out.reg .rsi = some (.bin .add .W64 (.lit 16904) (.reg .rsi)) ∧
    start.out.reg .r8 = some (.load 1 0 8) ∧ start.out.reg .rdx = some (.load 1 8 8) ∧
    start.out.reg .rax = some (.load 1 16 8) ∧ start.out.reg .rcx = some (.lit 0) ∧
    start.out.reg .r11 = some (.lit 0) ∧ start.out.reg .r10 = some (.lit 0) ∧
    start.out.reg .r9 = some (.lit 0) ∧ start.out.reg .rdi = some (.reg .rdi) ∧
    (∀ p ∈ slots, ∀ i < 8, findWrite 0 (p.1 + i) start.out.mem = some (.reg p.2, i)) ∧
    (∀ w ∈ start.out.mem, w.r = 0 ∧ w.off + w.n ≤ 24) ∧
    keepsRegs entryS start.out [.rbp, .r12, .r13] = true := by native_decide

public theorem loop_cert :
    loop.exit = .cond (.not (.cmp .eq .W64 (.bin .add .W64 (.lit 6) (.reg .rcx)) (.lit 66)))
      label_1 ∧ loop.out.reg .rsi = some (.ptr 0 18440) ∧
    loop.out.reg .rcx = some (.bin .add .W64 (.lit 6) (.reg .rcx)) ∧
    loop.out.reg .r11 = some (sumS .r11 0) ∧ loop.out.reg .r10 = some (sumS .r10 8) ∧
    loop.out.reg .r9 = some (sumS .r9 16) ∧ loop.out.mem = [] ∧
    keepsRegs loopS loop.out [.rsp, .rdi, .rax, .rdx, .r8, .rbp, .r12, .r13] = true := by
  native_decide

public theorem result_cert :
    result.exit = .ret (.load 0 24 8) ∧ result.out.reg .rsp = some (.ptr 0 32) ∧
    (∀ p ∈ slots, result.out.reg p.2 = some (.load 0 p.1 8)) ∧
    keepsRegs resultS result.out [.rbp, .r12, .r13] = true ∧
    (∀ w ∈ result.out.mem, w.r = 1 ∧ w.off + w.n ≤ 24) ∧
    (∀ i < 8, findWrite 1 i result.out.mem = some (.reg .r11, i)) ∧
    (∀ i < 8, findWrite 1 (8 + i) result.out.mem = some (.reg .r10, i)) ∧
    (∀ i < 8, findWrite 1 (16 + i) result.out.mem = some (.reg .r9, i)) := by native_decide

end NativeRustcVmX64.Field.ScaledMul
