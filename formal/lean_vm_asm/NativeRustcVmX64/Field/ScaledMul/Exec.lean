module

public import NativeRustcVmX64.Field.Parts
public meta import NativeRustcVmX64.Field.Parts
public import NativeRustcVmX64.Code.Vm.ScaledMul
public meta import NativeRustcVmX64.Code.Vm.ScaledMul

/-!
# `Scaled::mul`'s block, run by the symbolic executor (x86-64)

`Scaled::mul` is one straight-line block (`b0`), a leaf: region 0 its return address at RSP,
region 1 the tables at RDI. Each of its 44 loads reads table `j` at a window of `a`'s limb times
16 (`idxS`), which the executor places in the tables by the bound `1009` (`bnds`, the window's
largest value `1008`). RAX and RDX are the `xor` of the entries' limbs `0` and `1` (`chain`).
-/

namespace NativeRustcVmX64.Field.ScaledMul

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Vm.ScaledMul

set_option Elab.async false

@[expose] public section

/-- Window `j` of the limb in `r` times 16, as rustc computes it: 32-bit shifts and masks for the
windows in the low 32 bits, 64-bit shifts for the rest. -/
def idxS (r : Reg64) : Nat → Sym
  | 0 => .bin .shl .W32 (.bin .and .W32 (.un .trunc .W32 (.reg r)) (.lit 63)) (.lit 4)
  | 10 => .bin .shl .W32 (.bin .shr .W64 (.reg r) (.lit 60)) (.lit 4)
  | j =>
    if j ≤ 4 then
      .bin .and .W32 (.bin .shr .W32 (.un .trunc .W32 (.reg r)) (.lit (6 * j - 4))) (.lit 1008)
    else .bin .shl .W32 (.bin .and .W32 (.bin .shr .W64 (.reg r) (.lit (6 * j))) (.lit 63)) (.lit 4)

/-- The indices' bounds. -/
def bnds : List (Sym × Nat) :=
  (List.range 11).flatMap fun j ↦ [(idxS .rsi j, 1009), (idxS .rdx j, 1009)]

/-- Region 0 the return address at RSP, region 1 the tables at RDI, the indices bounded. -/
def startS : SState := init [8, 22528] [(.rsp, .ptr 0 0), (.rdi, .ptr 1 0)] [] bnds

/-- The `xor` of limb `h / 8` of the entries of the windows up to `n`. -/
def chain (h : Nat) : Nat → Sym
  | 0 => .bin .xor .W64 (.loadx 1 h (idxS .rsi 0) 8) (.loadx 1 (11264 + h) (idxS .rdx 0) 8)
  | n + 1 => .bin .xor .W64
      (.bin .xor .W64 (chain h n) (.loadx 1 (1024 * (n + 1) + h) (idxS .rsi (n + 1)) 8))
      (.loadx 1 (11264 + 1024 * (n + 1) + h) (idxS .rdx (n + 1)) 8)

end

sym_part r := exec b0 startS

public theorem rax_eq : r.out.reg .rax = some (chain 0 10) := by decide +kernel

public theorem rdx_eq : r.out.reg .rdx = some (chain 8 10) := by decide +kernel

public theorem exit_eq : r.exit = .ret (.load 0 0 8) := by decide +kernel

public theorem rsp_eq : r.out.reg .rsp = some (.ptr 0 8) := by decide +kernel

public theorem keeps_eq : keeps startS r.out = true := by decide +kernel

public theorem mem_eq : r.out.mem = [] := by decide +kernel

end NativeRustcVmX64.Field.ScaledMul
