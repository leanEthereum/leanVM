module

public import NativeRustcVmX64.Field.Parts
public meta import NativeRustcVmX64.Field.Parts
public import NativeRustcVmX64.Field.RustSym
public import NativeRustcVmX64.Field.LinNorm
public import NativeRustcVmX64.Field.Frame
public meta import NativeRustcVmX64.Field.Frame
public import Bridge.NativeRustcVmX64.Code.Vm.FieldKsquare
public meta import Bridge.NativeRustcVmX64.Code.Vm.FieldKsquare
public meta import NativeRustcVmX64.Field.RustSym
public meta import NativeRustcVmX64.Field.LinNorm

/-!
# `ksquare`'s block, run by the symbolic executor (x86-64)

`ksquare` is one straight-line block (`b0`), a leaf run from `frameS 0` (its return address at
RSP). rustc merges the first mask of `spread` into a 16-bit move and the second step, and folds the
reduction's spill, which is zero at odd positions; its result is checked bit for bit against the
transcription's `reduce (spread a) (spread (a >> 32))` (`c`, `Lin.checkN`: its `or`s overlap until masked).
-/

namespace NativeRustcVmX64.Field.Ksquare

open NativeRustcX64 NativeRustcX64.Sym NativeRustcVmX64.Field NativeRustcVmX64.Vm.FieldKsquare

set_option Elab.async false

sym_part r := exec b0 (frameS 0)

public theorem c : (r.out.reg .rax).map (fun v ↦ Lin.checkN 200 v
    (reduceS (spreadS (.reg .rdi)) (spreadS (shrS (.reg .rdi) 32)))) = some true := by
  native_decide

public theorem exit_eq : r.exit = .ret (.load 0 0 8) := by native_decide

public theorem rsp_eq : r.out.reg .rsp = some (.ptr 0 ((0 + 8 : Nat) : Int)) := by native_decide

public theorem keeps_eq : keeps (frameS 0) r.out = true := by native_decide

public theorem mem_eq : ∀ w ∈ r.out.mem, w.r = 0 ∧ w.off + w.n ≤ 0 := by native_decide

end NativeRustcVmX64.Field.Ksquare
