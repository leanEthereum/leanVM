module

public import ProverAsm.Layout.X64.Build.WalkFast
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.S2BCuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `split_stack` (S2), the windows' loops: leaf 0 of `c941`'s walk

The walk is re-run here (`sym_walk_shared`), so that the kernel's check of the leaf reads states of this module.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

sym_walk_shared k941_0w := run code jt cutsB c941.i c941.S

/-- Leaf 0 of `c941`'s walk is an edge (`leafOkBF`). -/
theorem k941_0 : ∀ lv, run code jt cutsB c941.i c941.S = some lv →
    (lv[0]?).all (leafOkBF c941 tgt941 (limS2 c941)) = true := by
  intro lv h
  obtain rfl := Option.some.inj (k941_0w.symm.trans h)
  decide +kernel

end

end ProverAsm.Layout.X64.Build
