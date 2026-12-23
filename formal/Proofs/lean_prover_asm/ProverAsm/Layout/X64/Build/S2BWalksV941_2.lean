module

public import ProverAsm.Layout.X64.Build.WalkFast
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.S2BCuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `split_stack` (S2), the windows' loops: leaf 2 of `c941`'s walk

The walk is re-run here (`sym_walk_shared`), so that the kernel's check of the leaf reads states of this module.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

sym_walk_shared k941_2w := run code jt cutsB c941.i c941.S

/-- Leaf 2 of `c941`'s walk is an edge (`leafOkBF`). -/
theorem k941_2 : ∀ lv, run code jt cutsB c941.i c941.S = some lv →
    (lv[2]?).all (leafOkBF c941 tgt941 (limS2 c941)) = true := by
  intro lv h
  obtain rfl := Option.some.inj (k941_2w.symm.trans h)
  decide +kernel

end

end ProverAsm.Layout.X64.Build
