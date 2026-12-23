module

public import ProverAsm.Layout.X64.Build.WalkFast
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Layout.X64.Build.S2BCuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `split_stack` (S2), a pair's window: leaf 1 of `cW`'s walk

The walk is re-run here (`sym_walk_shared`), so that the kernel's check of the leaf reads states of this module.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

sym_walk_shared kW_1w := run code jt cutsB cW.i cW.S

/-- Leaf 1 of `cW`'s walk is an edge (`leafOkBF`). -/
theorem kW_1 : ∀ lv, run code jt cutsB cW.i cW.S = some lv →
    (lv[1]?).all (leafOkBF cW tgtW (limS2 cW)) = true := by
  intro lv h
  obtain rfl := Option.some.inj (kW_1w.symm.trans h)
  decide +kernel

end

end ProverAsm.Layout.X64.Build
