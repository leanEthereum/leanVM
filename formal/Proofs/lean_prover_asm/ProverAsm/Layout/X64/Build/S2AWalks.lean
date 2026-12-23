module

public import ProverAsm.Layout.X64.Build.S2ACuts
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Walk
public import ProverAsm.Heavy
public meta import ProverAsm.Layout.X64.Build.S2ACuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `split_stack` (S2), its allocations: walks and edge checks

Each cut's walk ends, its every leaf an edge (`leafOkS`): `walkOkS`, one compiled check a cut, or a family of
cuts (the output loop's `36` turns, the input blocks' `27`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

/-- The walk from `A` ends, every leaf an edge to `tgt` (a call's result ghost `res`), its writes in `A`'s dirty
ranges. -/
def walkOkS (A : Cut2) (tgt : Nat → Option Cut2) (res : Nat) : Bool :=
  match run code jt cutsS2 A.i A.S with
  | some lv => lv.all (leafOkS A tgt res A.dirty)
  | none => false

theorem w339_ok : walkOkS c339 tgt339 95 = true := by heavy_decide
theorem w534_ok : walkOkS c534 tgt534 0 = true := by heavy_decide
theorem w574_ok : walkOkS c574 tgt574 98 = true := by heavy_decide
theorem w578_ok : walkOkS c578 tgt578 0 = true := by heavy_decide
theorem w580_ok : walkOkS c580 tgt580 0 = true := by heavy_decide
theorem wL_ok : ∀ k : Fin 36, walkOkS (cL k) (tgtL k) (101 + k) = true := by heavy_decide
theorem wR_ok : ∀ k : Fin 36, walkOkS (cR k) (tgtR k) 99 = true := by heavy_decide
theorem w622_ok : walkOkS c622 tgt622 0 = true := by heavy_decide
theorem w625_ok : walkOkS c625 tgt625 137 = true := by heavy_decide
theorem wU_ok : ∀ j : Fin 27, walkOkS (cU j) (tgtU j) (138 + j) = true := by heavy_decide

end

end ProverAsm.Layout.X64.Build
