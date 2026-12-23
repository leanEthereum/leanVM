module

public import ProverAsm.Layout.X64.Build.S2BCuts
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Walk
public import ProverAsm.Heavy
public meta import ProverAsm.Layout.X64.Build.S2BCuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# `split_stack` (S2), its placements: walks and edge checks

Each cut's walk ends, its every leaf an edge (`leafOkB`): `walkOkB`, one compiled check a cut, or a family of cuts
(the scan's `211` placements before the first stacked one and `210` after it, the first block's `malloc`, the
growth, the push). The one instruction the executor does not run, `vbroadcasti128` at 940, is between `c940` and
`c941`.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

/-- The walk from `A` ends, every leaf an edge to `tgt` or a stop call. -/
def walkOkB (A : Cut2) (tgt : Nat → Option EdgeB) : Bool :=
  match run code jt cutsB A.i A.S with
  | some lv => lv.all (leafOkB A tgt)
  | none => false

theorem w829P_ok : walkOkB c829P tgt829 = true := by heavy_decide
theorem wA_ok : ∀ k : Fin 211, walkOkB (cA k) (tgtA k) = true := by heavy_decide
theorem wM1_ok : ∀ k : Fin 210, walkOkB (cM1 k) (tgtM1 k) = true := by heavy_decide
theorem wM1b_ok : ∀ k : Fin 210, walkOkB (cM1b k) (tgtM1b k) = true := by heavy_decide
theorem wB_ok : ∀ k : Fin 210, walkOkB (cB (k + 1)) (tgtB (k + 1)) = true := by heavy_decide
theorem wRv_ok : ∀ k : Fin 210, walkOkB (cRv (k + 1)) (tgtRv (k + 1)) = true := by heavy_decide
theorem wP_ok : ∀ k : Fin 210, walkOkB (cP (k + 1)) (tgtP (k + 1)) = true := by heavy_decide
theorem w907_ok : walkOkB c907 tgt907 = true := by heavy_decide
theorem wSort_ok : walkOkB cSort tgtSort = true := by heavy_decide
theorem w7873_ok : walkOkB c7873 tgt7873 = true := by heavy_decide
theorem wO_ok : walkOkB cO tgtO = true := by heavy_decide
theorem wI_ok : walkOkB cI tgtI = true := by heavy_decide
theorem wI2_ok : walkOkB cI2 tgtI2 = true := by heavy_decide
theorem w1418_ok : walkOkB c1418 tgt1418 = true := by heavy_decide
theorem w916_ok : walkOkB c916 tgt916 = true := by heavy_decide
theorem w919_ok : walkOkB c919 tgt919 = true := by heavy_decide
theorem w941_ok : walkOkB c941 tgt941 = true := by heavy_decide
theorem wL2_ok : walkOkB cL2 tgtL2 = true := by heavy_decide
theorem wW_ok : walkOkB cW tgtW = true := by heavy_decide

end

end ProverAsm.Layout.X64.Build
