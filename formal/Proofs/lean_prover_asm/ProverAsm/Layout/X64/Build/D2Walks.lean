module

public import ProverAsm.Layout.X64.Build.D2Cuts
public import ProverAsm.Layout.X64.Build.WalkOk
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import Elf.X64.Sym.Walk
public import ProverAsm.Heavy
public meta import ProverAsm.Layout.X64.Build.D2Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Prove.CpuProveExecution

/-!
# The pad tail's dispatch (D2): its walks and edge checks

Each cut's walk ends, its every leaf an edge (`leafOkD`: `leafOkB`'s, or one of the inline loop's `div`s, walked on
from the state `step_div` leaves, `afterDiv2`): `walkOkD`, one compiled check a cut.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Prove.CpuProveExecution

@[expose] public section

/-- **A leaf of a walk from `A`**, `leafOkB`'s, or a `div` of `divs2` by `65536` with RDX `0`, the walk going on
from the state after it, its leaves `leafOkB`'s. -/
def leafOkD (A : Cut2) (tgt : Nat → Option EdgeB) (lf : Leaf) : Bool :=
  match lf.stop with
  | .stuck i => divs2.contains i && lf.S.reg .rdx == some (.lit 0) && lf.S.reg .rcx == some (.lit 65536) &&
      match run code jt cutsD2 (i + 1) (afterDiv2 lf.S) with
      | some lv => lv.all (leafOkB A tgt)
      | none => false
  | _ => leafOkB A tgt lf

/-- The walk from `A` ends, every leaf an edge to `tgt` (`leafOkD`). -/
def walkOkD (A : Cut2) (tgt : Nat → Option EdgeB) : Bool :=
  match run code jt cutsD2 A.i A.S with
  | some lv => lv.all (leafOkD A tgt)
  | none => false

/-- **A call leaf `leafOkD` accepts** returns to the cut's `ret`. -/
theorem leafOkD_ret [Host] {k : Nat} {g : Nat → BitVec 64} {d : MachineData} {A : Cut2} {tgt : Nat → Option EdgeB}
    {lf : Leaf} (h : leafOkD A tgt lf = true) : lf.stop.RetOk (A.envAt k g d) k := by
  unfold leafOkD at h
  rcases lf with ⟨cs, S, stop⟩
  cases stop with
  | stuck i => trivial
  | _ => exact leafOkB_ret h

theorem w1038_ok : walkOkD c1038 tgt1038 = true := by heavy_decide
theorem wMS_ok : walkOkD cMS tgtMS = true := by heavy_decide
theorem wMR_ok : walkOkD cMR tgtMR = true := by heavy_decide
theorem wS2_ok : walkOkD cS2 tgtS2 = true := by heavy_decide
theorem wJ2_ok : walkOkD cJ2 tgtJ2 = true := by heavy_decide
theorem wWH2_ok : walkOkD cWH2 tgtWH2 = true := by heavy_decide
theorem wWP2_ok : walkOkD cWP2 tgtWP2 = true := by heavy_decide
theorem wWF2_ok : walkOkD cWF2 tgtWF2 = true := by heavy_decide

end

end ProverAsm.Layout.X64.Build
