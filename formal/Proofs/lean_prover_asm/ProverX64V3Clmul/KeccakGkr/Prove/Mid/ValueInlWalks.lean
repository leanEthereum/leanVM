module

public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueInlCuts
public import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.EdgeFast
public meta import ProverX64V3Clmul.KeccakGkr.Prove.Mid.ValueInlCuts
public meta import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.Cfg.EdgeFast
public import ProverAsm.Heavy
public meta import ProverAsm.Heavy
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.WitnessProve

/-!
# `AtInstance::value`'s dispatch: the inline path, its walks (x86-64)

The walks of `ValueInlCuts`, with each leaf's checks against the cut it reaches.
-/

namespace ProverX64V3Clmul.KeccakGkr.Prove

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.KeccakGkr.WitnessProve

set_option Elab.async false

public section

sym_walk w1558 := run code jt (inlCuts ++ stopSites) c1558.i c1558.S
sym_walk w1559 := run code jt (inlCuts ++ stopSites) c1559w.i c1559w.S
sym_walk w1830 := run code jt (inlCuts ++ stopSites) c1830.i c1830.S
sym_walk w1847 := run code jt (inlCuts ++ stopSites) c1847.i c1847.S
sym_walk w1863 := run code jt (inlCuts ++ stopSites) c1863.i c1863.S
sym_walk w1869 := run code jt (inlCuts ++ stopSites) c1869.i c1869.S
sym_walk w1526 := run code jt (inlCuts ++ stopSites) c1526.i c1526.S

end

@[expose] public section

/-- The inline path's writes: the frame, the accumulator, `IN_TASK`. -/
def limI : List (Nat × Nat × Nat) := [(0, 32, 48), (0, 88, 96), (10, 0, 56), (11, 0, 1)]

end

/-! ## The leaves' checks -/

public section

theorem ok_w1558 : edgeOkF 18 [] c1558 c1559 10 w1558.S0 [] = true ∧
    c1558.dirty.all (covered [] [] c1558 c1559) = true := by decide +kernel

theorem ok_w1559 : edgeOkF 18 σClearI c1559w c1830 12 w1559.S1 limI = true ∧
    (c1559w.dirty ++ limI).all (covered σClearI [] c1559w c1830) = true ∧
    w1559.S0.reg .rsp = some (.ptr 0 16) := by decide +kernel

theorem ok_w1830 : edgeOkF 18 σTasksI c1830 c1847 12 w1830.S0 limI = true ∧
    (c1830.dirty ++ limI).all (covered σTasksI [] c1830 c1847) = true := by decide +kernel

theorem ok_w1847_end : edgeOkF 18 [] c1847 c1526 12 w1847.S0 limI = true ∧
    (c1847.dirty ++ limI).all (covered [] [] c1847 c1526) = true := by decide +kernel

theorem ok_w1847_skip : edgeOkF 18 σSkipI c1847 c1847 12 w1847.S0 limI = true ∧
    (c1847.dirty ++ limI).all (covered σSkipI [] c1847 c1847) = true := by decide +kernel

theorem ok_w1847_inner : edgeOkF 18 σInnerI c1847 c1863 12 w1847.S1 limI = true ∧
    (c1847.dirty ++ limI).all (covered σInnerI [] c1847 c1863) = true := by decide +kernel

theorem ok_w1863 : edgeOkF 18 σElemI c1863 c1869 12 w1863.S2 limI = true ∧
    (c1863.dirty ++ limI).all (covered σElemI [] c1863 c1869) = true ∧
    w1863.S0.reg .rsp = some (.ptr 0 16) ∧ w1863.S1.reg .rsp = some (.ptr 0 16) := by
  decide +kernel

theorem ok_w1869_step : edgeOkF 18 σStepI c1869 c1863 12 w1869.S0 limI = true ∧
    (c1869.dirty ++ limI).all (covered σStepI [] c1869 c1863) = true := by decide +kernel

theorem ok_w1869_next : edgeOkF 18 σNextI c1869 c1847 12 w1869.S1 limI = true ∧
    (c1869.dirty ++ limI).all (covered σNextI [] c1869 c1847) = true := by decide +kernel

theorem ok_w1869_end : edgeOkF 18 σBodyI c1869 c1526 12 w1869.S1 limI = true ∧
    (c1869.dirty ++ limI).all (covered σBodyI [] c1869 c1526) = true := by decide +kernel

theorem ok_w1526 : edgeOkF 18 [] c1526 c1529 10 w1526.S0 [(11, 0, 1)] = true ∧
    c1394.dirty.all (covered [] [] c1526 c1529) = true ∧
    ProverX64V3Clmul.Runtime.wroteAt 11 0 1 (.lit 0) w1526.S0.mem = true := by decide +kernel

/-- **The head's cut's words** at the inline path's head: of the ghosts below `150`, each a frame
word the head's walk leaves (`headWord`), the site's slot at code `56` or a GOT slot. -/
theorem c1558_words : c1558.words.all (fun w ↦ w.v.ghostsBelow 150 &&
    (headWord w || decide (w = slotWord) || headGotWord w)) = true := by
  -- as `c1529_words`: `headWord` reads `w1394`'s leaf, which `decide +kernel` does not reduce
  heavy_decide

/-- The regions of `c1394` lie below ghost `150`. -/
theorem c1394_rs : ∀ p ∈ c1394.rs, p.1 < 150 := by decide

end

end ProverX64V3Clmul.KeccakGkr.Prove
