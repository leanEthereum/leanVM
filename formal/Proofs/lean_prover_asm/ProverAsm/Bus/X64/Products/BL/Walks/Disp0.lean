module

public import ProverAsm.Bus.X64.Products.BL.Edge
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.BL.Edge
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `BL`'s walks of tree 0: `next_level`'s dispatch: inline, or on the pool (the wake loop, `drain`, the wait, the locks' release)

Per cut `c` of `c704`, `c748`, `c723`, `c1013`, `c1021`, `c1032`, `c782`, `c787`, `c790`, `c801`, `c1094`, `c853`, the walk `w<c>_0` and the check of its leaves
(`walkB`): every leaf at a cut of `tgts 0` passes `edgeOk2`, every call leaf `callOk2` and
returns to the cut's `ret`, every other leaf is at a refuted stop or a call of a stop entry,
decided on the compiled walk. The walks' states are shared (`sym_walk_shared`): the tail's
product's values repeat their subterms.
-/

namespace ProverAsm.Bus.X64.Products.BL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk_shared w704_0 := run code jumpTargets stops (c704 0).i (c704 0).S
sym_walk_shared w748_0 := run code jumpTargets stops (c748 0).i (c748 0).S
sym_walk_shared w723_0 := run code jumpTargets stops (c723 0).i (c723 0).S
sym_walk_shared w1013_0 := run code jumpTargets stops (c1013 0).i (c1013 0).S
sym_walk_shared w1021_0 := run code jumpTargets stops (c1021 0).i (c1021 0).S
sym_walk_shared w1032_0 := run code jumpTargets stops (c1032 0).i (c1032 0).S
sym_walk_shared w782_0 := run code jumpTargets stops (c782 0).i (c782 0).S
sym_walk_shared w787_0 := run code jumpTargets stops (c787 0).i (c787 0).S
sym_walk_shared w790_0 := run code jumpTargets stops (c790 0).i (c790 0).S
sym_walk_shared w801_0 := run code jumpTargets stops (c801 0).i (c801 0).S
sym_walk_shared w1094_0 := run code jumpTargets stops (c1094 0).i (c1094 0).S
sym_walk_shared w853_0 := run code jumpTargets stops (c853 0).i (c853 0).S

theorem e704_0 : walkB (c704 0) (tgts 0) (run code jumpTargets stops (c704 0).i (c704 0).S) = true := by
  heavy_decide

theorem e748_0 : walkB (c748 0) (tgts 0) (run code jumpTargets stops (c748 0).i (c748 0).S) = true := by
  heavy_decide

theorem e723_0 : walkB (c723 0) (tgts 0) (run code jumpTargets stops (c723 0).i (c723 0).S) = true := by
  heavy_decide

theorem e1013_0 : walkB (c1013 0) (tgts 0) (run code jumpTargets stops (c1013 0).i (c1013 0).S) = true := by
  heavy_decide

theorem e1021_0 : walkB (c1021 0) (tgts 0) (run code jumpTargets stops (c1021 0).i (c1021 0).S) = true := by
  heavy_decide

theorem e1032_0 : walkB (c1032 0) (tgts 0) (run code jumpTargets stops (c1032 0).i (c1032 0).S) = true := by
  heavy_decide

theorem e782_0 : walkB (c782 0) (tgts 0) (run code jumpTargets stops (c782 0).i (c782 0).S) = true := by
  heavy_decide

theorem e787_0 : walkB (c787 0) (tgts 0) (run code jumpTargets stops (c787 0).i (c787 0).S) = true := by
  heavy_decide

theorem e790_0 : walkB (c790 0) (tgts 0) (run code jumpTargets stops (c790 0).i (c790 0).S) = true := by
  heavy_decide

theorem e801_0 : walkB (c801 0) (tgts 0) (run code jumpTargets stops (c801 0).i (c801 0).S) = true := by
  heavy_decide

theorem e1094_0 : walkB (c1094 0) (tgts 0) (run code jumpTargets stops (c1094 0).i (c1094 0).S) = true := by
  heavy_decide

theorem e853_0 : walkB (c853 0) (tgts 0) (run code jumpTargets stops (c853 0).i (c853 0).S) = true := by
  heavy_decide


end

end ProverAsm.Bus.X64.Products.BL
