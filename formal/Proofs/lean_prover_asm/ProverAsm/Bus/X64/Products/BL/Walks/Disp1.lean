module

public import ProverAsm.Bus.X64.Products.BL.Edge
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.BL.Edge
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `BL`'s walks of tree 1: `next_level`'s dispatch: inline, or on the pool (the wake loop, `drain`, the wait, the locks' release)

Per cut `c` of `c704`, `c748`, `c723`, `c1013`, `c1021`, `c1032`, `c782`, `c787`, `c790`, `c801`, `c1094`, `c853`, the walk `w<c>_1` and the check of its leaves
(`walkB`): every leaf at a cut of `tgts 1` passes `edgeOk2`, every call leaf `callOk2` and
returns to the cut's `ret`, every other leaf is at a refuted stop or a call of a stop entry,
decided on the compiled walk. The walks' states are shared (`sym_walk_shared`): the tail's
product's values repeat their subterms.
-/

namespace ProverAsm.Bus.X64.Products.BL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk_shared w704_1 := run code jumpTargets stops (c704 1).i (c704 1).S
sym_walk_shared w748_1 := run code jumpTargets stops (c748 1).i (c748 1).S
sym_walk_shared w723_1 := run code jumpTargets stops (c723 1).i (c723 1).S
sym_walk_shared w1013_1 := run code jumpTargets stops (c1013 1).i (c1013 1).S
sym_walk_shared w1021_1 := run code jumpTargets stops (c1021 1).i (c1021 1).S
sym_walk_shared w1032_1 := run code jumpTargets stops (c1032 1).i (c1032 1).S
sym_walk_shared w782_1 := run code jumpTargets stops (c782 1).i (c782 1).S
sym_walk_shared w787_1 := run code jumpTargets stops (c787 1).i (c787 1).S
sym_walk_shared w790_1 := run code jumpTargets stops (c790 1).i (c790 1).S
sym_walk_shared w801_1 := run code jumpTargets stops (c801 1).i (c801 1).S
sym_walk_shared w1094_1 := run code jumpTargets stops (c1094 1).i (c1094 1).S
sym_walk_shared w853_1 := run code jumpTargets stops (c853 1).i (c853 1).S

theorem e704_1 : walkB (c704 1) (tgts 1) (run code jumpTargets stops (c704 1).i (c704 1).S) = true := by
  heavy_decide

theorem e748_1 : walkB (c748 1) (tgts 1) (run code jumpTargets stops (c748 1).i (c748 1).S) = true := by
  heavy_decide

theorem e723_1 : walkB (c723 1) (tgts 1) (run code jumpTargets stops (c723 1).i (c723 1).S) = true := by
  heavy_decide

theorem e1013_1 : walkB (c1013 1) (tgts 1) (run code jumpTargets stops (c1013 1).i (c1013 1).S) = true := by
  heavy_decide

theorem e1021_1 : walkB (c1021 1) (tgts 1) (run code jumpTargets stops (c1021 1).i (c1021 1).S) = true := by
  heavy_decide

theorem e1032_1 : walkB (c1032 1) (tgts 1) (run code jumpTargets stops (c1032 1).i (c1032 1).S) = true := by
  heavy_decide

theorem e782_1 : walkB (c782 1) (tgts 1) (run code jumpTargets stops (c782 1).i (c782 1).S) = true := by
  heavy_decide

theorem e787_1 : walkB (c787 1) (tgts 1) (run code jumpTargets stops (c787 1).i (c787 1).S) = true := by
  heavy_decide

theorem e790_1 : walkB (c790 1) (tgts 1) (run code jumpTargets stops (c790 1).i (c790 1).S) = true := by
  heavy_decide

theorem e801_1 : walkB (c801 1) (tgts 1) (run code jumpTargets stops (c801 1).i (c801 1).S) = true := by
  heavy_decide

theorem e1094_1 : walkB (c1094 1) (tgts 1) (run code jumpTargets stops (c1094 1).i (c1094 1).S) = true := by
  heavy_decide

theorem e853_1 : walkB (c853 1) (tgts 1) (run code jumpTargets stops (c853 1).i (c853 1).S) = true := by
  heavy_decide


end

end ProverAsm.Bus.X64.Products.BL
