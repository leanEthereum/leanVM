module

public import ProverAsm.Bus.X64.Products.BL.Edge
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.BL.Edge
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `BL`'s walks of tree 2: `next_level`'s dispatch: inline, or on the pool (the wake loop, `drain`, the wait, the locks' release)

Per cut `c` of `c704`, `c748`, `c723`, `c1013`, `c1021`, `c1032`, `c782`, `c787`, `c790`, `c801`, `c1094`, `c853`, the walk `w<c>_2` and the check of its leaves
(`walkB`): every leaf at a cut of `tgts 2` passes `edgeOk2`, every call leaf `callOk2` and
returns to the cut's `ret`, every other leaf is at a refuted stop or a call of a stop entry,
decided on the compiled walk. The walks' states are shared (`sym_walk_shared`): the tail's
product's values repeat their subterms.
-/

namespace ProverAsm.Bus.X64.Products.BL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk_shared w704_2 := run code jumpTargets stops (c704 2).i (c704 2).S
sym_walk_shared w748_2 := run code jumpTargets stops (c748 2).i (c748 2).S
sym_walk_shared w723_2 := run code jumpTargets stops (c723 2).i (c723 2).S
sym_walk_shared w1013_2 := run code jumpTargets stops (c1013 2).i (c1013 2).S
sym_walk_shared w1021_2 := run code jumpTargets stops (c1021 2).i (c1021 2).S
sym_walk_shared w1032_2 := run code jumpTargets stops (c1032 2).i (c1032 2).S
sym_walk_shared w782_2 := run code jumpTargets stops (c782 2).i (c782 2).S
sym_walk_shared w787_2 := run code jumpTargets stops (c787 2).i (c787 2).S
sym_walk_shared w790_2 := run code jumpTargets stops (c790 2).i (c790 2).S
sym_walk_shared w801_2 := run code jumpTargets stops (c801 2).i (c801 2).S
sym_walk_shared w1094_2 := run code jumpTargets stops (c1094 2).i (c1094 2).S
sym_walk_shared w853_2 := run code jumpTargets stops (c853 2).i (c853 2).S

theorem e704_2 : walkB (c704 2) (tgts 2) (run code jumpTargets stops (c704 2).i (c704 2).S) = true := by
  heavy_decide

theorem e748_2 : walkB (c748 2) (tgts 2) (run code jumpTargets stops (c748 2).i (c748 2).S) = true := by
  heavy_decide

theorem e723_2 : walkB (c723 2) (tgts 2) (run code jumpTargets stops (c723 2).i (c723 2).S) = true := by
  heavy_decide

theorem e1013_2 : walkB (c1013 2) (tgts 2) (run code jumpTargets stops (c1013 2).i (c1013 2).S) = true := by
  heavy_decide

theorem e1021_2 : walkB (c1021 2) (tgts 2) (run code jumpTargets stops (c1021 2).i (c1021 2).S) = true := by
  heavy_decide

theorem e1032_2 : walkB (c1032 2) (tgts 2) (run code jumpTargets stops (c1032 2).i (c1032 2).S) = true := by
  heavy_decide

theorem e782_2 : walkB (c782 2) (tgts 2) (run code jumpTargets stops (c782 2).i (c782 2).S) = true := by
  heavy_decide

theorem e787_2 : walkB (c787 2) (tgts 2) (run code jumpTargets stops (c787 2).i (c787 2).S) = true := by
  heavy_decide

theorem e790_2 : walkB (c790 2) (tgts 2) (run code jumpTargets stops (c790 2).i (c790 2).S) = true := by
  heavy_decide

theorem e801_2 : walkB (c801 2) (tgts 2) (run code jumpTargets stops (c801 2).i (c801 2).S) = true := by
  heavy_decide

theorem e1094_2 : walkB (c1094 2) (tgts 2) (run code jumpTargets stops (c1094 2).i (c1094 2).S) = true := by
  heavy_decide

theorem e853_2 : walkB (c853 2) (tgts 2) (run code jumpTargets stops (c853 2).i (c853 2).S) = true := by
  heavy_decide


end

end ProverAsm.Bus.X64.Products.BL
