module

public import ProverAsm.Bus.X64.Products.BL.Edge
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.BL.Edge
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `BL`'s walks of tree 1: the tail's product, `layers[level + 2]`, the binary root, the frees and the layers' `Vec`'s store

Per cut `c` of `c861`, `c867`, `c873`, `c992`, `c616`, `c618`, `c1117`, `c1130`, `c1132`, `c1183`, `c1196`, `c1206`, `c297`, the walk `w<c>_1` and the check of its leaves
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

sym_walk_shared w861_1 := run code jumpTargets stops (c861 1).i (c861 1).S
sym_walk_shared w867_1 := run code jumpTargets stops (c867 1).i (c867 1).S
sym_walk_shared w873_1 := run code jumpTargets stops (c873 1).i (c873 1).S
sym_walk_shared w992_1 := run code jumpTargets stops (c992 1).i (c992 1).S
sym_walk_shared w616_1 := run code jumpTargets stops (c616 1).i (c616 1).S
sym_walk_shared w618_1 := run code jumpTargets stops (c618 1).i (c618 1).S
sym_walk_shared w1117_1 := run code jumpTargets stops (c1117 1).i (c1117 1).S
sym_walk_shared w1130_1 := run code jumpTargets stops (c1130 1).i (c1130 1).S
sym_walk_shared w1132_1 := run code jumpTargets stops (c1132 1).i (c1132 1).S
sym_walk_shared w1183_1 := run code jumpTargets stops (c1183 1).i (c1183 1).S
sym_walk_shared w1196_1 := run code jumpTargets stops (c1196 1).i (c1196 1).S
sym_walk_shared w1206_1 := run code jumpTargets stops (c1206 1).i (c1206 1).S
sym_walk_shared w297_1 := run code jumpTargets stops (c297 1).i (c297 1).S

theorem e861_1 : walkB (c861 1) (tgts 1) (run code jumpTargets stops (c861 1).i (c861 1).S) = true := by
  heavy_decide

theorem e867_1 : walkB (c867 1) (tgts 1) (run code jumpTargets stops (c867 1).i (c867 1).S) = true := by
  heavy_decide

theorem e873_1 : walkB (c873 1) (tgts 1) (run code jumpTargets stops (c873 1).i (c873 1).S) = true := by
  heavy_decide

theorem e992_1 : walkB (c992 1) (tgts 1) (run code jumpTargets stops (c992 1).i (c992 1).S) = true := by
  heavy_decide

theorem e616_1 : walkB (c616 1) (tgts 1) (run code jumpTargets stops (c616 1).i (c616 1).S) = true := by
  heavy_decide

theorem e618_1 : walkB (c618 1) (tgts 1) (run code jumpTargets stops (c618 1).i (c618 1).S) = true := by
  heavy_decide

theorem e1117_1 : walkB (c1117 1) (tgts 1) (run code jumpTargets stops (c1117 1).i (c1117 1).S) = true := by
  heavy_decide

theorem e1130_1 : walkB (c1130 1) (tgts 1) (run code jumpTargets stops (c1130 1).i (c1130 1).S) = true := by
  heavy_decide

theorem e1132_1 : walkB (c1132 1) (tgts 1) (run code jumpTargets stops (c1132 1).i (c1132 1).S) = true := by
  heavy_decide

theorem e1183_1 : walkB (c1183 1) (tgts 1) (run code jumpTargets stops (c1183 1).i (c1183 1).S) = true := by
  heavy_decide

theorem e1196_1 : walkB (c1196 1) (tgts 1) (run code jumpTargets stops (c1196 1).i (c1196 1).S) = true := by
  heavy_decide

theorem e1206_1 : walkB (c1206 1) (tgts 1) (run code jumpTargets stops (c1206 1).i (c1206 1).S) = true := by
  heavy_decide

theorem e297_1 : walkB (c297 1) (tgts 1) (run code jumpTargets stops (c297 1).i (c297 1).S) = true := by
  heavy_decide


end

end ProverAsm.Bus.X64.Products.BL
