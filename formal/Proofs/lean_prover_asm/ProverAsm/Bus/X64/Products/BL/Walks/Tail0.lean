module

public import ProverAsm.Bus.X64.Products.BL.Edge
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.BL.Edge
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `BL`'s walks of tree 0: the tail's product, `layers[level + 2]`, the binary root, the frees and the layers' `Vec`'s store

Per cut `c` of `c861`, `c867`, `c873`, `c992`, `c616`, `c1117`, `c1130`, `c1183`, `c1196`, `c1206`, `c297`, the walk `w<c>_0` and the check of its leaves
(`walkOk`): every leaf at a cut of `tgts 0` passes `edgeOk2`, every other `.at` leaf is at a refuted
stop, decided on the compiled walk. The walks' states are shared (`sym_walk_shared`): the tail's
product's values repeat their subterms.
-/

namespace ProverAsm.Bus.X64.Products.BL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk_shared w861_0 := run code jumpTargets stops (c861 0).i (c861 0).S
sym_walk_shared w867_0 := run code jumpTargets stops (c867 0).i (c867 0).S
sym_walk_shared w873_0 := run code jumpTargets stops (c873 0).i (c873 0).S
sym_walk_shared w992_0 := run code jumpTargets stops (c992 0).i (c992 0).S
sym_walk_shared w616_0 := run code jumpTargets stops (c616 0).i (c616 0).S
sym_walk_shared w1117_0 := run code jumpTargets stops (c1117 0).i (c1117 0).S
sym_walk_shared w1130_0 := run code jumpTargets stops (c1130 0).i (c1130 0).S
sym_walk_shared w1183_0 := run code jumpTargets stops (c1183 0).i (c1183 0).S
sym_walk_shared w1196_0 := run code jumpTargets stops (c1196 0).i (c1196 0).S
sym_walk_shared w1206_0 := run code jumpTargets stops (c1206 0).i (c1206 0).S
sym_walk_shared w297_0 := run code jumpTargets stops (c297 0).i (c297 0).S

theorem e861_0 : walkOk (c861 0) (tgts 0) (run code jumpTargets stops (c861 0).i (c861 0).S) = true := by
  heavy_decide

theorem e867_0 : walkOk (c867 0) (tgts 0) (run code jumpTargets stops (c867 0).i (c867 0).S) = true := by
  heavy_decide

theorem e873_0 : walkOk (c873 0) (tgts 0) (run code jumpTargets stops (c873 0).i (c873 0).S) = true := by
  heavy_decide

theorem e992_0 : walkOk (c992 0) (tgts 0) (run code jumpTargets stops (c992 0).i (c992 0).S) = true := by
  heavy_decide

theorem e616_0 : walkOk (c616 0) (tgts 0) (run code jumpTargets stops (c616 0).i (c616 0).S) = true := by
  heavy_decide

theorem e1117_0 : walkOk (c1117 0) (tgts 0) (run code jumpTargets stops (c1117 0).i (c1117 0).S) = true := by
  heavy_decide

theorem e1130_0 : walkOk (c1130 0) (tgts 0) (run code jumpTargets stops (c1130 0).i (c1130 0).S) = true := by
  heavy_decide

theorem e1183_0 : walkOk (c1183 0) (tgts 0) (run code jumpTargets stops (c1183 0).i (c1183 0).S) = true := by
  heavy_decide

theorem e1196_0 : walkOk (c1196 0) (tgts 0) (run code jumpTargets stops (c1196 0).i (c1196 0).S) = true := by
  heavy_decide

theorem e1206_0 : walkOk (c1206 0) (tgts 0) (run code jumpTargets stops (c1206 0).i (c1206 0).S) = true := by
  heavy_decide

theorem e297_0 : walkOk (c297 0) (tgts 0) (run code jumpTargets stops (c297 0).i (c297 0).S) = true := by
  heavy_decide


end

end ProverAsm.Bus.X64.Products.BL
