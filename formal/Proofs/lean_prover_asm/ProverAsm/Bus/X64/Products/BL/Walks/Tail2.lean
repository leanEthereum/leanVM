module

public import ProverAsm.Bus.X64.Products.BL.Edge
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.BL.Edge
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `BL`'s walks of tree 2: the tail's product, `layers[level + 2]`, the binary root, the frees and the layers' `Vec`'s store

Per cut `c` of `c861`, `c867`, `c873`, `c992`, `c616`, `c618`, `c1117`, `c1130`, `c1132`, `c1183`, `c1196`, `c1206`, `c297`, the walk `w<c>_2` and the check of its leaves
(`walkB`): every leaf at a cut of `tgts 2` passes `edgeOk2`, every call leaf `callOk2` and
returns to the cut's `ret`, every other leaf is at a refuted stop or a call of a stop entry,
decided on the compiled walk. The walks' states are shared (`sym_walk_shared`): the tail's
product's values repeat their subterms. `ok297Rt`: the edge to `R`'s `rt` under explicit ghosts
(`σ297`), for `BL.c297_rt`.
-/

namespace ProverAsm.Bus.X64.Products.BL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

sym_walk_shared w861_2 := run code jumpTargets stops (c861 2).i (c861 2).S
sym_walk_shared w867_2 := run code jumpTargets stops (c867 2).i (c867 2).S
sym_walk_shared w873_2 := run code jumpTargets stops (c873 2).i (c873 2).S
sym_walk_shared w992_2 := run code jumpTargets stops (c992 2).i (c992 2).S
sym_walk_shared w616_2 := run code jumpTargets stops (c616 2).i (c616 2).S
sym_walk_shared w618_2 := run code jumpTargets stops (c618 2).i (c618 2).S
sym_walk_shared w1117_2 := run code jumpTargets stops (c1117 2).i (c1117 2).S
sym_walk_shared w1130_2 := run code jumpTargets stops (c1130 2).i (c1130 2).S
sym_walk_shared w1132_2 := run code jumpTargets stops (c1132 2).i (c1132 2).S
sym_walk_shared w1183_2 := run code jumpTargets stops (c1183 2).i (c1183 2).S
sym_walk_shared w1196_2 := run code jumpTargets stops (c1196 2).i (c1196 2).S
sym_walk_shared w1206_2 := run code jumpTargets stops (c1206 2).i (c1206 2).S
sym_walk_shared w297_2 := run code jumpTargets stops (c297 2).i (c297 2).S

theorem e861_2 : walkB (c861 2) (tgts 2) (run code jumpTargets stops (c861 2).i (c861 2).S) = true := by
  heavy_decide

theorem e867_2 : walkB (c867 2) (tgts 2) (run code jumpTargets stops (c867 2).i (c867 2).S) = true := by
  heavy_decide

theorem e873_2 : walkB (c873 2) (tgts 2) (run code jumpTargets stops (c873 2).i (c873 2).S) = true := by
  heavy_decide

theorem e992_2 : walkB (c992 2) (tgts 2) (run code jumpTargets stops (c992 2).i (c992 2).S) = true := by
  heavy_decide

theorem e616_2 : walkB (c616 2) (tgts 2) (run code jumpTargets stops (c616 2).i (c616 2).S) = true := by
  heavy_decide

theorem e618_2 : walkB (c618 2) (tgts 2) (run code jumpTargets stops (c618 2).i (c618 2).S) = true := by
  heavy_decide

theorem e1117_2 : walkB (c1117 2) (tgts 2) (run code jumpTargets stops (c1117 2).i (c1117 2).S) = true := by
  heavy_decide

theorem e1130_2 : walkB (c1130 2) (tgts 2) (run code jumpTargets stops (c1130 2).i (c1130 2).S) = true := by
  heavy_decide

theorem e1132_2 : walkB (c1132 2) (tgts 2) (run code jumpTargets stops (c1132 2).i (c1132 2).S) = true := by
  heavy_decide

theorem e1183_2 : walkB (c1183 2) (tgts 2) (run code jumpTargets stops (c1183 2).i (c1183 2).S) = true := by
  heavy_decide

theorem e1196_2 : walkB (c1196 2) (tgts 2) (run code jumpTargets stops (c1196 2).i (c1196 2).S) = true := by
  heavy_decide

theorem e1206_2 : walkB (c1206 2) (tgts 2) (run code jumpTargets stops (c1206 2).i (c1206 2).S) = true := by
  heavy_decide

theorem e297_2 : walkB (c297 2) (tgts 2) (run code jumpTargets stops (c297 2).i (c297 2).S) = true := by
  heavy_decide

/-- The edge from tree 2's `c297` to `R`'s `rt`: the three trees' layers' `Vec`s at 672, ghosts 120
to 128 (trees 0 and 1 the ghosts `111` to `116`, tree 2 `layers`' cap `D + 1`, block 44, length). -/
abbrev σ297 : List (Nat × Sym) :=
  [(128, d1), (127, .var 44), (126, d1), (125, .var 116), (124, .var 115), (123, .var 114), (122, .var 113),
    (121, .var 112), (120, .var 111)]

/-- **`c297 2 → rt`**: the walk's leaf passes `edgeOk2` under `σ297`, its writes in the local area. -/
theorem ok297Rt : ((run code jumpTargets stops (c297 2).i (c297 2).S).getD []).all
    (fun l => edgeOk2 σ297 (c297 2) rt 25 l.S [(8, 128, 1496)]) = true := by
  heavy_decide


end

end ProverAsm.Bus.X64.Products.BL
