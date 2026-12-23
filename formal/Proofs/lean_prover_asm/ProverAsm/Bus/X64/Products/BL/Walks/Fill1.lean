module

public import ProverAsm.Bus.X64.Products.BL.Edge
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.BL.Edge
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `BL`'s walks of tree 1: the stash of the `Leaves`' words and the fill of the `D` empty headers

Per cut `c` of `c339`, `c357`, `c375`, `c389`, `c453`, `c460`, `c468`, `c487`, `c494`, the walk `w<c>_1` and the check of its leaves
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

sym_walk_shared w339_1 := run code jumpTargets stops (c339 1).i (c339 1).S
sym_walk_shared w357_1 := run code jumpTargets stops (c357 1).i (c357 1).S
sym_walk_shared w375_1 := run code jumpTargets stops (c375 1).i (c375 1).S
sym_walk_shared w389_1 := run code jumpTargets stops (c389 1).i (c389 1).S
sym_walk_shared w453_1 := run code jumpTargets stops (c453 1).i (c453 1).S
sym_walk_shared w460_1 := run code jumpTargets stops (c460 1).i (c460 1).S
sym_walk_shared w468_1 := run code jumpTargets stops (c468 1).i (c468 1).S
sym_walk_shared w487_1 := run code jumpTargets stops (c487 1).i (c487 1).S
sym_walk_shared w494_1 := run code jumpTargets stops (c494 1).i (c494 1).S

theorem e339_1 : walkB (c339 1) (tgts 1) (run code jumpTargets stops (c339 1).i (c339 1).S) = true := by
  heavy_decide

theorem e357_1 : walkB (c357 1) (tgts 1) (run code jumpTargets stops (c357 1).i (c357 1).S) = true := by
  heavy_decide

theorem e375_1 : walkB (c375 1) (tgts 1) (run code jumpTargets stops (c375 1).i (c375 1).S) = true := by
  heavy_decide

theorem e389_1 : walkB (c389 1) (tgts 1) (run code jumpTargets stops (c389 1).i (c389 1).S) = true := by
  heavy_decide

theorem e453_1 : walkB (c453 1) (tgts 1) (run code jumpTargets stops (c453 1).i (c453 1).S) = true := by
  heavy_decide

theorem e460_1 : walkB (c460 1) (tgts 1) (run code jumpTargets stops (c460 1).i (c460 1).S) = true := by
  heavy_decide

theorem e468_1 : walkB (c468 1) (tgts 1) (run code jumpTargets stops (c468 1).i (c468 1).S) = true := by
  heavy_decide

theorem e487_1 : walkB (c487 1) (tgts 1) (run code jumpTargets stops (c487 1).i (c487 1).S) = true := by
  heavy_decide

theorem e494_1 : walkB (c494 1) (tgts 1) (run code jumpTargets stops (c494 1).i (c494 1).S) = true := by
  heavy_decide

/-- The walk from `c389` reaches directive 403 when `D`'s bits `112` are not `48`: `stop403` refutes it. -/
theorem w389_403_1 : ∀ lv, run code jumpTargets stops (c389 1).i (c389 1).S = some lv →
    ∀ l ∈ lv, l.stop = .at 403 → l.conds.head? = some (d112eq, false) := by
  intro lv hw; rw [w389_1] at hw; cases hw; decide


end

end ProverAsm.Bus.X64.Products.BL
