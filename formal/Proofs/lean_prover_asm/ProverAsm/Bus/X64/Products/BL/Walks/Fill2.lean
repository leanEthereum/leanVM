module

public import ProverAsm.Bus.X64.Products.BL.Edge
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.BL.Edge
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `BL`'s walks of tree 2: the stash of the `Leaves`' words and the fill of the `D` empty headers

Per cut `c` of `c339`, `c357`, `c375`, `c389`, `c453`, `c460`, `c468`, `c487`, `c494`, the walk `w<c>_2` and the check of its leaves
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

sym_walk_shared w339_2 := run code jumpTargets stops (c339 2).i (c339 2).S
sym_walk_shared w357_2 := run code jumpTargets stops (c357 2).i (c357 2).S
sym_walk_shared w375_2 := run code jumpTargets stops (c375 2).i (c375 2).S
sym_walk_shared w389_2 := run code jumpTargets stops (c389 2).i (c389 2).S
sym_walk_shared w453_2 := run code jumpTargets stops (c453 2).i (c453 2).S
sym_walk_shared w460_2 := run code jumpTargets stops (c460 2).i (c460 2).S
sym_walk_shared w468_2 := run code jumpTargets stops (c468 2).i (c468 2).S
sym_walk_shared w487_2 := run code jumpTargets stops (c487 2).i (c487 2).S
sym_walk_shared w494_2 := run code jumpTargets stops (c494 2).i (c494 2).S

theorem e339_2 : walkB (c339 2) (tgts 2) (run code jumpTargets stops (c339 2).i (c339 2).S) = true := by
  heavy_decide

theorem e357_2 : walkB (c357 2) (tgts 2) (run code jumpTargets stops (c357 2).i (c357 2).S) = true := by
  heavy_decide

theorem e375_2 : walkB (c375 2) (tgts 2) (run code jumpTargets stops (c375 2).i (c375 2).S) = true := by
  heavy_decide

theorem e389_2 : walkB (c389 2) (tgts 2) (run code jumpTargets stops (c389 2).i (c389 2).S) = true := by
  heavy_decide

theorem e453_2 : walkB (c453 2) (tgts 2) (run code jumpTargets stops (c453 2).i (c453 2).S) = true := by
  heavy_decide

theorem e460_2 : walkB (c460 2) (tgts 2) (run code jumpTargets stops (c460 2).i (c460 2).S) = true := by
  heavy_decide

theorem e468_2 : walkB (c468 2) (tgts 2) (run code jumpTargets stops (c468 2).i (c468 2).S) = true := by
  heavy_decide

theorem e487_2 : walkB (c487 2) (tgts 2) (run code jumpTargets stops (c487 2).i (c487 2).S) = true := by
  heavy_decide

theorem e494_2 : walkB (c494 2) (tgts 2) (run code jumpTargets stops (c494 2).i (c494 2).S) = true := by
  heavy_decide

/-- The walk from `c389` reaches directive 403 when `D`'s bits `112` are not `48`: `stop403` refutes it. -/
theorem w389_403_2 : ∀ lv, run code jumpTargets stops (c389 2).i (c389 2).S = some lv →
    ∀ l ∈ lv, l.stop = .at 403 → l.conds.head? = some (d112eq, false) := by
  intro lv hw; rw [w389_2] at hw; cases hw; decide


end

end ProverAsm.Bus.X64.Products.BL
