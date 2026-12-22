module

public import ProverAsm.Bus.X64.Products.BL.Edge
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.BL.Edge
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `BL`'s walks of tree 0: the stash of the `Leaves`' words and the fill of the `D` empty headers

Per cut `c` of `c339`, `c357`, `c375`, `c389`, `c453`, `c460`, `c468`, `c487`, `c494`, the walk `w<c>_0` and the check of its leaves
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

sym_walk_shared w339_0 := run code jumpTargets stops (c339 0).i (c339 0).S
sym_walk_shared w357_0 := run code jumpTargets stops (c357 0).i (c357 0).S
sym_walk_shared w375_0 := run code jumpTargets stops (c375 0).i (c375 0).S
sym_walk_shared w389_0 := run code jumpTargets stops (c389 0).i (c389 0).S
sym_walk_shared w453_0 := run code jumpTargets stops (c453 0).i (c453 0).S
sym_walk_shared w460_0 := run code jumpTargets stops (c460 0).i (c460 0).S
sym_walk_shared w468_0 := run code jumpTargets stops (c468 0).i (c468 0).S
sym_walk_shared w487_0 := run code jumpTargets stops (c487 0).i (c487 0).S
sym_walk_shared w494_0 := run code jumpTargets stops (c494 0).i (c494 0).S

theorem e339_0 : walkB (c339 0) (tgts 0) (run code jumpTargets stops (c339 0).i (c339 0).S) = true := by
  heavy_decide

theorem e357_0 : walkB (c357 0) (tgts 0) (run code jumpTargets stops (c357 0).i (c357 0).S) = true := by
  heavy_decide

theorem e375_0 : walkB (c375 0) (tgts 0) (run code jumpTargets stops (c375 0).i (c375 0).S) = true := by
  heavy_decide

theorem e389_0 : walkB (c389 0) (tgts 0) (run code jumpTargets stops (c389 0).i (c389 0).S) = true := by
  heavy_decide

theorem e453_0 : walkB (c453 0) (tgts 0) (run code jumpTargets stops (c453 0).i (c453 0).S) = true := by
  heavy_decide

theorem e460_0 : walkB (c460 0) (tgts 0) (run code jumpTargets stops (c460 0).i (c460 0).S) = true := by
  heavy_decide

theorem e468_0 : walkB (c468 0) (tgts 0) (run code jumpTargets stops (c468 0).i (c468 0).S) = true := by
  heavy_decide

theorem e487_0 : walkB (c487 0) (tgts 0) (run code jumpTargets stops (c487 0).i (c487 0).S) = true := by
  heavy_decide

theorem e494_0 : walkB (c494 0) (tgts 0) (run code jumpTargets stops (c494 0).i (c494 0).S) = true := by
  heavy_decide

/-- The walk from `c389` reaches directive 403 when `D`'s bits `112` are not `48`: `stop403` refutes it. -/
theorem w389_403_0 : ∀ lv, run code jumpTargets stops (c389 0).i (c389 0).S = some lv →
    ∀ l ∈ lv, l.stop = .at 403 → l.conds.head? = some (d112eq, false) := by
  intro lv hw; rw [w389_0] at hw; cases hw; decide


end

end ProverAsm.Bus.X64.Products.BL
