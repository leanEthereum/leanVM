module

public import ProverAsm.Bus.X64.Products.BL.Edge
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.BL.Edge
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `BL`'s walks of tree 0: the leaves' levels (`layers[0]`, `[2]`, `[4]`), the levels' loop's head, `next`'s `malloc` and `products_into`

Per cut `c` of `c505`, `c528`, `c548`, `c573`, `c574`, `c582`, `c641`, `c603`, `c670`, `c678`, `c737`, the walk `w<c>_0` and the check of its leaves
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

sym_walk_shared w505_0 := run code jumpTargets stops (c505 0).i (c505 0).S
sym_walk_shared w528_0 := run code jumpTargets stops (c528 0).i (c528 0).S
sym_walk_shared w548_0 := run code jumpTargets stops (c548 0).i (c548 0).S
sym_walk_shared w573_0 := run code jumpTargets stops (c573 0).i (c573 0).S
sym_walk_shared w574_0 := run code jumpTargets stops (c574 0).i (c574 0).S
sym_walk_shared w582_0 := run code jumpTargets stops (c582 0).i (c582 0).S
sym_walk_shared w641_0 := run code jumpTargets stops (c641 0).i (c641 0).S
sym_walk_shared w603_0 := run code jumpTargets stops (c603 0).i (c603 0).S
sym_walk_shared w670_0 := run code jumpTargets stops (c670 0).i (c670 0).S
sym_walk_shared w678_0 := run code jumpTargets stops (c678 0).i (c678 0).S
sym_walk_shared w737_0 := run code jumpTargets stops (c737 0).i (c737 0).S

theorem e505_0 : walkB (c505 0) (tgts 0) (run code jumpTargets stops (c505 0).i (c505 0).S) = true := by
  heavy_decide

theorem e528_0 : walkB (c528 0) (tgts 0) (run code jumpTargets stops (c528 0).i (c528 0).S) = true := by
  heavy_decide

theorem e548_0 : walkB (c548 0) (tgts 0) (run code jumpTargets stops (c548 0).i (c548 0).S) = true := by
  heavy_decide

theorem e573_0 : walkB (c573 0) (tgts 0) (run code jumpTargets stops (c573 0).i (c573 0).S) = true := by
  heavy_decide

theorem e574_0 : walkB (c574 0) (tgts 0) (run code jumpTargets stops (c574 0).i (c574 0).S) = true := by
  heavy_decide

theorem e582_0 : walkB (c582 0) (tgts 0) (run code jumpTargets stops (c582 0).i (c582 0).S) = true := by
  heavy_decide

theorem e641_0 : walkB (c641 0) (tgts 0) (run code jumpTargets stops (c641 0).i (c641 0).S) = true := by
  heavy_decide

theorem e603_0 : walkB (c603 0) (tgts 0) (run code jumpTargets stops (c603 0).i (c603 0).S) = true := by
  heavy_decide

theorem e670_0 : walkB (c670 0) (tgts 0) (run code jumpTargets stops (c670 0).i (c670 0).S) = true := by
  heavy_decide

theorem e678_0 : walkB (c678 0) (tgts 0) (run code jumpTargets stops (c678 0).i (c678 0).S) = true := by
  heavy_decide

theorem e737_0 : walkB (c737 0) (tgts 0) (run code jumpTargets stops (c737 0).i (c737 0).S) = true := by
  heavy_decide

/-- The walk from `c505` reaches directive 536 when the `fours`' capacity (ghost 93) is `2^64 - 1`:
`stop536` refutes it. -/
theorem w505_536_0 : ∀ lv, run code jumpTargets stops (c505 0).i (c505 0).S = some lv →
    ∀ l ∈ lv, l.stop = .at 536 → l.conds.head? = some (capMax, true) := by
  intro lv hw; rw [w505_0] at hw; cases hw; decide


end

end ProverAsm.Bus.X64.Products.BL
