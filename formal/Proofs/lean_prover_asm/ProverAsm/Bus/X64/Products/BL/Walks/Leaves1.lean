module

public import ProverAsm.Bus.X64.Products.BL.Edge
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.Products.BL.Edge
public meta import Bridge.ProverX64V3Clmul.Code.Bus.GkrProveProductsWith

/-!
# `BL`'s walks of tree 1: the leaves' levels (`layers[0]`, `[2]`, `[4]`), the levels' loop's head, `next`'s `malloc` and `products_into`

Per cut `c` of `c505`, `c528`, `c548`, `c573`, `c574`, `c582`, `c641`, `c603`, `c670`, `c678`, `c737`, the walk `w<c>_1` and the check of its leaves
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

sym_walk_shared w505_1 := run code jumpTargets stops (c505 1).i (c505 1).S
sym_walk_shared w528_1 := run code jumpTargets stops (c528 1).i (c528 1).S
sym_walk_shared w548_1 := run code jumpTargets stops (c548 1).i (c548 1).S
sym_walk_shared w573_1 := run code jumpTargets stops (c573 1).i (c573 1).S
sym_walk_shared w574_1 := run code jumpTargets stops (c574 1).i (c574 1).S
sym_walk_shared w582_1 := run code jumpTargets stops (c582 1).i (c582 1).S
sym_walk_shared w641_1 := run code jumpTargets stops (c641 1).i (c641 1).S
sym_walk_shared w603_1 := run code jumpTargets stops (c603 1).i (c603 1).S
sym_walk_shared w670_1 := run code jumpTargets stops (c670 1).i (c670 1).S
sym_walk_shared w678_1 := run code jumpTargets stops (c678 1).i (c678 1).S
sym_walk_shared w737_1 := run code jumpTargets stops (c737 1).i (c737 1).S

theorem e505_1 : walkB (c505 1) (tgts 1) (run code jumpTargets stops (c505 1).i (c505 1).S) = true := by
  heavy_decide

theorem e528_1 : walkB (c528 1) (tgts 1) (run code jumpTargets stops (c528 1).i (c528 1).S) = true := by
  heavy_decide

theorem e548_1 : walkB (c548 1) (tgts 1) (run code jumpTargets stops (c548 1).i (c548 1).S) = true := by
  heavy_decide

theorem e573_1 : walkB (c573 1) (tgts 1) (run code jumpTargets stops (c573 1).i (c573 1).S) = true := by
  heavy_decide

theorem e574_1 : walkB (c574 1) (tgts 1) (run code jumpTargets stops (c574 1).i (c574 1).S) = true := by
  heavy_decide

theorem e582_1 : walkB (c582 1) (tgts 1) (run code jumpTargets stops (c582 1).i (c582 1).S) = true := by
  heavy_decide

theorem e641_1 : walkB (c641 1) (tgts 1) (run code jumpTargets stops (c641 1).i (c641 1).S) = true := by
  heavy_decide

theorem e603_1 : walkB (c603 1) (tgts 1) (run code jumpTargets stops (c603 1).i (c603 1).S) = true := by
  heavy_decide

theorem e670_1 : walkB (c670 1) (tgts 1) (run code jumpTargets stops (c670 1).i (c670 1).S) = true := by
  heavy_decide

theorem e678_1 : walkB (c678 1) (tgts 1) (run code jumpTargets stops (c678 1).i (c678 1).S) = true := by
  heavy_decide

theorem e737_1 : walkB (c737 1) (tgts 1) (run code jumpTargets stops (c737 1).i (c737 1).S) = true := by
  heavy_decide

/-- The walk from `c505` reaches directive 536 when the `fours`' capacity (ghost 93) is `2^64 - 1`:
`stop536` refutes it. -/
theorem w505_536_1 : ∀ lv, run code jumpTargets stops (c505 1).i (c505 1).S = some lv →
    ∀ l ∈ lv, l.stop = .at 536 → l.conds.head? = some (capMax, true) := by
  intro lv hw; rw [w505_1] at hw; cases hw; decide


end

end ProverAsm.Bus.X64.Products.BL
