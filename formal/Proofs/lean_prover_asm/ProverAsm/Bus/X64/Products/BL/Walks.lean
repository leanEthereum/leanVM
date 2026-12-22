module

public import ProverAsm.Bus.X64.Products.BL.Walks.Head0
public import ProverAsm.Bus.X64.Products.BL.Walks.Head1
public import ProverAsm.Bus.X64.Products.BL.Walks.Head2
public import ProverAsm.Bus.X64.Products.BL.Walks.Fill0
public import ProverAsm.Bus.X64.Products.BL.Walks.Fill1
public import ProverAsm.Bus.X64.Products.BL.Walks.Fill2
public import ProverAsm.Bus.X64.Products.BL.Walks.Leaves0
public import ProverAsm.Bus.X64.Products.BL.Walks.Leaves1
public import ProverAsm.Bus.X64.Products.BL.Walks.Leaves2
public import ProverAsm.Bus.X64.Products.BL.Walks.Tail0
public import ProverAsm.Bus.X64.Products.BL.Walks.Tail1
public import ProverAsm.Bus.X64.Products.BL.Walks.Tail2
public import ProverAsm.Bus.X64.Products.BL.Walks.Disp0
public import ProverAsm.Bus.X64.Products.BL.Walks.Disp1
public import ProverAsm.Bus.X64.Products.BL.Walks.Disp2

/-!
# `BL`'s walks: every edge, for the three trees

Per cut `c` of `cuts t` and the head, `e<c>` (`eHead`): the walk from `c t` passes `walkB` for `t = 0, 1, 2` (the trees'
modules `Walks/<part><t>`). `w389_403` and `w505_536`: the walks reach the refuted stops 403 and 536
only under the condition `stop403` and `stop536` refute.
-/

namespace ProverAsm.Bus.X64.Products.BL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

public section

theorem eHead : ∀ t < 3, walkB (head t) (tgts t) (run code jumpTargets stops (head t).i (head t).S) = true
  | 0, _ => eHead_0
  | 1, _ => eHead_1
  | 2, _ => eHead_2
  | _ + 3, h => absurd h (by omega)

theorem e339 : ∀ t < 3, walkB (c339 t) (tgts t) (run code jumpTargets stops (c339 t).i (c339 t).S) = true
  | 0, _ => e339_0
  | 1, _ => e339_1
  | 2, _ => e339_2
  | _ + 3, h => absurd h (by omega)

theorem e357 : ∀ t < 3, walkB (c357 t) (tgts t) (run code jumpTargets stops (c357 t).i (c357 t).S) = true
  | 0, _ => e357_0
  | 1, _ => e357_1
  | 2, _ => e357_2
  | _ + 3, h => absurd h (by omega)

theorem e375 : ∀ t < 3, walkB (c375 t) (tgts t) (run code jumpTargets stops (c375 t).i (c375 t).S) = true
  | 0, _ => e375_0
  | 1, _ => e375_1
  | 2, _ => e375_2
  | _ + 3, h => absurd h (by omega)

theorem e389 : ∀ t < 3, walkB (c389 t) (tgts t) (run code jumpTargets stops (c389 t).i (c389 t).S) = true
  | 0, _ => e389_0
  | 1, _ => e389_1
  | 2, _ => e389_2
  | _ + 3, h => absurd h (by omega)

theorem e453 : ∀ t < 3, walkB (c453 t) (tgts t) (run code jumpTargets stops (c453 t).i (c453 t).S) = true
  | 0, _ => e453_0
  | 1, _ => e453_1
  | 2, _ => e453_2
  | _ + 3, h => absurd h (by omega)

theorem e460 : ∀ t < 3, walkB (c460 t) (tgts t) (run code jumpTargets stops (c460 t).i (c460 t).S) = true
  | 0, _ => e460_0
  | 1, _ => e460_1
  | 2, _ => e460_2
  | _ + 3, h => absurd h (by omega)

theorem e468 : ∀ t < 3, walkB (c468 t) (tgts t) (run code jumpTargets stops (c468 t).i (c468 t).S) = true
  | 0, _ => e468_0
  | 1, _ => e468_1
  | 2, _ => e468_2
  | _ + 3, h => absurd h (by omega)

theorem e487 : ∀ t < 3, walkB (c487 t) (tgts t) (run code jumpTargets stops (c487 t).i (c487 t).S) = true
  | 0, _ => e487_0
  | 1, _ => e487_1
  | 2, _ => e487_2
  | _ + 3, h => absurd h (by omega)

theorem e494 : ∀ t < 3, walkB (c494 t) (tgts t) (run code jumpTargets stops (c494 t).i (c494 t).S) = true
  | 0, _ => e494_0
  | 1, _ => e494_1
  | 2, _ => e494_2
  | _ + 3, h => absurd h (by omega)

theorem e505 : ∀ t < 3, walkB (c505 t) (tgts t) (run code jumpTargets stops (c505 t).i (c505 t).S) = true
  | 0, _ => e505_0
  | 1, _ => e505_1
  | 2, _ => e505_2
  | _ + 3, h => absurd h (by omega)

theorem e528 : ∀ t < 3, walkB (c528 t) (tgts t) (run code jumpTargets stops (c528 t).i (c528 t).S) = true
  | 0, _ => e528_0
  | 1, _ => e528_1
  | 2, _ => e528_2
  | _ + 3, h => absurd h (by omega)

theorem e548 : ∀ t < 3, walkB (c548 t) (tgts t) (run code jumpTargets stops (c548 t).i (c548 t).S) = true
  | 0, _ => e548_0
  | 1, _ => e548_1
  | 2, _ => e548_2
  | _ + 3, h => absurd h (by omega)

theorem e573 : ∀ t < 3, walkB (c573 t) (tgts t) (run code jumpTargets stops (c573 t).i (c573 t).S) = true
  | 0, _ => e573_0
  | 1, _ => e573_1
  | 2, _ => e573_2
  | _ + 3, h => absurd h (by omega)

theorem e574 : ∀ t < 3, walkB (c574 t) (tgts t) (run code jumpTargets stops (c574 t).i (c574 t).S) = true
  | 0, _ => e574_0
  | 1, _ => e574_1
  | 2, _ => e574_2
  | _ + 3, h => absurd h (by omega)

theorem e582 : ∀ t < 3, walkB (c582 t) (tgts t) (run code jumpTargets stops (c582 t).i (c582 t).S) = true
  | 0, _ => e582_0
  | 1, _ => e582_1
  | 2, _ => e582_2
  | _ + 3, h => absurd h (by omega)

theorem e641 : ∀ t < 3, walkB (c641 t) (tgts t) (run code jumpTargets stops (c641 t).i (c641 t).S) = true
  | 0, _ => e641_0
  | 1, _ => e641_1
  | 2, _ => e641_2
  | _ + 3, h => absurd h (by omega)

theorem e603 : ∀ t < 3, walkB (c603 t) (tgts t) (run code jumpTargets stops (c603 t).i (c603 t).S) = true
  | 0, _ => e603_0
  | 1, _ => e603_1
  | 2, _ => e603_2
  | _ + 3, h => absurd h (by omega)

theorem e670 : ∀ t < 3, walkB (c670 t) (tgts t) (run code jumpTargets stops (c670 t).i (c670 t).S) = true
  | 0, _ => e670_0
  | 1, _ => e670_1
  | 2, _ => e670_2
  | _ + 3, h => absurd h (by omega)

theorem e678 : ∀ t < 3, walkB (c678 t) (tgts t) (run code jumpTargets stops (c678 t).i (c678 t).S) = true
  | 0, _ => e678_0
  | 1, _ => e678_1
  | 2, _ => e678_2
  | _ + 3, h => absurd h (by omega)

theorem e737 : ∀ t < 3, walkB (c737 t) (tgts t) (run code jumpTargets stops (c737 t).i (c737 t).S) = true
  | 0, _ => e737_0
  | 1, _ => e737_1
  | 2, _ => e737_2
  | _ + 3, h => absurd h (by omega)

theorem e861 : ∀ t < 3, walkB (c861 t) (tgts t) (run code jumpTargets stops (c861 t).i (c861 t).S) = true
  | 0, _ => e861_0
  | 1, _ => e861_1
  | 2, _ => e861_2
  | _ + 3, h => absurd h (by omega)

theorem e867 : ∀ t < 3, walkB (c867 t) (tgts t) (run code jumpTargets stops (c867 t).i (c867 t).S) = true
  | 0, _ => e867_0
  | 1, _ => e867_1
  | 2, _ => e867_2
  | _ + 3, h => absurd h (by omega)

theorem e873 : ∀ t < 3, walkB (c873 t) (tgts t) (run code jumpTargets stops (c873 t).i (c873 t).S) = true
  | 0, _ => e873_0
  | 1, _ => e873_1
  | 2, _ => e873_2
  | _ + 3, h => absurd h (by omega)

theorem e992 : ∀ t < 3, walkB (c992 t) (tgts t) (run code jumpTargets stops (c992 t).i (c992 t).S) = true
  | 0, _ => e992_0
  | 1, _ => e992_1
  | 2, _ => e992_2
  | _ + 3, h => absurd h (by omega)

theorem e616 : ∀ t < 3, walkB (c616 t) (tgts t) (run code jumpTargets stops (c616 t).i (c616 t).S) = true
  | 0, _ => e616_0
  | 1, _ => e616_1
  | 2, _ => e616_2
  | _ + 3, h => absurd h (by omega)

theorem e618 : ∀ t < 3, walkB (c618 t) (tgts t) (run code jumpTargets stops (c618 t).i (c618 t).S) = true
  | 0, _ => e618_0
  | 1, _ => e618_1
  | 2, _ => e618_2
  | _ + 3, h => absurd h (by omega)

theorem e1117 : ∀ t < 3, walkB (c1117 t) (tgts t) (run code jumpTargets stops (c1117 t).i (c1117 t).S) = true
  | 0, _ => e1117_0
  | 1, _ => e1117_1
  | 2, _ => e1117_2
  | _ + 3, h => absurd h (by omega)

theorem e1130 : ∀ t < 3, walkB (c1130 t) (tgts t) (run code jumpTargets stops (c1130 t).i (c1130 t).S) = true
  | 0, _ => e1130_0
  | 1, _ => e1130_1
  | 2, _ => e1130_2
  | _ + 3, h => absurd h (by omega)

theorem e1132 : ∀ t < 3, walkB (c1132 t) (tgts t) (run code jumpTargets stops (c1132 t).i (c1132 t).S) = true
  | 0, _ => e1132_0
  | 1, _ => e1132_1
  | 2, _ => e1132_2
  | _ + 3, h => absurd h (by omega)

theorem e1183 : ∀ t < 3, walkB (c1183 t) (tgts t) (run code jumpTargets stops (c1183 t).i (c1183 t).S) = true
  | 0, _ => e1183_0
  | 1, _ => e1183_1
  | 2, _ => e1183_2
  | _ + 3, h => absurd h (by omega)

theorem e1196 : ∀ t < 3, walkB (c1196 t) (tgts t) (run code jumpTargets stops (c1196 t).i (c1196 t).S) = true
  | 0, _ => e1196_0
  | 1, _ => e1196_1
  | 2, _ => e1196_2
  | _ + 3, h => absurd h (by omega)

theorem e1206 : ∀ t < 3, walkB (c1206 t) (tgts t) (run code jumpTargets stops (c1206 t).i (c1206 t).S) = true
  | 0, _ => e1206_0
  | 1, _ => e1206_1
  | 2, _ => e1206_2
  | _ + 3, h => absurd h (by omega)

theorem e297 : ∀ t < 3, walkB (c297 t) (tgts t) (run code jumpTargets stops (c297 t).i (c297 t).S) = true
  | 0, _ => e297_0
  | 1, _ => e297_1
  | 2, _ => e297_2
  | _ + 3, h => absurd h (by omega)

theorem e704 : ∀ t < 3, walkB (c704 t) (tgts t) (run code jumpTargets stops (c704 t).i (c704 t).S) = true
  | 0, _ => e704_0
  | 1, _ => e704_1
  | 2, _ => e704_2
  | _ + 3, h => absurd h (by omega)

theorem e748 : ∀ t < 3, walkB (c748 t) (tgts t) (run code jumpTargets stops (c748 t).i (c748 t).S) = true
  | 0, _ => e748_0
  | 1, _ => e748_1
  | 2, _ => e748_2
  | _ + 3, h => absurd h (by omega)

theorem e723 : ∀ t < 3, walkB (c723 t) (tgts t) (run code jumpTargets stops (c723 t).i (c723 t).S) = true
  | 0, _ => e723_0
  | 1, _ => e723_1
  | 2, _ => e723_2
  | _ + 3, h => absurd h (by omega)

theorem e1013 : ∀ t < 3, walkB (c1013 t) (tgts t) (run code jumpTargets stops (c1013 t).i (c1013 t).S) = true
  | 0, _ => e1013_0
  | 1, _ => e1013_1
  | 2, _ => e1013_2
  | _ + 3, h => absurd h (by omega)

theorem e1021 : ∀ t < 3, walkB (c1021 t) (tgts t) (run code jumpTargets stops (c1021 t).i (c1021 t).S) = true
  | 0, _ => e1021_0
  | 1, _ => e1021_1
  | 2, _ => e1021_2
  | _ + 3, h => absurd h (by omega)

theorem e1032 : ∀ t < 3, walkB (c1032 t) (tgts t) (run code jumpTargets stops (c1032 t).i (c1032 t).S) = true
  | 0, _ => e1032_0
  | 1, _ => e1032_1
  | 2, _ => e1032_2
  | _ + 3, h => absurd h (by omega)

theorem e782 : ∀ t < 3, walkB (c782 t) (tgts t) (run code jumpTargets stops (c782 t).i (c782 t).S) = true
  | 0, _ => e782_0
  | 1, _ => e782_1
  | 2, _ => e782_2
  | _ + 3, h => absurd h (by omega)

theorem e787 : ∀ t < 3, walkB (c787 t) (tgts t) (run code jumpTargets stops (c787 t).i (c787 t).S) = true
  | 0, _ => e787_0
  | 1, _ => e787_1
  | 2, _ => e787_2
  | _ + 3, h => absurd h (by omega)

theorem e790 : ∀ t < 3, walkB (c790 t) (tgts t) (run code jumpTargets stops (c790 t).i (c790 t).S) = true
  | 0, _ => e790_0
  | 1, _ => e790_1
  | 2, _ => e790_2
  | _ + 3, h => absurd h (by omega)

theorem e801 : ∀ t < 3, walkB (c801 t) (tgts t) (run code jumpTargets stops (c801 t).i (c801 t).S) = true
  | 0, _ => e801_0
  | 1, _ => e801_1
  | 2, _ => e801_2
  | _ + 3, h => absurd h (by omega)

theorem e1094 : ∀ t < 3, walkB (c1094 t) (tgts t) (run code jumpTargets stops (c1094 t).i (c1094 t).S) = true
  | 0, _ => e1094_0
  | 1, _ => e1094_1
  | 2, _ => e1094_2
  | _ + 3, h => absurd h (by omega)

theorem e853 : ∀ t < 3, walkB (c853 t) (tgts t) (run code jumpTargets stops (c853 t).i (c853 t).S) = true
  | 0, _ => e853_0
  | 1, _ => e853_1
  | 2, _ => e853_2
  | _ + 3, h => absurd h (by omega)

theorem w389_403 : ∀ t < 3, ∀ lv, run code jumpTargets stops (c389 t).i (c389 t).S = some lv →
    ∀ l ∈ lv, l.stop = .at 403 → l.conds.head? = some (d112eq, false)
  | 0, _ => w389_403_0
  | 1, _ => w389_403_1
  | 2, _ => w389_403_2
  | _ + 3, h => absurd h (by omega)

theorem w505_536 : ∀ t < 3, ∀ lv, run code jumpTargets stops (c505 t).i (c505 t).S = some lv →
    ∀ l ∈ lv, l.stop = .at 536 → l.conds.head? = some (capMax, true)
  | 0, _ => w505_536_0
  | 1, _ => w505_536_1
  | 2, _ => w505_536_2
  | _ + 3, h => absurd h (by omega)


end

end ProverAsm.Bus.X64.Products.BL
