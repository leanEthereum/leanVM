module

public import X86.Cfg.Tac2

/-!
# `walk_open0`: `walk_open` without its automatic refutation of leaves

`walk_open0 hp w hwf hpc hm as st hm hc hpc` opens every leaf of the walk `w` (as `walk_open` does), leaving each to
the proof: for walks whose leaf conditions `leaf_only` cannot decide without logging its discharger's failures.
-/

namespace X86.Pilot.NewCall0XChTac

open X86 X86.Sym X86.Cfg

public section

syntax "walk_open0 " term:max term:max term:max term:max term:max " as " ident ident ident ident : tactic

macro_rules
  | `(tactic| walk_open0 $hp $w $hwf $hpc $hm as $st $hm' $hc $hpc') => `(tactic| (
      refine walk_then $hp $w $hwf ?_ $hpc $hm ?_
      · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true, true_and]
        all_goals first | exact trivial | with_reducible rfl | rfl
      simp only [AllOf, and_true]
      repeat' apply And.intro
      all_goals
        intro $st:ident hl
        have $hm':ident := hl.1
        have $hc:ident := hl.2.1
        have $hpc':ident := hl.2.2
        clear hl
        dsimp -failIfUnchanged only at $hm':ident $hc:ident $hpc':ident))

end

end X86.Pilot.NewCall0XChTac
