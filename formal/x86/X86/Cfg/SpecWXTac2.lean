module

public import X86.Cfg.SpecWXTac
public import X86.Cfg.Tac

/-!
# `walk_leaves` with every step's writes confined, going on with machine steps

`walk_leavesWX hp w hwf cov hpc hm [facts]`: `walk_leaves` over `walk_thenWX`, `cov` the leaves' writes in the window.
-/

namespace X86.Cfg

open X86.Sym

@[expose] public section

/-- `walk_leavesWX hp w hwf cov hpc hm [facts]`: `walk_thenWX` over the walk `w`, `cov` its leaves' write cover, each
leaf opened (`st'`, `hm'`, `hc`, `hpc'`), the leaves whose conditions `leaf_omega` refutes closed. -/
syntax "walk_leavesWX " term:max term:max term:max term:max term:max term:max " [" Lean.Parser.Tactic.simpLemma,* "]"
  (" as " ident ident ident ident)? : tactic

macro_rules
  | `(tactic| walk_leavesWX $hp $w $hwf $cov $hpc $hm [$ts,*] $[as $a $b $c $d]?) => do
    let st := a.getD (Lean.mkIdent `st')
    let hm' := b.getD (Lean.mkIdent `hm')
    let hc := c.getD (Lean.mkIdent `hc)
    let hpc' := d.getD (Lean.mkIdent `hpc')
    `(tactic| (
      refine walk_thenWX $hp $w $hwf (by walk_ret) $cov $hpc $hm ?_
      simp only [AllOf, and_true]
      repeat' apply And.intro
      all_goals
        intro $st:ident hl
        have $hm':ident := hl.1
        have $hc:ident := hl.2.1
        have $hpc':ident := hl.2.2
        clear hl
        dsimp only at $hm':ident $hc:ident $hpc':ident
        simp only [Stop.Ok] at $hpc':ident
      all_goals try leaf_omega $hc [$ts,*]))

end

end X86.Cfg
