module

public import X86.Cfg.Tac2
public import X86.Cfg.SpecWX

/-!
# `walk_open` with every step's writes confined, going on with machine steps

`walk_openWX hp w hwf cov hpc hm [rws] [facts] (as st hm hc hpc)?`: `walk_open` over `walk_thenWX`, `cov` the
leaves' writes in the window.
-/

namespace X86.Cfg

open X86.Sym

@[expose] public section

/-- `walk_openWX hp w hwf cov hpc hm (stops [s₁, …])? [rws] [facts] (as st hm hc hpc)?`: `walk_open` over
`walk_thenWX`, `cov` the leaves' write cover. -/
syntax "walk_openWX " term:max term:max term:max term:max term:max term:max
  (&" stops " "[" Lean.Parser.Tactic.simpLemma,* "]")? " [" Lean.Parser.Tactic.simpLemma,* "]" " [" term,* "]"
  (" as " ident ident ident ident)? : tactic

macro_rules
  | `(tactic| walk_openWX $hp $w $hwf $cov $hpc $hm $[stops [$ss,*]]? [$ts,*] [$fs,*] $[as $a $b $c $d]?) => do
    let st := a.getD (Lean.mkIdent `st')
    let hm' := b.getD (Lean.mkIdent `hm')
    let hc := c.getD (Lean.mkIdent `hc)
    let hpc' := d.getD (Lean.mkIdent `hpc')
    let ss : Array (Lean.TSyntax `Lean.Parser.Tactic.simpLemma) := match ss with
      | some ss => ss.getElems
      | none => #[]
    `(tactic| (
      refine walk_thenWX $hp $w $hwf ?_ $cov $hpc $hm ?_
      · simp +zetaDelta -failIfUnchanged only [AllOf, Stop.RetOk, Env.ofMachine_ret, and_true, true_and, $ss,*]
        all_goals first | exact trivial | with_reducible rfl | rfl
      simp only [AllOf, and_true]
      repeat' apply And.intro
      all_goals
        intro $st:ident hl
        have $hm':ident := hl.1
        have $hc:ident := hl.2.1
        have $hpc':ident := hl.2.2
        clear hl
        dsimp -failIfUnchanged only at $hm':ident $hc:ident $hpc':ident
        simp -failIfUnchanged only [$ss,*] at $hpc':ident
      all_goals try (exfalso; leaf_only $hc [$ts,*] [$fs,*])))

end

end X86.Cfg
