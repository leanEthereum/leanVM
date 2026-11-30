module

public import X86.Auto.Leaf
public import X86.Auto.RulesH
public meta import Lean.Elab.Tactic
public meta import X86.Auto.Leaf

/-!
# `auto_addH`: `auto_add` for a cut with aliases (`leafAddH`)
-/

namespace X86.Auto

open Lean

/-- `auto_addH hA B P' [l…] (with σ)?`: a leaf at cut `B` with aliases and one more heap range. -/
syntax "auto_addH " term:max term:max term:max " [" term,* "]" (" with " term:max)? (&" pre " "(" tacticSeq ")")? :
  tactic

macro_rules
  | `(tactic| auto_addH $hA $B $P [$ls,*] $[with $σ]? $[pre ($t)]?) => do
    let σ ← match σ with
      | some s => pure s
      | none => `([])
    let t ← match t with
      | some t => pure t
      | none => `(Lean.Parser.Tactic.tacticSeq| skip)
    let (st', hm, hc, x, l, hxl, hB) :=
      (mkIdent `st', mkIdent `hm, mkIdent `hc, mkIdent `x, mkIdent `l, mkIdent `hxl, mkIdent `hB)
    `(tactic| (
      refine (leafAddH $hA (σ0 := $σ) (B := $B) (P' := $P) (by decide +kernel)
        fun $st' $hm $hc $x $l $hxl => ?_)
      try (simp only [Cut2H.H, heapOf, List.map_cons, List.map_nil, List.getLast?_cons_cons,
        List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at $hxl:ident; obtain ⟨rfl, rfl⟩ := $hxl:ident)
      ($t)
      auto_vc [$ls,*]
      all_goals try (intro $hB:ident; auto_close $hB [$ls,*])))

end X86.Auto
