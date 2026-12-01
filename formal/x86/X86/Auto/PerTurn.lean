module

public import Lean.Elab.Command
public meta import Lean.Elab.Command

/-!
# Steps generic in an unrolled loop's turn

A loop of fixed small turn count is unrolled by the skeleton (one `.head` per turn, the turn's named values `gv t j`):
its cuts, walks and decisions are per turn (`cH0`, `cH1`, `wH0`, `okA1`, …), and so is every step. `per_turn` states
a step once:

`per_turn [0, 1] shift 20 with [x := [a, b], …] in cmd` elaborates `cmd` once per turn `t`, the `i`th listed:
- an identifier with `ₜ` in a component has `t` in its place (`cHₜ` is `cH0`, then `cH1`; `stepHₜ`, `wCₜ.S1`);
- `tₜ` is the literal `t`;
- `gₜ(j)` is the literal `j + shift * t` (a named value of the turn: `gv t j` as a literal, for `res`, `carveG`, `g j`);
- a table entry `x := [a, b]` puts the `i`th term for `x` (what differs otherwise: the register holding the turn's key).

Each instance is elaborated and kernel-checked on its own (the text is written once, not the proof term).
-/

namespace X86.Auto

open Lean Elab Command

/-- Turn `t`'s named value `j`, as a literal under `per_turn`. -/
syntax (name := ghostT) "gₜ(" num ")" : term

/-- `per_turn [t, …] (shift s)? (with [x := [a, …], …])? in cmd`: `cmd` once per turn. -/
syntax (name := perTurn) "per_turn " "[" num,* "]" (" shift " num)? (" with " "[" (ident " := " "[" term,* "]"),* "]")?
  " in " command : command

/-- The `ₜ` of each component replaced by `s`. -/
meta def turnName (s : String) : Name → Name
  | .str p c => .str (turnName s p) (c.replace "ₜ" s)
  | .num p n => .num (turnName s p) n
  | .anonymous => .anonymous

/-- `cmd`'s syntax for turn `t` (the `i`th). -/
meta partial def turnSubst (t i sh : Nat) (tbl : Array (Name × Array Syntax)) : Syntax → Syntax
  | stx@(.ident _ _ n _) =>
    if n == `tₜ then Syntax.mkNumLit (toString t)
    else match tbl.find? (·.1 == n) with
      | some (_, vs) => vs[i]!
      | none =>
        let n' := turnName (toString t) n
        if n' == n then stx else mkIdentFrom stx n'
  | stx@(.node info k args) =>
    if k == ``ghostT then
      match args[1]!.isNatLit? with
      | some j => Syntax.mkNumLit (toString (j + sh * t))
      | none => stx
    else .node info k (args.map (turnSubst t i sh tbl))
  | stx => stx

elab_rules : command
  | `(per_turn [$ts,*] $[shift $sh]? $[with [$[$xs:ident := [$vss,*]],*]]? in $cmd) => do
    let sh := (sh.map (·.getNat)).getD 0
    let mut tbl : Array (Name × Array Syntax) := #[]
    if let (some xs, some vss) := (xs, vss) then
      for (x, vs) in xs.zip vss do
        tbl := tbl.push (x.getId, vs.getElems.map (·.raw))
    let ts := ts.getElems.map (·.getNat)
    for (t, i) in ts.zipIdx do
      for (x, vs) in tbl do
        unless i < vs.size do throwError "per_turn: no entry for turn {t} in {x}"
      elabCommand (turnSubst t i sh tbl cmd)

end X86.Auto
