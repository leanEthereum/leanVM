/-
  LeanVM.Guest.ValRef

  `val% f "name"` and `pos% f "name"`: a core value's number, and a top-level statement's position,
  by the value's name in `scripts/val-names/names.tsv`, elaborated to the numeral.
-/

module

public meta import Lean.Elab.Term

/-!
# Core values by name

The core IR numbers a function's values densely (`Fn.renumber`): value `n` is `V.n n`, and a
compiler change renumbers them. A proof names a value instead, by a name `scripts/val-names/names.tsv` gives it: by convention the variable it is bound to (`acc`, `buf[3]`, `g.acc` in the inlined function `g`, `acc@2` the second value so named) or its statement's path (`s3.i3:g.s8#0`), but any name does. The file finds the value by the statements around it, so a guest edit loses the names of the statements it changes and keeps the others (`scripts/val-names/gen.py`, whose `--name f "acc" 17` names a value).

* `val% f "name"`: the number of the value `name` of the function of stable name `f`;
  `val% f g … "name"`, of the functions `f`, `g`, … that one template is tied to, their common
  number (an error when they differ);
* `valf% f "name"`: the common number of `name` in every specialization `f__L…` of the source
  function `f`, `valf% f «_loop0» "name"` in their loops `f__L…_loop0` (written to
  `Data/ValNames/«f__L».lean`, `«f__L_loop0».lean`, only when they agree);
* `pos% f "name"`: the position in `f`'s body of the top-level statement that names `name` first
  (`ret`: the body's final `ret`; `name+d`: the statement `d` past `name`'s, a statement that names
  no new value); `span% f "a" "b"`, the number of statements from `a`'s to `b`'s.

* `v% "name"`, in a file that reads one function throughout: `val% f "name"`, `f` the function that
  the last `set_option guest.valFn "f"` above it names (`"f g"`: several; `"f__L"`, `"f__L_loop0"`:
  `valf%` of the family).

All five elaborate to the numeral the generated `Data/ValNames/«f».lean` gives them
(`scripts/val-names/gen.py`, which writes the names the proofs cite), so a proof
reads as one that spelled the numeral, and a renumbering changes no proof. A module that cites
them imports `LeanVM.Guest.Data.ValNames.«f»`, privately: only its importers rebuild when
`f` is renumbered.
-/

public meta section

namespace LeanVM.Guest.ValRef

open Lean Elab Term

/-- The value of `LeanVM.Guest.Data.ValNames.{ns}.«f/name»`. -/
def lookup (ns : Name) (f : Ident) (n : TSyntax `str) : TermElabM Expr := do
  let c := `LeanVM.Guest.Data.ValNames ++ ns ++ .mkSimple s!"{f.getId}/{n.getString}"
  -- a numeral, so a template's exposed body may cite a name its module imports privately
  let some (.defnInfo d) := (← withoutExporting getEnv).find? c |
    throwErrorAt n "no {ns} {n.getString} of {f.getId} ({c}): import LeanVM.Guest.Data.ValNames.«{f.getId}» (`«{f.getId}__L»` for `valf%`) and run scripts/val-names/gen.py"
  return d.value

/-- The natural number a generated numeral denotes. -/
def natOf (e : Expr) : Option Nat :=
  if e.isAppOfArity ``OfNat.ofNat 3 then e.appFn!.appArg!.rawNatLit? else e.rawNatLit?

/-- `val% f "name"`: the number of the value `name` of the core function of stable name `f`;
`val% f g … "name"`: the common number of `name` in the functions `f`, `g`, …. -/
elab:max "val% " fs:ident+ n:str : term => do
  let es ← fs.mapM (lookup `V · n)
  for (f, e) in fs.zip es do
    unless natOf e == natOf es[0]! do
      throwErrorAt n "{n.getString} is value {natOf e} of {f.getId} but {natOf es[0]!} of {fs[0]!.getId}"
  return es[0]!

/-- `valf% f "name"`: the common number of the value `name` in every specialization `f__L…` of the
source function `f`; `valf% f «_loop0» "name"`, in each one's loop `f__L…_loop0`. -/
elab:max "valf% " f:ident s:(ident)? n:str : term => do
  let key := s!"{f.getId}__L" ++ (s.map (·.getId.toString)).getD ""
  lookup `F (mkIdentFrom f (.mkSimple key)) n

/-- `pos% f "name"`: the position in the body of the core function of stable name `f` of the
top-level statement that names the value `name` first. -/
elab:max "pos% " f:ident n:str : term => lookup `S f n

/-- `span% f "a" "b"`: the number of top-level statements of `f`'s body from the one `pos% f "a"`
names up to the one `pos% f "b"` names, a numeral (a slice's length, as `take` reads it). -/
elab:max "span% " f:ident a:str b:str : term => do
  let some i := natOf (← lookup `S f a) | throwErrorAt a "not a numeral"
  let some j := natOf (← lookup `S f b) | throwErrorAt b "not a numeral"
  unless i ≤ j do throwErrorAt b "{b.getString} (statement {j}) is before {a.getString} (statement {i})"
  return mkNatLit (j - i)

/-- The functions whose values `v%` names. -/
register_option guest.valFn : String := {
  defValue := ""
  descr := "the core functions `v%` names the values of, by stable name, separated by spaces"
}

/-- `v% "name"`: the number of the value `name` of the function `guest.valFn` names, as `val%`
(of a family `f__L…`, as `valf%`). -/
elab:max "v% " n:str : term => do
  let fs := ((guest.valFn.get (← getOptions)).splitOn " ").toArray
  if fs == #[""] then throwErrorAt n "v%: no function: `set_option guest.valFn \"f\"` above it"
  let es ← fs.mapM fun f ↦
    lookup (if f.endsWith "__L" || (f.splitOn "__L_").length > 1 then `F else `V) (mkIdentFrom n (.mkSimple f)) n
  for (f, e) in fs.zip es do
    unless natOf e == natOf es[0]! do
      throwErrorAt n "{n.getString} is value {natOf e} of {f} but {natOf es[0]!} of {fs[0]!}"
  return es[0]!

end LeanVM.Guest.ValRef
