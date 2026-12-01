/-
  The inputs of `scripts/decoder-table-chunks`, from the built modules: one line each, `sites: …`
  (`--site-cells`, each site of `Guest/Sites/Inventory.lean`'s place codes, off the table of places
  `Guest/Deployed/Places.lean`) and `splits: …` (`--site-splits`, each split site's index, width,
  reads' groups and members, and members' tables and offsets). Fails on a site's code that is not a
  cell below `2^14` or no place (`0`): the readers' prices assume it.
  Run from lean_vm after `lake build`: `lake env lean scripts/decoder-tables-inputs.lean`
  (`regen-guest.sh` splits the lines and runs the script, with `--check` in the gate).
-/
import LeanVM.Guest.Sites.Inventory

open LeanVM.Guest LeanVM.Guest.Sites

open Lean Meta in
/-- The list literal `e`, its elements by `f`, through the constants and `have`s naming its parts:
the table of places is data the kernel reads, with no compiled code to run. -/
partial def listOf {α : Type} (f : Expr → MetaM α) (e : Expr) : MetaM (List α) := do
  match e with
  | .letE _ _ v b _ => listOf f (b.instantiate1 v)
  | .mdata _ b => listOf f b
  | .const c _ => listOf f (← getConstInfo c).value!
  | _ =>
    match e.getAppFn.constName?, e.getAppArgs with
    | some ``List.cons, #[_, h, t] => return (← f h) :: (← listOf f t)
    | some ``List.nil, _ => return []
    | some ``HAppend.hAppend, #[_, _, _, _, a, b] => return (← listOf f a) ++ (← listOf f b)
    | some ``List.flatten, #[_, l] => return (← listOf (listOf f) l).flatten
    | _, _ => throwError "not a list literal: {e}"

open Lean Meta in
/-- Each function's place codes (`Deployed.Places.rows`), off its value. -/
def rowsOf : MetaM (Array (Array Nat)) := do
  let nat (e : Expr) : MetaM Nat := do
    let some n := e.rawNatLit? <|> e.nat? | throwError "not a numeral: {e}"
    return n
  let rows ← listOf (listOf nat) (mkConst ``LeanVM.Guest.Deployed.Places.rows)
  return (rows.map List.toArray).toArray

/-- Site `i`'s codes, in order: each row's reads', or each row's, all its reads at one code. -/
def siteCells (rows : Array (Array Nat)) (i : Nat) : Site → Except String (List Nat)
  | .rows n K r => pure ((List.range n).flatMap fun q ↦
      (List.range K).map fun k ↦ codeAt (r q).fn ((r q).val k))
  | .arms n K r => (List.range n).mapM fun q ↦ do
      let cs := (List.range K).map fun k ↦ codeAt (r q).fn ((r q).val k)
      unless cs.all (· == cs.headD 0) do throw s!"site {i}, row {q}: its arms' codes differ"
      pure (cs.headD 0)
  | .whole j => pure (rows.getD j #[]).toList
where
  /-- Function `j`'s code of value `v`. -/
  codeAt (j v : Nat) : Nat := (rows.getD j #[]).getD v 0

#eval show Lean.Meta.MetaM Unit from do
  let rows ← rowsOf
  match all.zipIdx.mapM fun (s, i) ↦ siteCells rows i s with
  | .ok cs =>
    for (c, i) in cs.zipIdx do
      if let some x := c.find? (2 ^ 14 ≤ ·) then
        throwError s!"site {i}: the code {x} is no cell below 2^14"
    IO.println s!"sites: {cs}"
  | .error e => throwError e

-- each split site's reads' groups and members, `(grp q, K · mem q + k)` for read `k` of row `q`,
-- and its members' tables and offsets
#eval IO.println s!"splits: {splits.map fun (i, s) ↦ (i, s.width,
  (List.range s.rows).flatMap (fun q ↦ (List.range s.K).map fun k ↦ (s.grp q, s.K * s.mem q + k)),
  (List.range s.members).map fun m ↦
    (s.mtab m, (List.range s.K).map fun k ↦ (s.moffs m).getD k 0))}"
