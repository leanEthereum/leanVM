/-
  The inputs of `scripts/decoder-tables` and `scripts/decoder-table-chunks`, from the built modules:
  one line each, `entries: …` (`--entries`), `rows: …` (`--row-lengths`), `sites: …`
  (`--site-cells`, each site of `Guest/Sites/Inventory.lean`'s cells, off the table of frame cells)
  and `splits: …` (`--site-splits`, each split site's index, width, reads' groups and members, and
  members' tables and offsets).
  Run from lean_vm after `lake build`: `lake env lean scripts/decoder-tables-inputs.lean`
  (`regen-guest.sh` splits the lines and runs both scripts, with `--check` in the gate).
-/
import LeanVM.Guest.DecoderTables.GuestTables
import LeanVM.Guest.Glob
import LeanVM.Guest.Sites.Inventory

open LeanVM.Guest LeanVM.Guest.DecoderTables LeanVM.Guest.Sites

#eval IO.println s!"entries: {(List.range nFns).map fun j ↦ (fnOf j).entryPc}"
open Lean Meta in
/-- The list literal `e`, its elements by `f`, through the constants and `have`s naming its parts
(`guestLocsWins*` names each function's windows, a window's chunks name the next one): the frame
cells are data the kernel reads, with no compiled code to run. -/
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
    | _, _ => throwError "not a list literal: {e}"

open Lean Meta in
/-- Each function's frame cells (`guestLocs`), off `guestLocsWins`' value. -/
def locsOf : MetaM (Array (Array Nat)) := do
  let nat (e : Expr) : MetaM Nat := do
    let some n := e.rawNatLit? <|> e.nat? | throwError "not a numeral: {e}"
    return n
  let rows ← listOf (listOf (listOf nat)) (mkConst ``guestLocsWins)
  return (rows.map fun ws ↦ ws.flatten.toArray).toArray

/-- Site `i`'s cells, in order: each row's reads', or each row's, all its reads at one cell. -/
def siteCells (locs : Array (Array Nat)) (i : Nat) : Site → Except String (List Nat)
  | .rows n K r => pure ((List.range n).flatMap fun q ↦
      (List.range K).map fun k ↦ cellAt (r q).fn ((r q).val k))
  | .arms n K r => (List.range n).mapM fun q ↦ do
      let cs := (List.range K).map fun k ↦ cellAt (r q).fn ((r q).val k)
      unless cs.all (· == cs.headD 0) do throw s!"site {i}, row {q}: its arms' cells differ"
      pure (cs.headD 0)
  | .whole j => pure (locs.getD j #[]).toList
where
  /-- Function `j`'s cell of value `v`. -/
  cellAt (j v : Nat) : Nat := (locs.getD j #[]).getD v 0

#eval show Lean.Meta.MetaM Unit from do
  let locs ← locsOf
  IO.println s!"rows: {locs.toList.map (·.size)}"
  match all.zipIdx.mapM fun (s, i) ↦ siteCells locs i s with
  | .ok cs => IO.println s!"sites: {cs}"
  | .error e => throwError e

-- each split site's reads' groups and members, `(grp q, K · mem q + k)` for read `k` of row `q`,
-- and its members' tables and offsets
#eval IO.println s!"splits: {splits.map fun (i, s) ↦ (i, s.width,
  (List.range s.rows).flatMap (fun q ↦ (List.range s.K).map fun k ↦ (s.grp q, s.K * s.mem q + k)),
  (List.range s.members).map fun m ↦
    (s.mtab m, (List.range s.K).map fun k ↦ (s.moffs m).getD k 0))}"
