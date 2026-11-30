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
#eval IO.println s!"rows: {guestLocsList.map List.length}"

/-- Function `j`'s cell of value `v`. -/
def cellAt (j v : Nat) : Nat := (guestLocs.getD j #[]).getD v 0

/-- Site `i`'s cells, in order: each row's reads', or each row's, all its reads at one cell. -/
def siteCells (i : Nat) : Site → Except String (List Nat)
  | .rows n K r => pure ((List.range n).flatMap fun q ↦
      (List.range K).map fun k ↦ cellAt (r q).fn ((r q).val k))
  | .arms n K r => (List.range n).mapM fun q ↦ do
      let cs := (List.range K).map fun k ↦ cellAt (r q).fn ((r q).val k)
      unless cs.all (· == cs.headD 0) do throw s!"site {i}, row {q}: its arms' cells differ"
      pure (cs.headD 0)
  | .whole j => pure (guestLocs.getD j #[]).toList

#eval do
  match all.zipIdx.mapM fun (s, i) ↦ siteCells i s with
  | .ok cs => IO.println s!"sites: {cs}"
  | .error e => throw (IO.userError e)

-- each split site's reads' groups and members, `(grp q, K · mem q + k)` for read `k` of row `q`,
-- and its members' tables and offsets
#eval IO.println s!"splits: {splits.map fun (i, s) ↦ (i, s.width,
  (List.range s.rows).flatMap (fun q ↦ (List.range s.K).map fun k ↦ (s.grp q, s.K * s.mem q + k)),
  (List.range s.members).map fun m ↦
    (s.mtab m, (List.range s.K).map fun k ↦ (s.moffs m).getD k 0))}"
