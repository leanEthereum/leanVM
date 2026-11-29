/-
  The inputs of `scripts/decoder-tables` and `scripts/decoder-table-chunks`, from the built modules:
  one line each, `entries: …` (`--entries`), `rows: …` (`--row-lengths`) and `sites: …`
  (`--site-cells`, each site of `Guest/Sites/Inventory.lean`'s cells, off the table of frame cells).
  Run from lean_vm after `lake build`: `lake env lean scripts/decoder-tables-inputs.lean`
  (`regen-guest.sh` splits the lines and runs both scripts, with `--check` in the gate).
-/
import LeanVM.Cost.Decoder.GuestTables
import LeanVM.Guest.Glob
import LeanVM.Guest.Sites.Inventory

open LeanVM.Guest LeanVM.Cost.Decoder LeanVM.Guest.Sites

#eval IO.println s!"entries: {(List.range nFns).map fun j ↦ (fnOf j).entryPc}"
#eval IO.println s!"rows: {guestLocsList.map List.length}"

/-- Site `i`'s cells, every arm of a key at one cell. -/
def siteCells (i : Nat) : Site → Except String (List Nat)
  | .line n j f => pure ((List.range n).map fun d ↦ (guestLocs.getD j #[]).getD (f d) 0)
  | .grid n arms f => (List.range n).mapM fun d ↦ do
      let cs := (List.range arms).map fun k ↦ let p := f d k; (guestLocs.getD p.1 #[]).getD p.2 0
      unless cs.all (· == cs.headD 0) do throw s!"site {i}, key {d}: its arms' cells differ"
      pure (cs.headD 0)
  | .row j => pure (guestLocs.getD j #[]).toList

#eval do
  match all.zipIdx.mapM fun (s, i) ↦ siteCells i s with
  | .ok cs => IO.println s!"sites: {cs}"
  | .error e => throw (IO.userError e)
