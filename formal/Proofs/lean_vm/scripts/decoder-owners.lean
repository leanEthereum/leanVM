/-
  The input of `scripts/decoder-owners` for leanXMSS: the values of `main_loop3` that own the names
  leanXMSS's reader reads (`Fast/Xmss.lean`, `XmssOwn`), off the map of the check's link (`xMap`,
  `B1/Sig/XmssLinks.lean`), inferred again here by the link's own `xFnOf`, `xSegOfM` and `xFuncM`: one
  line `xmss_words: …`, the owners of the names `Fast.xWordName` gives, in order. A name no value owns is
  reported on a line `missing: …`, its entry `0`. `Fast/XmssTablesCheck.lean` checks the result against
  `xMap`.
  Run from lean_vm after `lake build LeanVM.Guest.B1.Sig.XmssLinks LeanVM.Guest.Fast.Xmss`:
  `lake env lean scripts/decoder-owners.lean` (`regen-guest.sh` passes the lines to the writer).
-/
module

meta import all LeanVM.Guest.B1.Sig.XmssLinks
meta import LeanVM.Guest.Fast.Xmss

open Lean Meta LeanVM.Core LeanVM.Guest LeanVM.Guest.Ref LeanVM.Guest.B1.Sig

run_meta do
  let m : Map XName := inferA (xFnOf (← xSegOfM xPP xEndPos)) xFuncM
  let mut h : Std.HashMap ℕ ℕ := {}
  let mut k := 0
  for e in m.ent do
    if let (.v x, true) := e then h := h.insert (Coded.code x) k
    k := k + 1
  let own (x : XName) : MetaM ℕ := do
    match h.get? (Coded.code x) with
    | some k => return k
    | none => IO.println s!"missing: {Coded.code x}"; return 0
  -- the names of `Fast.xWordName`'s entries, in order
  let ws ← (List.range Fast.xWordsSize).mapM fun j ↦ match Fast.xWordName j with
    | some x => own x
    | none => pure 0
  IO.println s!"xmss_words: {ws}"
