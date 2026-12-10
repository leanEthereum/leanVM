/-
  The input of `scripts/decoder-owners` for leanXMSS: the values of `main_loop2` that own the names
  leanXMSS's reader reads (`Fast/Xmss.lean`, `XmssOwn`), off the map of the check's link (`xMap`,
  `B1/Sig/XmssLinks.lean`), inferred again here as `xmss_map%` does: one line `xmss_words: …`, the
  claim's cells, the windows, the groups and the stream's cells. A name no value owns is reported on
  a line `missing: …`, its entry `0`.
  Run from lean_vm after `lake build LeanVM.Guest.B1.Sig.XmssLinks`:
  `lake env lean scripts/decoder-owners.lean` (`regen-guest.sh` passes the lines to the writer).
-/
module

public import LeanVM.Guest.Pack.main_loop2.Core
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Sig.XmssRef
meta import LeanVM.Guest.B1.Sig.XmssInfer
meta import LeanVM.Guest.B1.Sig.XmssLinks

open Lean Meta LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref LeanVM.Guest.B1.Sig

run_meta do
  -- the segment's map, as `xmss_map% 8 250` builds it (`xMap`, `XmssLinks.lean`'s `xFnOf`, `xFuncM`)
  let f ← Ref.Elab.decFn ``LeanVM.Guest.Fn.«main_loop2».core
  let ss := (f.body.drop 8).take (250 - 8)
  let fn : Fn := ⟨43, [.n 13, .n 35, .n 36, .n 37, .n 38], ss ++ [.ret []]⟩
  let m : Map XName := inferA fn ⟨xPreNames, xmssRef, []⟩
  let mut h : Std.HashMap (ℕ × ℕ × ℕ × ℕ) ℕ := {}
  let mut k := 0
  for e in m.ent do
    if let (.v x, true) := e then h := h.insert x.toKey k
    k := k + 1
  let own (x : XName) : MetaM ℕ := do
    match h.get? x.toKey with
    | some k => return k
    | none => IO.println s!"missing: {repr x.toKey}"; return 0
  let line (n : String) (xs : List ℕ) : MetaM Unit := IO.println s!"{n}: {xs}"
  let words := (List.range 8).map XName.c ++ (List.range 4).map XName.win ++
    (List.range 18).map XName.grp ++ (List.range 81).map XName.st
  line "xmss_words" (← words.mapM own)
