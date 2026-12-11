/-
  The input of `scripts/decoder-owners` for leanXMSS: the values of `main_loop2` that own the names
  leanXMSS's reader reads (`Fast/Xmss.lean`, `XmssOwn`), off the map of the check's link (`xMap`,
  `B1/Sig/XmssLinks.lean`), inferred again here as `xmss_map% 10 364` does (its statements, starting
  values and reference commands, `xSegOfM`, `xPreM`, `xFuncM`): one line `xmss_words: …`, the
  owners of the names `Fast.xWordName` gives, in order. A name no value owns is reported on a line
  `missing: …`, its entry `0`. `Fast/XmssTablesCheck.lean` checks the result against `xMap`.
  Run from lean_vm after `lake build LeanVM.Guest.B1.Sig.XmssLinks LeanVM.Guest.Fast.Xmss`:
  `lake env lean scripts/decoder-owners.lean` (`regen-guest.sh` passes the lines to the writer).
-/
module

public import LeanVM.Guest.Pack.main_loop2.Core
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Sig.XmssInfer
meta import LeanVM.Guest.B1.Sig.XmssRef
meta import LeanVM.Guest.Fast.Xmss

open Lean Meta LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref LeanVM.Guest.B1.Sig

run_meta do
  -- `xmss_map% 10 364`'s inference: `main_loop2`'s statements 10 to 364, from the values `xPreM`
  let f ← Ref.Elab.decFn ``LeanVM.Guest.Fn.«main_loop2».core
  let ss := (f.body.drop 10).take (364 - 10)
  let pre : List V :=
    [.n 16, .n 5] ++ (List.range 4).map (fun w => .n (92 + w)) ++ (List.range 24).map (fun k => .n (115269 + k)) ++
      [.n 29]
  let m : Map XName := inferA ⟨43, pre, ss ++ [.ret []]⟩ ⟨xPreNames, xmssRef, []⟩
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
