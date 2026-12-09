/-
  The input of `scripts/decoder-owners` for leanSPHINCS: the values of `main_loop3` that own the
  names leanSPHINCS's reader reads (`Fast/Sphincs.lean`, `SphincsOwn`) in its link's map (`sphMap`,
  `B1/Sig/SphincsLinks.lean`), inferred again here as `sphincs_map%` does, one line `sp_words: …`, and
  the values of `sp_layer` that own the names a layer's values need in its own (`slMap`,
  `B1/Sig/SpLayerLinks.lean`), as `sp_layer_map%` infers it, one line `sp_layer_words: …`. A name no
  value owns is reported on a line `missing: …`, its entry `0`.
  Run from lean_vm after `lake build LeanVM.Guest.B1.Sig.SphincsLinks LeanVM.Guest.B1.Sig.SpLayerLinks`:
  `lake env lean scripts/decoder-owners-sphincs.lean` (`regen-guest.sh` passes the lines to the writer).
-/
module

public import LeanVM.Guest.Pack.main_loop3.Core
public import LeanVM.Guest.Pack.sp_layer.Core
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Sig.XmssInfer
meta import LeanVM.Guest.B1.Sig.SphincsLinks
meta import LeanVM.Guest.B1.Sig.SpLayerLinks

open Lean Meta LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref LeanVM.Guest.B1.Sig

run_meta do
  let line (n : String) (xs : List ℕ) : MetaM Unit := IO.println s!"{n}: {xs}"
  -- `main_loop3`'s segment's map, as `sphincs_map%` builds it
  let f ← Ref.Elab.decFn ``LeanVM.Guest.Fn.«main_loop3».core
  let ss := (f.body.drop sphPP).take (sphEndPos - sphPP)
  let m : Map SphName := inferA ⟨44, sphPre, ss ++ [.ret []]⟩ ⟨spPreNames, sphincsRef, []⟩
  let mut h : Std.HashMap (ℕ × ℕ × ℕ) ℕ := {}
  let mut k := 0
  for e in m.ent do
    if let (.v x, true) := e then h := h.insert x.toKey k
    k := k + 1
  let own (x : SphName) : MetaM ℕ := do
    match h.get? x.toKey with
    | some k => return k
    | none => IO.println s!"missing: {repr x.toKey}"; return 0
  let words : List SphName := (List.range 8).map SphName.c ++ [.r0, .rt 0, .rt 1] ++
    (List.range 4).map SphName.win ++ (List.range 56).map SphName.fw ++ (List.range 5).map SphName.hx ++
    (List.range 3).map SphName.t ++ (List.range 3).map SphName.b ++ [.fk 6]
  line "sp_words" (← words.mapM own)
  -- `sp_layer`'s map, as `sp_layer_map%` builds it
  let ml : Map XName := inferA (← Ref.Elab.decFn ``LeanVM.Guest.Fn.«sp_layer».core) spLayerRef
  let mut hl : Std.HashMap (ℕ × ℕ × ℕ × ℕ) ℕ := {}
  let mut kl := 0
  for e in ml.ent do
    if let (.v x, true) := e then hl := hl.insert x.toKey kl
    kl := kl + 1
  let ownl (x : XName) : MetaM ℕ := do
    match hl.get? x.toKey with
    | some k => return k
    | none => IO.println s!"missing: {repr x.toKey}"; return 0
  line "sp_layer_words" (← ([XName.win 0] ++ (List.range 18).map XName.grp ++
    (List.range 81).map XName.st).mapM ownl)
