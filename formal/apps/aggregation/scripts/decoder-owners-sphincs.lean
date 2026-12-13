/-
  The input of `scripts/decoder-owners` for leanSPHINCS: the values of `main_loop3` that own the
  names leanSPHINCS's reader reads (`Fast/Sphincs.lean`, `SphincsOwn`) in its link's map (`sphMap`,
  `Functions/Sig/SphincsLinks.lean`), inferred again here as `sphincs_map% 11 361` does (its statements,
  starting values and reference commands, `sphSegOfM`, `sphPreM`, `sphFuncM`), one line
  `sp_words: …`, and the values of `sp_layer` that own the names a layer's reader reads in its own
  (`slMap`, `Functions/Sig/SpLayerLinks.lean`), as `sp_layer_map%` infers it, one line
  `sp_layer_words: …`. `Fast/SphincsTablesCheck.lean` checks the result against the maps. A name no
  value owns is reported on a line `missing: …`, its entry `0`.
  Run from apps/aggregation after `lake build Guest.Functions.Sig.SphincsLinks Guest.Functions.Sig.SpLayerLinks`:
  `lake env lean scripts/decoder-owners-sphincs.lean` (`regen-guest.sh` passes the lines to the writer).
-/
module

public import Guest.Pack.main_loop3.Core
public import Guest.Pack.sp_layer.Core
meta import Guest.Ref.Elab
meta import Guest.Functions.Sig.XmssInfer
meta import Guest.Functions.Sig.SphincsRef
meta import Guest.Functions.Sig.SpLayerRef
meta import Guest.Functions.Sig.SpNameToExpr
meta import Guest.Fast.Sphincs

open Lean Meta LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref LeanVM.Guest.Functions.Sig

/-- The owners of a map's names, by their codes. -/
meta def ownersOf {X : Type} [Coded X] (m : Map X) : Std.HashMap ℕ ℕ := Id.run do
  let mut h : Std.HashMap ℕ ℕ := {}
  let mut k := 0
  for e in m.ent do
    if let (.v x, true) := e then h := h.insert (Coded.code x) k
    k := k + 1
  return h

/-- The owners of the names `name j`, `j < n`: `0` where none is named or none owns it. -/
meta def ownerLine {X : Type} [Coded X] (h : Std.HashMap ℕ ℕ) (name : ℕ → Option X) (n : ℕ) :
    MetaM (List ℕ) :=
  (List.range n).mapM fun j ↦ match name j with
    | some x => match h.get? (Coded.code x) with
      | some k => pure k
      | none => do IO.println s!"missing: {Coded.code x}"; pure 0
    | none => pure 0

run_meta do
  -- `sphincs_map% 11 361`'s inference: `main_loop3`'s statements 11 to 361, from the values `sphPreM`
  let f ← Ref.Elab.decFn ``LeanVM.Guest.Fn.«main_loop3».core
  let ss := (f.body.drop 11).take (361 - 11)
  let fq0 : List ℕ :=
    [365, 1342, 2352, 3362, 4372, 5382, 6392, 7402, 8412, 9422, 10432, 11442, 12452, 13460, 14470, 15480]
  let pre : List V :=
    [.n 18, .n 6] ++ (List.range 5).map (fun j => .n (74 + j)) ++ (List.range 3).map (fun j => .n (144 + j)) ++
      ((List.range 16).flatMap fun ch => (List.range 6).map fun z => .n (fq0.getD ch 0 + z)) ++
      (List.range 14).map (fun k => .n (19792 + k)) ++ [.n 31]
  let m : Map SphName := inferA ⟨43, pre, ss ++ [.ret []]⟩ ⟨spPreNames, sphincsRef, []⟩
  IO.println s!"sp_words: {← ownerLine (ownersOf m) Fast.spWordName Fast.spWordsSize}"
  -- `sp_layer_map%`'s inference: `sp_layer`'s core function against `spLayerRef`
  let ml : Map LName := inferA (← Ref.Elab.decFn ``LeanVM.Guest.Fn.«sp_layer».core) spLayerRef
  IO.println s!"sp_layer_words: {← ownerLine (ownersOf ml) Fast.slWordName Fast.slWordsSize}"
