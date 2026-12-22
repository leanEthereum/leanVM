/-
  The input of `scripts/decoder-owners` for leanSPHINCS: the values of `main_loop4` that own the
  names leanSPHINCS's reader reads (`Fast/Sphincs.lean`, `SphincsOwn`) in its link's map (`sphMap`,
  `B1/Sig/SphincsLinks.lean`), inferred again here as `sphincs_map% 11 434` does (its statements,
  starting values and reference commands, `sphSegOfM`, `sphPreM`, `sphFuncM`), one line
  `sp_words: …`, and the values of `sp_layer` that own the names a layer's reader reads in its own
  (`slMap`, `B1/Sig/SpLayerLinks.lean`), as `sp_layer_map%` infers it, one line
  `sp_layer_words: …`. `Fast/SphincsTablesCheck.lean` checks the result against the maps. A name no
  value owns is reported on a line `missing: …`, its entry `0`.
  Run from lean_vm after `lake build LeanVM.Guest.B1.Sig.SphincsLinks LeanVM.Guest.B1.Sig.SpLayerLinks`:
  `lake env lean scripts/decoder-owners-sphincs.lean` (`regen-guest.sh` passes the lines to the writer).
-/
module

public import LeanVM.Guest.Pack.main_loop4.Core
public import LeanVM.Guest.Pack.sp_layer.Core
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Sig.XmssInfer
meta import LeanVM.Guest.B1.Sig.SphincsRef
import LeanVM.Guest.ValRef
import LeanVM.Guest.Data.ValNames.main_loop4
meta import LeanVM.Guest.B1.Sig.SpLayerRef
meta import LeanVM.Guest.B1.Sig.SpNameToExpr
meta import LeanVM.Guest.Fast.Sphincs

open Lean Meta LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref LeanVM.Guest.B1.Sig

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
  -- `sphincs_map% 11 434`'s inference: `main_loop4`'s statements 11 to 434, from the values `sphPreM`
  let f ← Ref.Elab.decFn ``LeanVM.Guest.Fn.«main_loop4».core
  let ss := (f.body.drop 11).take (434 - 11)
  let fq0 : List ℕ :=
    [val% «main_loop4» "fq[0]@1", val% «main_loop4» "fq[0]@2", val% «main_loop4» "fq[0]@3",
      val% «main_loop4» "fq[0]@4", val% «main_loop4» "fq[0]@5", val% «main_loop4» "fq[0]@6",
      val% «main_loop4» "fq[0]@7", val% «main_loop4» "fq[0]@8", val% «main_loop4» "fq[0]@9",
      val% «main_loop4» "fq[0]@10", val% «main_loop4» "fq[0]@11", val% «main_loop4» "fq[0]@12",
      val% «main_loop4» "fq[0]@13", val% «main_loop4» "fq[0]@14", val% «main_loop4» "fq[0]@15",
      val% «main_loop4» "fq[0]@16", val% «main_loop4» "fq[0]@17"]
  let pre : List V :=
    [.n (val% «main_loop4» "s3#3"), .n (val% «main_loop4» "tabs")] ++
      (List.range 14).map (fun j => .n (val% «main_loop4» "hx[0]" + j)) ++
      (List.range 21).map (fun k => .n (val% «main_loop4» "q[0]" + k)) ++
      ((List.range 17).flatMap fun ch => (List.range 6).map fun z => .n (fq0.getD ch 0 + z))
  let m : Map SphName := inferA ⟨43, pre, ss ++ [.ret []]⟩ ⟨spPreNames, sphincsRef, []⟩
  IO.println s!"sp_words: {← ownerLine (ownersOf m) Fast.spWordName Fast.spWordsSize}"
  -- `sp_layer_map%`'s inference: `sp_layer`'s core function against `spLayerRef`
  let ml : Map LName := inferA (← Ref.Elab.decFn ``LeanVM.Guest.Fn.«sp_layer».core) spLayerRef
  IO.println s!"sp_layer_words: {← ownerLine (ownersOf ml) Fast.slWordName Fast.slWordsSize}"
