/-
  LeanVM.Guest.B1.Digest.MonoBody

  B1 for `child_claim_list_mono`: a child's claim list walked by hinted gaps.
-/

module

public import LeanVM.Guest.B1.Digest.MonoBodyRef
public import LeanVM.Guest.CoreData
import LeanVM.Guest.B1.Common.Find
import LeanVM.Guest.B1.Common.Vc
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Digest.RefSeed
meta import LeanVM.Guest.Renumber
meta import LeanVM.Guest.B1.Digest.MonoBodyRef

/-!
# `child_claim_list_mono`, linked

`mb_linked` is one kernel evaluation of the link check, calls included, of
`child_claim_list_mono` against `mbRef`, given the map `mbMap` computed when this module is
elaborated (`mb_map%`: `inferSeeded` past the record chain, a heap buffer whose offsets the body
forms before any command reads it). So its core relation gives its meaning, `MonoBodyM`, its calls
read as the program's (`child_claim_list_mono_fwd`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

meta section

deriving instance Lean.ToExpr for MbName

/-- `mb_map%`: the map of `child_claim_list_mono`'s core function and `mbRef`, as a literal. -/
syntax (name := mbMapStx) "mb_map%" : term

open Lean Elab Term in
def elabMbMap : TermElab := fun _ _ => do
  let f ← Ref.Elab.decFn ``Fn.«child_claim_list_mono».core
  -- the record chain: the heap buffer's pointer, the value its hint defines, one past those before it
  let some k := f.body.findIdx? (fun | .atom (.hint _) => true | _ => false)
    | throwError "mb_map%: no hint"
  let n := (((f.body.take k).filterMap fun | .atom a => some a | _ => none).flatMap Atom.vals).foldl
    (fun m (v : V) => max m (v.idx + 1)) 0
  return Ref.Elab.mapE (inferSeeded f mbRef (n + 1))

end

attribute [local term_elab mbMapStx] elabMbMap

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

/-- `child_claim_list_mono`'s map, computed at elaboration. -/
noncomputable def mbMap : Map MbName := mb_map%

/-- **`child_claim_list_mono`'s core function is linked to `mbRef`**, calls included. -/
theorem mb_linked : mbMap.checkC Fn.«child_claim_list_mono».core mbRef = true := by
  decide +kernel

/-- **`child_claim_list_mono`'s core IR gives its meaning**, its calls the program's. -/
theorem child_claim_list_mono_fwd {rd : Reader} {args rets : List E}
    (h : coreProgram.Rel rd fn_idx% «child_claim_list_mono» args rets) :
    MonoBodyM (coreProgram.Rel rd) rd args rets := by
  rw [rel_iff_fnSem (coreProgram_find?_at (j := idx% «child_claim_list_mono») rfl)] at h
  obtain ⟨ρ, rfl, hs, rfl⟩ := (Map.checkC_semC_iff mb_linked _ _).mp h
  exact mbRef_fwd hs

end
end LeanVM.Guest.B1.Digest
