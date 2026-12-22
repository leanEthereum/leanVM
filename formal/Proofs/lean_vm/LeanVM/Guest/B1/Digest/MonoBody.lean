/-
  LeanVM.Guest.B1.Digest.MonoBody

  B1 for `child_claim_list_mono`: a child's claim list walked by hinted gaps.
-/

module

public import LeanVM.Guest.B1.Digest.MonoBodyRef
public import LeanVM.Guest.CoreData
import LeanVM.Guest.B1.Common.Find
import LeanVM.KernelRfl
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

/-- `mb_map% nc`: the map of `child_claim_list_mono__L{nc}`'s core function and `mbRef` at that size, as a
literal. -/
syntax (name := mbMapStx) "mb_map% " num : term

open Lean Elab Term in
def elabMbMap : TermElab := fun stx _ => do
  let nc := stx[1].isNatLit?.getD 0
  let f ← Ref.Elab.decFn (Name.str (Name.str `LeanVM.Guest.Fn s!"child_claim_list_mono__L{nc}") "core")
  -- the record chain: the heap buffer's pointer, the value its hint defines, one past those before it
  let some k := f.body.findIdx? (fun | .atom (.hint _) => true | _ => false)
    | throwError "mb_map%: no hint"
  let n := (((f.body.take k).filterMap fun | .atom a => some a | _ => none).flatMap Atom.vals).foldl
    (fun m (v : V) => max m (v.idx + 1)) 0
  return Ref.Elab.mapE (inferSeeded f (mbRef (if nc = 3 then listFns3 else listFns5)) (n + 1))

end

attribute [local term_elab mbMapStx] elabMbMap

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

variable {W : ListFns}

/-- `child_claim_list_mono__L5`'s map, computed at elaboration. -/
noncomputable def mbMap5 : Map MbName := mb_map% 5

/-- **`child_claim_list_mono__L5`'s core function is linked to `mbRef`**, calls included. -/
theorem mb_linked5 : mbMap5.checkC Fn.«child_claim_list_mono__L5».core (mbRef listFns5) = true := by
  decide +kernel

/-- `child_claim_list_mono__L3`'s map, computed at elaboration. -/
noncomputable def mbMap3 : Map MbName := mb_map% 3

/-- **`child_claim_list_mono__L3`'s core function is linked to `mbRef`**, calls included. -/
theorem mb_linked3 : mbMap3.checkC Fn.«child_claim_list_mono__L3».core (mbRef listFns3) = true := by
  decide +kernel

/-- **A core function linked to `mbRef W` gives `MonoBodyM W`**, its calls the program's. -/
theorem monoBody_fwd_of_linked {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) {m : Map MbName}
    (h : m.checkC fn (mbRef W) = true) {rd : Reader} {args rets : List E}
    (hr : coreProgram.Rel rd f args rets) : MonoBodyM W (coreProgram.Rel rd) rd args rets := by
  rw [rel_iff_fnSem hf] at hr
  obtain ⟨ρ, rfl, hs, rfl⟩ := (Map.checkC_semC_iff h _ _).mp hr
  exact mbRef_fwd hs

/-- **`child_claim_list_mono`'s core IR gives its meaning**, its calls the program's, at a compiled size. -/
theorem child_claim_list_mono_fwd (hW : W ∈ listFnsAll) {rd : Reader} {args rets : List E}
    (h : coreProgram.Rel rd W.mono args rets) : MonoBodyM W (coreProgram.Rel rd) rd args rets :=
  forall_listFnsAll (p := fun W => coreProgram.Rel rd W.mono args rets → MonoBodyM W (coreProgram.Rel rd) rd args rets)
    (monoBody_fwd_of_linked find% «child_claim_list_mono__L5» mb_linked5)
    (monoBody_fwd_of_linked find% «child_claim_list_mono__L3» mb_linked3) W hW h

end
end LeanVM.Guest.B1.Digest
