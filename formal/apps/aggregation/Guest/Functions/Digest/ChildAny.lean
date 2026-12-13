/-
  Guest.Functions.Digest.ChildAny

  The function level for `child_claim_list_any`: a child's claim list rebuilt by hinted indices.
-/

module

public import Guest.Functions.Digest.ChildAnyRef
public import Guest.CoreData
import Guest.Functions.Common.Find
meta import Guest.Ref.Elab
meta import Guest.Functions.Digest.RefSeed
meta import Guest.Functions.Digest.ChildAnyRef

/-!
# `child_claim_list_any`, linked

`an_linked` is one kernel evaluation of the link check, calls included, of `child_claim_list_any`
against `anyRef`, given the map `anMap` computed when this module is elaborated (`an_map%`:
`inferSeeded` past the record chain, a heap buffer). Its calls name the loops' relations and the
last claims' meanings (`ccl_iff`), so its core relation gives its meaning `ChildAnyM`
(`child_claim_list_any_fwd`).
-/

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open Common.Parameters

meta section

deriving instance Lean.ToExpr for AnName

/-- `an_map%`: the map of `child_claim_list_any`'s core function and `anyRef`, as a literal. -/
syntax (name := anMapStx) "an_map%" : term

open Lean Elab Term in
def elabAnMap : TermElab := fun _ _ => do
  let f ← Ref.Elab.decFn ``Fn.«child_claim_list_any».core
  -- the record chain: the heap buffer's pointer, the value its hint defines, one past those before it
  let some k := f.body.findIdx? (fun | .atom (.hint _) => true | _ => false)
    | throwError "an_map%: no hint"
  let n := (((f.body.take k).filterMap fun | .atom a => some a | _ => none).flatMap Atom.vals).foldl
    (fun m (v : V) => max m (v.idx + 1)) 0
  return Ref.Elab.mapE (inferSeeded f anyRef (n + 1))

end

attribute [local term_elab anMapStx] elabAnMap

open LeanVM.Parameters LeanVM.Semantics
open Common.Parameters

@[expose] public section

/-- `child_claim_list_any`'s map, computed at elaboration. -/
noncomputable def anMap : Map AnName := an_map%

/-- **`child_claim_list_any`'s core function is linked to `anyRef`**, calls included. -/
theorem an_linked : anMap.checkC Fn.«child_claim_list_any».core anyRef = true := by
  decide +kernel

private theorem callsOkArms_map {C : CallRel} {rd : Reader} (f : ℕ → List (Cmd AnName)) :
    ∀ l : List ℕ, (∀ x ∈ l, Cmd.CallsOk C rd (f x)) → Cmd.CallsOkArms C rd (l.map f)
  | [], _ => trivial
  | x :: l, h => ⟨h x (by simp), callsOkArms_map f l fun y hy => h y (by simp [hy])⟩

theorem an_callsOk (rd : Reader) : Cmd.CallsOk (coreProgram.Rel rd) rd anyRef.body := by
  refine ⟨trivial, ?_⟩
  show Cmd.CallsOk _ rd (zeroLoads (.v AnName.chain) ++ _)
  rw [Cmd.callsOk_append]
  exact ⟨Cmd.callsOk_of_noCalls _ (by decide +kernel), ⟨trivial, fun _ _ => Iff.rfl, trivial⟩,
    ⟨trivial, fun _ _ => Iff.rfl, trivial⟩,
    callsOkArms_map _ _ fun k hk => ⟨ccl_iff rd k (List.mem_range.mp hk), trivial⟩, trivial, trivial, trivial⟩

/-- **`child_claim_list_any`'s core IR gives its meaning.** -/
theorem child_claim_list_any_fwd {rd : Reader} {args rets : List E}
    (h : coreProgram.Rel rd fn_idx% «child_claim_list_any» args rets) : ChildAnyM rd args rets :=
  anyRef_fwd (((rel_iff_sem (coreProgram_find?_at (j := idx% «child_claim_list_any») rfl) _ _).trans
    (Map.checkC_sem_iff an_linked _ _ (an_callsOk rd))).mp h)

end
end LeanVM.Guest.Functions.Digest
