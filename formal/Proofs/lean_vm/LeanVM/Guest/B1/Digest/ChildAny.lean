/-
  LeanVM.Guest.B1.Digest.ChildAny

  B1 for `child_claim_list_any`: a child's claim list rebuilt by hinted indices.
-/

module

public import LeanVM.Guest.B1.Digest.ChildAnyRef
public import LeanVM.Guest.CoreData
import LeanVM.Guest.B1.Common.Find
import LeanVM.KernelRfl
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Digest.RefSeed
meta import LeanVM.Guest.B1.Digest.ChildAnyRef

/-!
# `child_claim_list_any`, linked

`an_linked` is one kernel evaluation of the link check, calls included, of `child_claim_list_any`
against `anyRef`, given the map `anMap` computed when this module is elaborated (`an_map%`:
`inferSeeded` past the record chain, a heap buffer). Its calls name the loops' relations and the
last claims' meanings (`ccl_iff`), so its core relation gives its meaning `ChildAnyM`
(`child_claim_list_any_fwd`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

meta section

deriving instance Lean.ToExpr for AnName

/-- `an_map% nc`: the map of `child_claim_list_any__L{nc}`'s core function and `anyRef` at that size, as a
literal. -/
syntax (name := anMapStx) "an_map% " num : term

open Lean Elab Term in
def elabAnMap : TermElab := fun stx _ => do
  let nc := stx[1].isNatLit?.getD 0
  let f ← Ref.Elab.decFn (Name.str (Name.str `LeanVM.Guest.Fn s!"child_claim_list_any__L{nc}") "core")
  -- the record chain: the heap buffer's pointer, the value its hint defines, one past those before it
  let some k := f.body.findIdx? (fun | .atom (.hint _) => true | _ => false)
    | throwError "an_map%: no hint"
  let n := (((f.body.take k).filterMap fun | .atom a => some a | _ => none).flatMap Atom.vals).foldl
    (fun m (v : V) => max m (v.idx + 1)) 0
  return Ref.Elab.mapE (inferSeeded f (anyRef (if nc = 3 then listFns3 else listFns5)) (n + 1))

end

attribute [local term_elab anMapStx] elabAnMap

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

variable {W : ListFns}

/-- `child_claim_list_any__L5`'s map, computed at elaboration. -/
noncomputable def anMap5 : Map AnName := an_map% 5

/-- **`child_claim_list_any__L5`'s core function is linked to `anyRef`**, calls included. -/
theorem an_linked5 : anMap5.checkC Fn.«child_claim_list_any__L5».core (anyRef listFns5) = true := by
  decide +kernel

/-- `child_claim_list_any__L3`'s map, computed at elaboration. -/
noncomputable def anMap3 : Map AnName := an_map% 3

/-- **`child_claim_list_any__L3`'s core function is linked to `anyRef`**, calls included. -/
theorem an_linked3 : anMap3.checkC Fn.«child_claim_list_any__L3».core (anyRef listFns3) = true := by
  decide +kernel

private theorem callsOkArms_map {C : CallRel} {rd : Reader} (f : ℕ → List (Cmd AnName)) :
    ∀ l : List ℕ, (∀ x ∈ l, Cmd.CallsOk C rd (f x)) → Cmd.CallsOkArms C rd (l.map f)
  | [], _ => trivial
  | x :: l, h => ⟨h x (by simp), callsOkArms_map f l fun y hy => h y (by simp [hy])⟩

/-- `anyRef`'s calls name their callees' relations. -/
theorem an_callsOk (hW : W ∈ listFnsAll) (rd : Reader) : Cmd.CallsOk (coreProgram.Rel rd) rd (anyRef W).body := by
  refine ⟨trivial, ?_⟩
  show Cmd.CallsOk _ rd (zeroLoads (.v AnName.chain) ++ _)
  rw [Cmd.callsOk_append]
  exact ⟨Cmd.callsOk_of_noCalls _ (by decide +kernel), ⟨trivial, fun _ _ => Iff.rfl, trivial⟩,
    ⟨trivial, fun _ _ => Iff.rfl, trivial⟩,
    callsOkArms_map _ _ fun k hk => ⟨ccl_iff hW rd k (List.mem_range.mp hk), trivial⟩, trivial, trivial, trivial⟩

/-- **A core function linked to `anyRef W` gives `ChildAnyM W`.** -/
theorem childAny_fwd_of_linked (hW : W ∈ listFnsAll) {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    {m : Map AnName} (h : m.checkC fn (anyRef W) = true) {rd : Reader} {args rets : List E}
    (hr : coreProgram.Rel rd f args rets) : ChildAnyM W rd args rets :=
  anyRef_fwd (((rel_iff_sem hf _ _).trans (Map.checkC_sem_iff h _ _ (an_callsOk hW rd))).mp hr)

/-- **`child_claim_list_any`'s core IR gives its meaning**, at a compiled size. -/
theorem child_claim_list_any_fwd (hW : W ∈ listFnsAll) {rd : Reader} {args rets : List E}
    (h : coreProgram.Rel rd W.any args rets) : ChildAnyM W rd args rets :=
  forall_listFnsAll (p := fun W => coreProgram.Rel rd W.any args rets → ChildAnyM W rd args rets)
    (childAny_fwd_of_linked listFns5_mem find% «child_claim_list_any__L5» an_linked5)
    (childAny_fwd_of_linked listFns3_mem find% «child_claim_list_any__L3» an_linked3) W hW h

end
end LeanVM.Guest.B1.Digest
