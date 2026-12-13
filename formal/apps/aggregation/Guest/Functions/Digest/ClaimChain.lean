/-
  Guest.Functions.Digest.ClaimChain

  The function level for `claim_list_chain`: a non-empty claim list's hash, by its frames and its rest.
-/

module

public import Guest.Functions.Digest.ClaimChainRef
public import Guest.CoreData
import Guest.Functions.Common.Find
import Common.KernelRfl
meta import Guest.Ref.Elab
meta import Guest.Functions.Digest.RefSeed
meta import Guest.Functions.Digest.ClaimChainRef

/-!
# `claim_list_chain`, linked

`ch_linked` is one kernel evaluation of the link check, calls included, of `claim_list_chain`
against `chRef`, given the map `chMap` computed when this module is elaborated (`ch_map%`:
`inferSeeded` past the record chain, a heap buffer). Its calls name the loops' relations and the
tail's meaning (`claim_list_tail_iff`), so its core relation is its meaning `ClaimChainM`
(`claim_list_chain_fwd`, `claim_list_chain_bwd`).
-/

namespace LeanVM.Guest.Functions.Digest

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref
open Common.Parameters

meta section

deriving instance Lean.ToExpr for ChName

/-- `ch_map%`: the map of `claim_list_chain`'s core function and `chRef`, as a literal. -/
syntax (name := chMapStx) "ch_map%" : term

open Lean Elab Term in
def elabChMap : TermElab := fun _ _ => do
  let f ← Ref.Elab.decFn ``Fn.«claim_list_chain».core
  -- the record chain: the heap buffer's pointer, the value its hint defines, one past those before it
  let some k := f.body.findIdx? (fun | .atom (.hint _) => true | _ => false)
    | throwError "ch_map%: no hint"
  let n := (((f.body.take k).filterMap fun | .atom a => some a | _ => none).flatMap Atom.vals).foldl
    (fun m (v : V) => max m (v.idx + 1)) 0
  return Ref.Elab.mapE (inferSeeded f chRef (n + 1))

end

attribute [local term_elab chMapStx] elabChMap

open LeanVM.Parameters LeanVM.Semantics
open Common.Parameters

@[expose] public section

/-- `claim_list_chain`'s map, computed at elaboration. -/
noncomputable def chMap : Map ChName := ch_map%

/-- **`claim_list_chain`'s core function is linked to `chRef`**, calls included. -/
theorem ch_linked : chMap.checkC Fn.«claim_list_chain».core chRef = true := by
  decide +kernel

/-- `chRef`'s calls name their callees' relations. -/
theorem ch_callsOk (rd : Reader) : Cmd.CallsOk (coreProgram.Rel rd) rd chRef.body := by
  rw [chRef, Cmd.callsOk_append]
  exact ⟨Cmd.callsOk_of_noCalls _ (by decide +kernel), ⟨trivial, fun _ _ => Iff.rfl, trivial⟩,
    ⟨trivial, fun _ _ => Iff.rfl, trivial⟩, claim_list_tail_iff rd, trivial, trivial, trivial, trivial, trivial,
    trivial⟩

/-- **`claim_list_chain`'s core IR gives its meaning.** -/
theorem claim_list_chain_fwd {rd : Reader} {args rets : List E}
    (h : coreProgram.Rel rd fn_idx% «claim_list_chain» args rets) : ClaimChainM rd args rets :=
  chRef_fwd (((rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_chain»)
    (f := fn% «claim_list_chain») (by kernel_rfl)) _ _).trans
    (Map.checkC_sem_iff ch_linked _ _ (ch_callsOk rd))).mp h)

/-- **`claim_list_chain`'s meaning gives its core relation.** -/
theorem claim_list_chain_bwd {rd : Reader} {args rets : List E} (h : ClaimChainM rd args rets) :
    coreProgram.Rel rd fn_idx% «claim_list_chain» args rets :=
  ((rel_iff_sem (coreProgram_find?_nth (j := idx% «claim_list_chain») (f := fn% «claim_list_chain»)
    (by kernel_rfl)) _ _).trans (Map.checkC_sem_iff ch_linked _ _ (ch_callsOk rd))).mpr (chRef_bwd h)

end
end LeanVM.Guest.Functions.Digest
