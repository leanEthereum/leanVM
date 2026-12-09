/-
  LeanVM.Guest.B1.Digest.ClaimChain

  B1 for `claim_list_chain`: a non-empty claim list's hash, by its frames and its rest.
-/

module

public import LeanVM.Guest.B1.Digest.ClaimChainRef
public import LeanVM.Guest.CoreData
import LeanVM.Guest.B1.Common.Find
import LeanVM.KernelRfl
meta import LeanVM.Guest.Ref.Elab
meta import LeanVM.Guest.B1.Digest.RefSeed
meta import LeanVM.Guest.B1.Digest.ClaimChainRef

/-!
# `claim_list_chain`, linked

`ch_linked` is one kernel evaluation of the link check, calls included, of `claim_list_chain`
against `chRef`, given the map `chMap` computed when this module is elaborated (`ch_map%`:
`inferSeeded` past the record chain, a heap buffer whose offsets the body forms before any command
reads it). Its calls name the loops' relations and the tails' meanings (`claim_list_tail{f}_iff`),
so its core relation gives its meaning `ClaimChainM` (`claim_list_chain_fwd`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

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

@[expose] public section

/-- `claim_list_chain`'s map, computed at elaboration. -/
noncomputable def chMap : Map ChName := ch_map%

/-- **`claim_list_chain`'s core function is linked to `chRef`**, calls included. -/
theorem ch_linked : chMap.checkC Fn.«claim_list_chain».core chRef = true := by
  decide +kernel

private theorem tail_ok (rd : Reader) (br f : ℕ) (hf : f < 2) :
    Cmd.CallsOk (coreProgram.Rel rd) rd (chTail br f) := by
  refine ⟨?_, trivial, trivial, trivial⟩
  rcases f with _ | _ | f
  · exact claim_list_tail0_iff rd
  · exact claim_list_tail1_iff rd
  · omega

private theorem loop_ok (rd : Reader) (f : FnId) (x n c ent : Tm ChName) :
    Cmd.CallsOk (coreProgram.Rel rd) rd [chLoop f x n c ent] :=
  ⟨⟨trivial, fun _ _ => Iff.rfl, trivial⟩, trivial⟩

/-- `chRef`'s calls name their callees' relations. -/
theorem ch_callsOk (rd : Reader) : Cmd.CallsOk (coreProgram.Rel rd) rd chRef.body := by
  refine ⟨⟨⟨⟨tail_ok rd 0 1 (by omega), ?_⟩, trivial⟩, ?_⟩, trivial, trivial, trivial, trivial, trivial,
    trivial⟩
  · rw [Cmd.callsOk_append, Cmd.callsOk_append]
    exact ⟨⟨chFrame_callsOk _ _ _, loop_ok rd _ _ _ _ _⟩, tail_ok rd 1 0 (by omega)⟩
  · rw [Cmd.callsOk_append, Cmd.callsOk_append]
    exact ⟨⟨chFrame_callsOk _ _ _, ⟨⟨trivial, fun _ _ => Iff.rfl, trivial⟩, loop_ok rd _ _ _ _ _⟩⟩,
      tail_ok rd 2 0 (by omega)⟩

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
end LeanVM.Guest.B1.Digest
