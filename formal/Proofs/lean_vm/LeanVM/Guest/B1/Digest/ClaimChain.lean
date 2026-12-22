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
meta import LeanVM.Guest.B1.Digest.ListFns

/-!
# `claim_list_chain`, linked

`ch_linked` is one kernel evaluation of the link check, calls included, of `claim_list_chain`
against `chRef`, given the map `chMap` computed when this module is elaborated (`ch_map%`:
`inferSeeded` past the record chain, a heap buffer). Its calls name the loops' relations and the
tail's meaning (`claim_list_tail_iff`), so its core relation implies its meaning `ClaimChainM`
(`claim_list_chain_fwd`).
-/

namespace LeanVM.Guest.B1.Digest

open LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Ref

meta section

deriving instance Lean.ToExpr for ChName

/-- `ch_map% nc`: the map of `claim_list_chain__L{nc}`'s core function and `chRef` at that size, as a literal. -/
syntax (name := chMapStx) "ch_map% " num : term

open Lean Elab Term in
def elabChMap : TermElab := fun stx _ => do
  let nc := stx[1].isNatLit?.getD 0
  let f ← Ref.Elab.decFn (Name.str (Name.str `LeanVM.Guest.Fn s!"claim_list_chain__L{nc}") "core")
  -- the record chain: the heap buffer's pointer, the value its hint defines, one past those before it
  let some k := f.body.findIdx? (fun | .atom (.hint _) => true | _ => false)
    | throwError "ch_map%: no hint"
  let n := (((f.body.take k).filterMap fun | .atom a => some a | _ => none).flatMap Atom.vals).foldl
    (fun m (v : V) => max m (v.idx + 1)) 0
  return Ref.Elab.mapE (inferSeeded f (chRef (if nc = 3 then listFns3 else listFns5)) (n + 1))

end

attribute [local term_elab chMapStx] elabChMap

open LeanVM.Parameters LeanVM.Semantics

@[expose] public section

variable {W : ListFns}

/-- `claim_list_chain__L5`'s map, computed at elaboration. -/
noncomputable def chMap5 : Map ChName := ch_map% 5

/-- **`claim_list_chain__L5`'s core function is linked to `chRef`**, calls included. -/
theorem ch_linked5 : chMap5.checkC Fn.«claim_list_chain__L5».core (chRef listFns5) = true := by
  decide +kernel

/-- `claim_list_chain__L3`'s map, computed at elaboration. -/
noncomputable def chMap3 : Map ChName := ch_map% 3

/-- **`claim_list_chain__L3`'s core function is linked to `chRef`**, calls included. -/
theorem ch_linked3 : chMap3.checkC Fn.«claim_list_chain__L3».core (chRef listFns3) = true := by
  decide +kernel

/-- `chRef`'s calls name their callees' relations. -/
theorem ch_callsOk (hW : W ∈ listFnsAll) (rd : Reader) : Cmd.CallsOk (coreProgram.Rel rd) rd (chRef W).body := by
  rw [chRef, Cmd.callsOk_append]
  exact ⟨Cmd.callsOk_of_noCalls _ (by decide +kernel), ⟨trivial, fun _ _ => Iff.rfl, trivial⟩,
    ⟨trivial, fun _ _ => Iff.rfl, trivial⟩, claim_list_tail_iff hW rd, trivial, trivial, trivial, trivial, trivial,
    trivial⟩

/-- **A core function linked to `chRef W` gives `ClaimChainM W`.** -/
theorem claimChain_fwd_of_linked (hW : W ∈ listFnsAll) {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    {m : Map ChName} (h : m.checkC fn (chRef W) = true) {rd : Reader} {args rets : List E}
    (hr : coreProgram.Rel rd f args rets) : ClaimChainM W rd args rets :=
  chRef_fwd hW (((rel_iff_sem hf _ _).trans (Map.checkC_sem_iff h _ _ (ch_callsOk hW rd))).mp hr)

/-- **`claim_list_chain`'s core IR gives its meaning**, at a compiled size. -/
theorem claim_list_chain_fwd (hW : W ∈ listFnsAll) {rd : Reader} {args rets : List E}
    (h : coreProgram.Rel rd W.chain args rets) : ClaimChainM W rd args rets :=
  forall_listFnsAll (p := fun W => coreProgram.Rel rd W.chain args rets → ClaimChainM W rd args rets)
    (claimChain_fwd_of_linked listFns5_mem find% «claim_list_chain__L5» ch_linked5)
    (claimChain_fwd_of_linked listFns3_mem find% «claim_list_chain__L3» ch_linked3) W hW h

end
end LeanVM.Guest.B1.Digest
