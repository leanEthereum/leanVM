/-
  Guest.CoreMode.Fam.Kid

  A callee's returned values in its frame's cells on the reference memory.
-/

module

public import Guest.BytecodeLevel.CompleteDeployed
import Guest.EndExecW
public import Guest.Data.NameStrings
public import Guest.CoreMode.Fam.RefDefs

/-!
# A callee's returns

`kid_rets`: at an honest instance, a taken call's callee frame holds the call's returns after its
arguments: the callee is an honest instance there (`honest_kid`), valid on the call's words
(`BytecodeLevel.kidsValid_get`), so it runs and leaves its returns in its frame (`BytecodeLevel.inst_runs`, `BytecodeLevel.bytecodeHyps`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters Common.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Guest.Core LeanVM.Guest.Memory
  Common.Parameters
open LeanVM.Guest.BytecodeLevel (kidsValid_get calls_ne_main inst_runs bytecodeHyps)

public section

variable {r : Ref}

/-- **A taken call's returns in its callee's frame**, after its arguments. -/
theorem kid_rets (hr : r.Ok) {I : Inst} (hI : I ∈ honestInsts coreProgram BytecodeLevel.fs BytecodeLevel.H r.hdr r.T)
    {f : FnId} {σ : Val} {bufs : List ℕ} {kids : List Tree} (ht : I.t = .node f σ bufs kids) {fn : Fn}
    (hf : coreProgram.find? f = some fn) {es : List Ev} {vs : List V} (hw : walk σ fn.body = .ret es vs)
    {i kfp : ℕ} {c : Call} (hc : (calls es)[i]? = some c) (hk : I.kidFps[i]? = some kfp)
    (htk : c.taken = true) :
    ∀ k < c.rets.length, r.img.read (addressOfIndex (kfp + (2 + c.args.length + k))) =
      some (σ (c.rets.getD k (.n 0))) := by
  obtain ⟨rd, hH, hXh⟩ := hr.honest
  rcases insts_good r.T _ r.hdr (Covers.valid hH.toHonest hXh.covers) I hI with ⟨args, rets, hv⟩ | ⟨_, _, hph⟩
  swap
  · rw [ht] at hph; cases hph
  rw [ht] at hv
  obtain ⟨fn', hf', -, es', vs', hw', -, -, hkv⟩ := hv
  obtain rfl : fn = fn' := Option.some.inj (hf.symm.trans hf')
  rw [hw] at hw'
  obtain ⟨rfl, -⟩ := Out.ret.inj hw'
  obtain ⟨k', hk1, hkn, hkval⟩ := (kidsValid_get hkv).2 i c hc
  have hkids : I.t.kids = kids := by rw [ht]; rfl
  obtain ⟨J, hJ, hJt, hJfp, -⟩ := honest_kid hI (k := k') (by rw [hkids]; exact hk1)
  obtain rfl : kfp = J.fp := Option.some.inj (hk.symm.trans hJfp)
  have hne : c.f ≠ fn_idx% «main» := calls_ne_main hf hw (List.mem_of_getElem? hc)
  have hJn : J.t.name = c.f := by rw [hJt, hkn]
  obtain ⟨-, -, -, -, -, hrets⟩ := inst_runs bytecodeHyps hr.name hH hXh.covers (J.t.total BytecodeLevel.fs + 1) J hJ
    (Nat.lt_succ_self _) (fun hm ↦ absurd (hJn ▸ hm) hne) _ _ (by rw [hJt]; exact hkval htk)
  intro k hk'
  have := hrets k (by simpa using hk')
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk'] using this

end

end LeanVM.Guest.EndExec
