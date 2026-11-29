/-
  LeanVM.Guest.CoreMode.Fam.ResT

  The loops' termination facts: at every honest instance of a loop helper, its counter is below its
  end.
-/

module

public import LeanVM.Guest.CoreMode.Fam.LoopTree
public import LeanVM.Guest.CoreMode.Gen.LoopCheck
public import LeanVM.Guest.CoreMode.Fam.RefAll

/-!
# The termination facts of the honest instances

Every function of the guest passes `Res.termChk` (`Res.termAll`), so the program is `Res.ProgOk`
(`progOk_guest`). On the honest tree every instance of a loop helper has as counter a power `g^e`,
`e` and its subtree's words at most the tree's words plus one (`Res.insts_ctr`), and its run reaches
its end `m ≥ 1` iterations later, `m` at most its subtree's words (`Res.chain`): the end is
`g^(e + m)` (`loop_term`), its second parameter or the constant its shape names (`endOfFn`).
-/

namespace LeanVM.Guest.EndExec

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory
open LeanVM.Guest.Res (termChk endOfFn bodyOf entL ProgOk CtrOk endVal)
open LeanVM.Prover.Exec

@[expose] public section

theorem termChk_find {f : String} {fn : Fn} (hf : coreProgram.find? f = some fn) : termChk fn = true := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hf)
  exact Res.termAll.all hj

theorem endOfFn_tail {fn : Fn} {e : Option ℕ} (h : endOfFn fn = some e) : (loopTail fn e).isSome = true := by
  unfold endOfFn at h
  split_ifs at h with h0
  · cases h; exact h0
  · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    exact List.find?_some (p := fun e ↦ (loopTail fn (some e)).isSome) hx

theorem endOfFn_lt {fn : Fn} {N : ℕ} (h : endOfFn fn = some (some N)) : N < 256 := by
  unfold endOfFn at h
  split_ifs at h
  · cases h
  · obtain ⟨x, hx, hxN⟩ := Option.map_eq_some_iff.mp h
    cases hxN
    exact List.mem_range.mp (List.mem_of_find?_eq_some hx)

/-- **The guest passes the loops' check.** -/
theorem progOk_guest : ProgOk coreProgram where
  loop f fn hf hl := by
    have h := termChk_find hf
    have hn := fn_name_of_find hf
    simp only [termChk, bodyOf, hl, Bool.not_true, Bool.false_or, ↓reduceIte, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp h2
    exact ⟨hn ▸ h1, e, he, loopShape_of (endOfFn_tail he) (Res.entL_noRet _ h3), h3⟩
  body f fn hf hl := by
    have h := termChk_find hf
    simp only [termChk, bodyOf, hl, Bool.not_false, Bool.true_or, Bool.true_and, Bool.false_eq_true,
      ↓reduceIte] at h
    exact h

/-- **A loop helper's counter is below its end** at an honest instance: the counter `g^e`, the end `g^(e + m)`,
`1 ≤ m`, `e + m` at most the memory's words plus one. -/
theorem loop_term {r : Ref} (hr : r.Ok) {I : Inst} (hI : I ∈ honestInsts coreProgram r.fs r.H r.hdr r.T)
    {f : String} {σ : Val} {bufs : List ℕ} {kids : List Tree} (hIt : I.t = .node f σ bufs kids) {fn : Fn}
    (hf : coreProgram.find? f = some fn) (hl : fn.loop = true) :
    ∃ e, endOfFn fn = some e ∧ ∃ p0 prest e1 m, fn.params = p0 :: prest ∧ σ p0 = ofK (addressOfIndex e1) ∧
      endVal σ fn e = ofK (addressOfIndex (e1 + m)) ∧ 1 ≤ m ∧ e1 + m ≤ 2 ^ 28 + 1 := by
  obtain ⟨rd, hH⟩ := hr.honest
  obtain ⟨args, rets, hv⟩ : ∃ args rets, I.t.Valid coreProgram rd args rets := by
    rcases insts_good r.T _ r.hdr hH.valid I hI with h' | ⟨_, _, h'⟩
    · exact h'
    · rw [hIt] at h'; cases h'
  rw [hIt] at hv
  obtain ⟨-, e, he, hs, -⟩ := progOk_guest.loop f _ hf hl
  have hT : r.T.total r.fs ≤ 2 ^ 28 := hr.total.trans (Nat.pow_le_pow_right (by norm_num) hr.log28)
  have hfs : ∀ g, 1 ≤ r.fs g := hr.fs_pos
  have hroot : CtrOk coreProgram r.fs (r.T.total r.fs + 1) r.T := by
    intro g σ' _ _ fn' hT' hg hl'
    have := (progOk_guest.loop g fn' hg hl').1
    have hn := hr.name
    rw [hT'] at hn
    simp only [Tree.name] at hn
    subst hn
    exact absurd this (by decide)
  obtain ⟨p0, prest, e1, hps, hσ0, he1⟩ := Res.insts_ctr hfs progOk_guest r.T _ r.hdr hH.valid le_rfl hroot I hI
    f σ bufs kids _ hIt hf hl
  obtain ⟨m, p0', prest', hps', hm1, hm2, hm⟩ := Res.chain hfs _ le_rfl hv hf hs
  rw [hps] at hps'
  obtain ⟨rfl, rfl⟩ := List.cons.inj hps'
  rw [← hIt] at hm2
  refine ⟨e, he, p0, prest, e1, m, hps, hσ0, ?_, hm1, by omega⟩
  rw [← hm, hσ0, Res.ofK_gpow_add]

end

end LeanVM.Guest.EndExec
