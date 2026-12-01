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

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.Res (termChk endOfFn endOfFn_tail endOfFn_lt bodyOf entL ProgOk CtrOk endVal)
open LeanVM.Guest.B2C (idxOf entryOf fn_of_idx idxOf_of_find shareOk_of chainApart_of read_argsL)
open LeanVM.Prover.Exec

@[expose] public section

theorem termChk_find {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn) : termChk fn = true := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_of_find?_eq_some hf)
  exact Res.termAll.all hj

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
  have hfs := hr.fs_pos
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
  have hfp := inst_fp_lt hr hI
  -- the frame's arguments
  have hS := shareOk_of h1 h2
  have hC := chainApart_of (B2C.cplOk_all _ h1 h2).last (End.staticOk_of h1 h2) (B2C.Chained.chainOk_all _ h1 h2)
  have hchk := End.staticOk_of h1 h2
  have hgood : (∃ σJ bufs kids es vs, I.t = .node f σJ bufs kids ∧ walk σJ (coreOf (i + 1)).body = .ret es vs ∧
      ∀ e ∈ es, e.Holds rd σJ) ∨ ∃ σJ, I.t = .phantom f σJ := by
    left
    have hv2 := hv
    unfold Tree.Valid at hv2
    obtain ⟨fn2, hf2, -, es, vs, hw, -, hh, -⟩ := hv2
    obtain rfl : fn2 = coreProgram[i] := Option.some.inj (hf2.symm.trans hfi)
    exact ⟨σ, bufs, kids, es, vs, hIt, by rw [hc]; exact hw, hh⟩
  have harg : ∀ k (hk : k < (coreOf (i + 1)).params.length), k < 2 →
      refMem r.img (I.fp + (2 + k)) = σ (coreOf (i + 1)).params[k] := fun k hk hk2 ↦ by
    have := read_argsL hH.toHonest hXh.covers hS hC hchk hI hj' hgood k hk
    rw [hIt] at this
    exact ((refRd_img hκ r.img) _ _ (by unfold maxCells at hfp; omega) this).2
  rw [hc] at harg
  have hp0 := harg 0 (by rw [hps]; simp) (by omega)
  simp only [hps, List.getElem_cons_zero, Nat.add_zero] at hp0
  have hbig : e1 + m ≤ 2 ^ 28 + 1 := by omega
  refine ⟨e1, e1 + m, ridx_fr (o := 2) (by rw [hp0, hσ0]) (by omega), ?_, by omega⟩
  cases e with
  | none =>
    cases prest with
    | nil =>
      simp only [endVal, hps] at hm
      rw [hσ0, Res.ofK_gpow_add] at hm
      exact absurd hm (Mode.ofK_gpow_ne_zero _)
    | cons p1 _ =>
      have hp1 := harg 1 (by rw [hps]; simp) (by omega)
      simp only [hps, List.getElem_cons_succ, List.getElem_cons_zero] at hp1
      simp only [endVal, hps] at hm
      refine ridx_fr (o := 3) ?_ (by omega)
      rw [hp1, ← hm, hσ0, Res.ofK_gpow_add]
  | some N =>
    have hN := endOfFn_lt he
    simp only [endVal] at hm
    rw [hσ0, Res.ofK_gpow_add] at hm
    have := gpow_inj (by omega) (by omega) (ofK_injective hm)
    show e1 + m = N
    exact this
