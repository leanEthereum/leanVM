/-
  LeanVM.Compiler.Check.Complete.Frame.Dispatch

  The check of a fused `match` of calls is right.
-/

module

public import LeanVM.Compiler.Check.Complete.Frame.Stmts

/-!
# The fused `match` of calls

`Walks.dispatch`: the statement `ckDisp` accepts has its words, those of a call of the callee the selector picks, the
entry read from a shared jump table (`SiteOK.hshared`).
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Compiler.Kernel LeanVM.Parameters LeanVM.Core LeanVM.Semantics LeanVM.Compiler.Complete
open LeanVM.Core.Memory hiding Inst

@[expose] public section

theorem tableAt_mem {first : ℕ} {ts : List FnId} : ∀ {l : List (List FnId × ℕ)}, tableAt first l = some ts →
    (ts, first) ∈ l
  | [], h => nomatch h
  | (us, n) :: l, h => by
    rcases ife_cases h with ⟨hn, h⟩ | ⟨-, h⟩
    · cases h; rw [Nat.eq_of_beq_eq_true hn]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (tableAt_mem h)

theorem calleesOk_ok {id : ℕ} : ∀ (fs cs ts : List FnId), calleesOk id fs cs ts = true →
    cs = fs ∧ ts = fs ∧ ∀ f ∈ fs, f ≠ id
  | [], [], [], _ => ⟨rfl, rfl, fun _ h => nomatch h⟩
  | f :: fs, c :: cs, t :: ts, h => by
    simp only [calleesOk, band_iff, Nat.beq_eq, bnot_iff, beq_false] at h
    obtain ⟨rfl, rfl, h1, h⟩ := h
    obtain ⟨rfl, rfl, h2⟩ := calleesOk_ok _ _ _ h
    exact ⟨rfl, rfl, fun g hg => (List.mem_cons.mp hg).elim (fun h => h ▸ h1) (h2 g)⟩
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by cases h

/-- **A dispatch.** -/
theorem Walks.dispatch {x : V} {fs : List FnId} {args rets : List V} {e : Env} {ss : List Stmt} {st : CSt}
    {ps : List PStmt} {r : Res} (hc : ckDisp x fs args rets e ss st ps = some r) :
    Walks e [.dispatch x fs args rets] st ps r ss := by
  refine Walks.single fun {κ₀ Γ Ag cl ctx I} hS {Φ} tl i₀ pos hi ht hp => ?_
  have hE := hS.toEnvOK
  unfold ckDisp at hc
  split at hc
  swap
  · cases hc
  next h cs nfp jc lx entry one sfp first las lrs ps1 =>
  split at hc
  swap
  · cases hc
  next ts hnth =>
  replace hc := ife_some hc
  obtain ⟨hb, hc⟩ := hc
  simp only [band_iff] at hb
  obtain ⟨hcs, hlx, hone, hsf, hargs⟩ := hb
  obtain ⟨rfl, rfl, hself⟩ := calleesOk_ok _ _ _ hcs
  have hmem := tableAt_mem hnth
  split at hc
  swap
  · cases hc
  next st1 hn =>
  unfold fallAt at hc
  split at hc
  swap
  · cases hc
  next st2 hrets =>
  cases hc
  have hpi : pick I.σ x args rets 0 ts = walk1 I.σ (.dispatch x ts args rets) := by rw [walk1]
  obtain ⟨j, hj, hxj, hw⟩ := pick_out 0 ts _ hpi hp.ns
  rw [Nat.zero_add] at hxj
  have hq : pos + las.length + 6 ≤ I.ops.length := by
    have := hp.ops.len (by simp [blockOps, stmtOps])
    rw [blockOps_length] at this
    simp only [blockSize, stmtSize] at this
    omega
  replace ht := ht _ hw
  rw [hw] at hp ⊢
  obtain ⟨Φ3, l3, i3, e3⟩ := news_ok hE [ofK (addressOfIndex (I.kf.getD i₀ 0)), I.kw (.local (pos + las.length + 6)),
    ofK (addressOfIndex (Γ.ent ts[j]))] rfl hi hn
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e3
  obtain ⟨Φ4, l4, i4, g4, hr⟩ := puts_ok hS.toInstOK ht i3 hrets
  have l04 := l3.trans l4
  obtain ⟨ha, ga⟩ := atCells_ok hE hi hargs
  obtain ⟨hla, ha⟩ := words_get ha
  obtain ⟨hlr, hr⟩ := words_get hr
  obtain ⟨gx, hlx⟩ := atCell_ok hE hi hlx
  have fn := l4 _ _ e3.1
  have fj := l4 _ _ e3.2.1
  have fe := l4 _ _ e3.2.2
  have fo := l04 _ _ (isOne_ok hi hone)
  have fs := l04 _ _ (isFp_ok hE hi hsf)
  have fx := l04 _ _ hlx
  have hu : ∀ v ∈ args ++ rets, v ∉ I.tmps := fun v hv => hp.uses v (by
    simp only [Stmt.usesList, Stmt.uses, List.append_nil, List.mem_cons, List.mem_append] at hv ⊢
    tauto)
  refine ⟨[.dispatch h ts nfp jc lx entry one sfp first las lrs], ps1, Φ4, rfl, l04, ?_, fun v hv => ?_,
    fun es he => ⟨st2, rfl, i4⟩, fun _ _ h => (nomatch h), i4.bd⟩
  · have hcl0 : cl[i₀]? = some ⟨ts[j], args, rets, true⟩ := by
      have := hp.cl 0 (by simp [outEs, calls, Ev.call?])
      simpa [outEs, calls, Ev.call?] using this
    refine blkW_ops_ctl' (ops := []) hS.hok [(Γ.tgt (pos + las.length + 6), ofK (addressOfIndex I.fp))]
      (by simp [outEs, calls, Ev.call?])
      ⟨fun _ h hm => by
        simp only [List.mem_singleton] at hm
        subst hm
        exact ⟨isInK_ofK _, isInK_ofK _⟩,
      fun j' hj' c hc hf => by
        obtain rfl : j' = 0 := by simp at hj'; omega
        simp [outEs, calls, Ev.call?] at hc
        subst hc
        exact absurd (hf.trans hS.hid) (hself _ (List.getElem_mem _))⟩
      (fun _ h => nomatch h)
      fun Ψ hΨ σ' hσ kh cs ks next kj kret khalt hXo hcs hks hk => ?_
    simp only [outEs, calls, Ev.call?, List.filterMap_cons, List.filterMap_nil] at hks
    obtain ⟨kfp, ks', rfl, hkf, hkh⟩ := ksAt_one hks
    have hcs' : ctrlSplit cs = some (.dispatch x ts args rets, tl) := by rw [hcs]; rfl
    have hrd := hS.rds Ψ σ' kh
    have hkfp : I.kf.getD i₀ 0 = kfp := by simp [List.getD_eq_getElem?_getD, hkf]
    have hsz : ∀ {n w}, Φ4 n = some w → n < I.size := fun hn => (i4.dom _ _ hn).2.2.1
    have hfw : ∀ {n w}, Φ4 n = some w → Complete.fwd I.hdr ⟨patchT I Ψ σ', kh⟩ n = w := fun hn => i4.fwd hn hΨ σ' kh
    have hfn := hfw fn
    rw [hkfp] at hfn
    have hkid := fun κ L hL => hS.hKid σ' Ψ kh κ L hL i₀ _ kfp hcl0 hkf
    have hargs1 : ∀ k (hk : k < las.length) (hk1 : k < args.length), las[k] < I.size ∧
        Complete.fwd I.hdr ⟨patchT I Ψ σ', kh⟩ las[k] = σ' args[k] := fun k hk hk1 =>
      have hg := l04 _ _ (ha k hk hk1)
      ⟨hsz hg, (hfw hg).trans (hσ _ (hu _ (List.mem_append_left _ (List.getElem_mem _)))).symm⟩
    have hrets1 : ∀ k (hk : k < lrs.length) (hk1 : k < rets.length), lrs[k] < I.size ∧
        Complete.fwd I.hdr ⟨patchT I Ψ σ', kh⟩ lrs[k] = σ' rets[k] := fun k hk hk1 =>
      have hg := hr k hk hk1
      ⟨hsz hg, (hfw hg).trans (hσ _ (hu _ (List.mem_append_right _ (List.getElem_mem _)))).symm⟩
    simp only [wLc, wS, hcs']
    refine ⟨dispatchPre_segW hrd (hsz fn) (hsz fj) (hsz fx) (hsz fe) (hsz fs) hfn
      (fun k hk => ⟨(hargs1 k hk (hla ▸ hk)).1, fun κ L hL => by
        rw [(hargs1 k hk (hla ▸ hk)).2]
        exact (hkid κ L hL).2.2.1 k (hla ▸ hk)⟩)
      (fun κ L hL => by
        rw [hfn]
        have := (hkid κ L hL).2.2.2.1
        simpa [hla, hlr, argBase] using this)
      ((hfw fj).trans (hS.hkw _))
      (fun κ L hL => by
        have := hkid κ L hL
        rw [hkh] at this
        exact ⟨by rw [this.1, hfw fj, hS.hkw, hS.hlocB _ hq], by rw [hfw fs]; exact this.2.1⟩)
      ((hfw fx).trans hxj)
      (fun κ L hL => by rw [hfw fe]; exact hS.hshared _ hmem σ' Ψ kh κ L hL j hj),
      jw_of hrd (hsz fo) (hsz fe) (hsz fn) (by rw [hfw fo]; exact one_K) (by rw [hfw fe]; exact isInK_ofK _)
        (by rw [hfn]; exact isInK_ofK _) (fun h0 => absurd (hfw fo ▸ h0) one_ne_zero) fun _ => ?_⟩
    refine ⟨ts[j], List.getElem_mem _, ⟨⟨_, hcl0, rfl, rfl⟩, hfw fe, hfn, hkh⟩, callRets_segW hrd
      (hsz fn) hfn fun k hk => ⟨(hrets1 k hk (hlr ▸ hk)).1, fun κ L hL => ?_⟩, ?_⟩
    · rw [(hrets1 k hk (hlr ▸ hk)).2]
      have := (hkid κ L hL).2.2.2.2.1 rfl k (hlr ▸ hk)
      simpa [argBase, hla] using this
    · have := hk tl rfl
      simpa [outEs, calls, Ev.call?] using this
  · have hv1 : v = x ∨ v ∈ args ∨ v ∈ rets := by
      simp [pathVals, outEs, retVals, pathSels, sels1, hw, Ev.uses] at hv
      tauto
    rcases hv1 with rfl | hv1 | hv1
    · exact gx.mono l04
    · exact (ga v hv1).mono l04
    · exact g4 v hv1

end
end LeanVM.Compiler.CheckC
