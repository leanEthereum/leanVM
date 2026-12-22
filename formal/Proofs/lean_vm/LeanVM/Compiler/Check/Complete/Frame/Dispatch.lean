/-
  LeanVM.Compiler.Check.Complete.Frame.Dispatch

  The check of a fused `match` of calls is right.
-/

module

public import LeanVM.Compiler.Check.Complete.Frame.Branch

/-!
# The fused `match` of calls

`dispatch_spec`: the statement `ckDisp` accepts has its words, those of a call of the callee the selector picks, the
entry read from a shared jump table (`SiteOK.hshared`).
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Parameters LeanVM.Core LeanVM.Semantics LeanVM.Compiler.Complete
open LeanVM.Core.Memory hiding Inst

@[expose] public section

theorem tableAt_mem {first : ℕ} {ts : List FnId} : ∀ {l : List (List FnId × ℕ)}, tableAt first l = some ts →
    (ts, first) ∈ l
  | [], h => nomatch h
  | (us, n) :: l, h => by
    rw [tableAt, Bool.cond_eq_ite] at h
    split at h
    · next hn => cases h; rw [Nat.eq_of_beq_eq_true hn]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (tableAt_mem h)

theorem calleesOk_ok {id : ℕ} : ∀ (fs cs ts : List FnId), calleesOk id fs cs ts = true →
    cs = fs ∧ ts = fs ∧ ∀ f ∈ fs, f ≠ id
  | [], [], [], _ => ⟨rfl, rfl, fun _ h => nomatch h⟩
  | f :: fs, c :: cs, t :: ts, h => by
    simp only [calleesOk, Bool.and_eq_true, Nat.beq_eq, Bool.not_eq_true', beq_false] at h
    obtain ⟨rfl, rfl, h1, h⟩ := h
    obtain ⟨rfl, rfl, h2⟩ := calleesOk_ok _ _ _ h
    exact ⟨rfl, rfl, fun g hg => (List.mem_cons.mp hg).elim (fun h => h ▸ h1) (h2 g)⟩
  | [], [], _ :: _, h | [], _ :: _, _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by simp [calleesOk] at h

section

variable {κ₀ : ℕ} {Γ : Site κ₀} {Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop} {cl : List Call}
  {ctx : Compiler.Ctx} {e : Env} {I : Inst} {st : CSt} {Φ : PF}

/-- **A dispatch.** -/
theorem dispatch_spec (x : V) (fs : List FnId) (args rets : List V) :
    StmtSpec (ckDisp x fs args rets) (.dispatch x fs args rets) := by
  intro κ₀ Γ Ag cl ctx e I hS st ps r Φ tl i₀ pos hc hi hp
  have hE := hS.toEnvOK
  unfold ckDisp at hc
  split at hc
  · next h cs nfp jc lx entry one first las lrs ps1 =>
    split at hc
    · next ts hnth =>
      rw [Bool.cond_eq_ite] at hc
      split at hc
      · next hb =>
        simp only [Bool.and_eq_true] at hb
        obtain ⟨hcs, hf1, hf2, hf3, hlx, hone, hargs⟩ := hb
        obtain ⟨rfl, rfl, hself⟩ := calleesOk_ok _ _ _ hcs
        have hmem := tableAt_mem hnth
        split at hc
        · next st1 hn =>
          rw [Bool.cond_eq_ite] at hc
          split at hc
          · next hrets =>
            cases hc
            have hpi : pick I.σ x args rets 0 ts = walk1 I.σ (.dispatch x ts args rets) := by rw [walk1]
            obtain ⟨j, hj, hxj, hw⟩ := pick_out 0 ts _ hpi hp.ns
            rw [Nat.zero_add] at hxj
            have hq : pos + las.length + 5 ≤ I.ops.length := by
              have := hp.ops.len (by simp [blockOps, stmtOps])
              rw [blockOps_length] at this
              simp only [blockSize, stmtSize] at this
              omega
            rw [hw] at hp ⊢
            obtain ⟨Φ1, l1, i1, e1⟩ := hi.wr hE hf1 (ofK (addressOfIndex (I.kf.getD i₀ 0)))
            obtain ⟨Φ2, l2, i2, e2⟩ := i1.wr hE hf2 (I.kw (.local (pos + las.length + 5)))
            obtain ⟨Φ3, l3, i3, e3⟩ := i2.wr hE hf3 (ofK (addressOfIndex (Γ.ent ts[j])))
            obtain ⟨Φ4, l4, i4, g4⟩ := needVs_ok hE rets _ _ i3 hn
            have l04 := ((l1.trans l2).trans l3).trans l4
            obtain ⟨hla, ha⟩ := atCells_ok hE hi args _ hargs
            obtain ⟨hlr, hr⟩ := atCells_ok hE i4 rets _ hrets
            have fn := ((l2.trans l3).trans l4) _ _ e1
            have fj := (l3.trans l4) _ _ e2
            have fe := l4 _ _ e3
            have fo := l04 _ _ (isOne_ok hi hone)
            have fx := l04 _ _ (atCell_ok hE hi hlx).2
            have hu : ∀ v ∈ args ++ rets, v ∉ I.tmps := fun v hv => hp.uses v (by
              simp only [Stmt.usesList, Stmt.uses, List.append_nil, List.mem_cons, List.mem_append] at hv ⊢
              tauto)
            refine ⟨[.dispatch h ts nfp jc lx entry one first las lrs], ps1, Φ4, rfl, l04, ?_, fun v hv => ?_,
              fun es he => ⟨st1, rfl, i4⟩, fun _ _ h => (nomatch h), i4.bd⟩
            · have hcl0 : cl[i₀]? = some ⟨ts[j], args, rets, true⟩ := by
                have := hp.cl 0 (by simp [outEs, calls, Ev.call?])
                simpa [outEs, calls, Ev.call?] using this
              refine blkW_ops_ctl' (ops := []) hS.hok [(Γ.tgt (pos + las.length + 5), ofK (addressOfIndex I.fp))]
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
              simp only [blockSize, Nat.add_zero] at hXo hks ⊢
              obtain ⟨-, hks⟩ := hks
              obtain ⟨⟨kfp, hks0, hkf⟩, -, hkh⟩ := hks 0 (by simp [outEs, calls, Ev.call?])
              simp only [Nat.add_zero, List.getD_cons_zero] at hks0 hkf hkh
              obtain ⟨ks', rfl⟩ : ∃ ks', ks = (i₀, kfp) :: ks' := by
                cases ks with
                | nil => simp at hks0
                | cons p ks' =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at hks0; exact ⟨ks', by rw [hks0]⟩
              have hcs' : ctrlSplit cs = some (.dispatch x ts args rets, tl) := by rw [hcs]; rfl
              have hrd := hS.rds Ψ σ' kh
              have hkfp : I.kf.getD i₀ 0 = kfp := by simp [List.getD_eq_getElem?_getD, hkf]
              have hsz : ∀ {n w}, Φ4 n = some w → n < I.size := fun hn => (i4.dom _ _ hn).2.2.1
              have hfw : ∀ {n w}, Φ4 n = some w → fwd I.hdr ⟨patchT I Ψ σ', kh⟩ n = w := fun hn => i4.fwd hn hΨ σ' kh
              have hfn := hfw fn
              rw [hkfp] at hfn
              have hkid := fun κ L hL => hS.hKid σ' Ψ kh κ L hL i₀ _ kfp hcl0 hkf
              have hargs1 : ∀ k (hk : k < las.length) (hk1 : k < args.length), las[k] < I.size ∧
                  fwd I.hdr ⟨patchT I Ψ σ', kh⟩ las[k] = σ' args[k] := fun k hk hk1 =>
                have hg := l04 _ _ (ha k hk hk1).2
                ⟨hsz hg, (hfw hg).trans (hσ _ (hu _ (List.mem_append_left _ (List.getElem_mem _)))).symm⟩
              have hrets1 : ∀ k (hk : k < lrs.length) (hk1 : k < rets.length), lrs[k] < I.size ∧
                  fwd I.hdr ⟨patchT I Ψ σ', kh⟩ lrs[k] = σ' rets[k] := fun k hk hk1 =>
                have hg := (hr k hk hk1).2
                ⟨hsz hg, (hfw hg).trans (hσ _ (hu _ (List.mem_append_right _ (List.getElem_mem _)))).symm⟩
              simp only [wLc, wS, hcs']
              refine ⟨dispatchPre_segW hrd (by have := hE.two; omega) (hsz fn) (hsz fj) (hsz fx) (hsz fe) hfn
                (fun k hk => ⟨(hargs1 k hk (hla ▸ hk)).1, fun κ L hL => by
                  rw [(hargs1 k hk (hla ▸ hk)).2]
                  exact (hkid κ L hL).2.2.1 k (hla ▸ hk)⟩)
                ((hfw fj).trans (hS.hkw _))
                (fun κ L hL => by
                  have := hkid κ L hL
                  rw [hkh] at this
                  exact ⟨by rw [this.1, hfw fj, hS.hkw, hS.hlocB _ hq], this.2.1⟩)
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
              · exact (atCell_ok hE hi hlx).1.mono l04
              · exact ((atCells_words hE hi args _ hargs).2 v hv1).mono l04
              · exact g4 v hv1
          · cases hc
        · cases hc
      · cases hc
    · cases hc
  · cases hc

end

end
end LeanVM.Compiler.CheckC
