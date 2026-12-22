/-
  LeanVM.Compiler.Check.Complete.Frame.Stmts

  The checks of calls and returns are right.
-/

module

public import LeanVM.Compiler.Check.Complete.Frame.Walk

/-!
# The control statements, and the walk lemma

`stmt_ret`, `stmt_call`, `stmt_ite`, `stmt_match`; `blockOK` puts them together over a block.
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Parameters LeanVM.Core LeanVM.Semantics LeanVM.Compiler.Complete
open LeanVM.Core.Memory hiding Inst

@[expose] public section

variable {κ₀ : ℕ}

section

variable {Γ : Site κ₀} {Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop} {cl : List Call}
  {ctx : Compiler.Ctx} {e : Env} {I : Inst} {st : CSt} {Φ : PF}

theorem beq_false (a b : ℕ) : Nat.beq a b = false ↔ a ≠ b := by
  rw [← Bool.not_eq_true, Nat.beq_eq]

theorem atRun_ok (hE : EnvOK e I) (h : Inv I st Φ) : ∀ (vs : List V) (c : ℕ), atRun e st vs c = true →
    ∀ k (hk : k < vs.length), I.locs[vs[k]]? = some (.cell (c + k)) ∧ Φ (c + k) = some (I.σ vs[k])
  | [], _, _, k, hk => absurd hk (Nat.not_lt_zero _)
  | v :: vs, c, ha, k, hk => by
    rw [atRun, Bool.and_eq_true] at ha
    cases k with
    | zero => exact inCell_ok hE h ha.1
    | succ k =>
      have := atRun_ok hE h vs (Nat.succ c) ha.2 k (Nat.lt_of_succ_lt_succ hk)
      rwa [show Nat.succ c + k = c + (k + 1) by omega] at this

theorem atCells_ok (hE : EnvOK e I) (h : Inv I st Φ) : ∀ (vs : List V) (cs : List ℕ), atCells e st vs cs = true →
    cs.length = vs.length ∧ ∀ k (hk : k < cs.length) (hk1 : k < vs.length),
      Good I Φ vs[k] ∧ Φ cs[k] = some (I.σ vs[k])
  | [], [], _ => ⟨rfl, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | [], _ :: _, ha => by simp [atCells] at ha
  | _ :: _, [], ha => by simp [atCells] at ha
  | v :: vs, c :: cs, ha => by
    rw [atCells, Bool.and_eq_true] at ha
    obtain ⟨hl, ih⟩ := atCells_ok hE h vs cs ha.2
    refine ⟨by simp [hl], fun k hk hk1 => ?_⟩
    cases k with
    | zero => exact atCell_ok hE h ha.1
    | succ k => exact ih k (Nat.lt_of_succ_lt_succ hk) (Nat.lt_of_succ_lt_succ hk1)

theorem one_K : IsInK (1 : E) := (isInK_iff 1).mpr ⟨1, ofK_one.symm⟩

/-- The memories hold the patched frame. -/
theorem SiteOK.rds (hS : SiteOK Γ Ag cl ctx e I) (Ψ : ℕ → E) (σ' : Val) (kh : ℕ → E × E) :
    Rds (Ag σ' Ψ kh) I.fp I.size (fwd I.hdr ⟨patchT I Ψ σ', kh⟩) := fun κ L hL n hn => hS.hAg σ' Ψ kh κ L hL n hn

theorem stmt_ret (hS : SiteOK Γ Ag cl ctx e I) (vs : List V) : StmtOK Γ Ag cl ctx e I (.ret vs) := by
  have hE := hS.toEnvOK
  intro st ps r Φ tl i₀ pos hc hi hp
  have hpv : ∀ v ∈ pathVals I.σ [.ret vs] (walk1 I.σ (.ret vs)), v ∈ vs := fun v hv => by
    simpa [walk1, pathVals, outEs, retVals, pathSels, sels1] using hv
  rw [ckS.eq_def] at hc; dsimp only at hc
  split at hc
  · next h one ps1 =>
    rw [Bool.cond_eq_ite] at hc
    split at hc
    · next hb =>
      cases hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_false] at hb
      obtain ⟨hm, h1, hr⟩ := hb
      have ha := atRun_ok hE hi vs _ hr
      have ho := isOne_ok hi h1
      have hmf : ctx.isMain = false := by rw [hS.hmain]; simpa using hm
      refine ⟨[.ret h one], ps1, Φ, rfl, Le.refl _, ?_, fun v hv => ?_, fun _ h => (nomatch h), ?_, hi.bd⟩
      · refine blkW_ops_ctl (ops := []) hS.hok rfl (fun _ h => nomatch h)
          fun hp Ψ hΨ σ' hσ kh cs pos ks next kj kret khalt hX hk => ?_
        have hkr : kret := by simpa [hmf] using hk
        have hfo := hi.fwd ho hΨ σ' kh
        have h2 := hE.two
        dsimp only [wLc, wS]
        exact jw_of (hS.rds Ψ σ' kh) (hi.dom _ _ ho).2.2.1 (by omega) (by omega) (by rw [hfo]; exact one_K)
          (by simpa [fwd] using (hp.1 hmf).1) (by simpa [fwd] using (hp.1 hmf).2)
          (fun h0 => by rw [hfo] at h0; exact one_ne_zero h0) fun _ => hkr
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (hpv v hv)
        exact Good.of_cell (ha k hk).1 (ha k hk).2
      · intro es vs1 he _ k hk
        cases he
        exact (ha k hk).1
    · cases hc
  · next h one dest ps1 =>
    rw [Bool.cond_eq_ite] at hc
    split at hc
    · next hb =>
      cases hc
      simp only [Bool.and_eq_true, Nat.beq_eq] at hb
      obtain ⟨hm, h1, hf, hr⟩ := hb
      have hmt : ctx.isMain = true := by rw [hS.hmain]; simpa using hm
      obtain ⟨Φ1, l1, i1, hd⟩ := hi.wr hE hf (I.kw .endSentinel)
      have ho := l1 _ _ (isOne_ok hi h1)
      refine ⟨[.halt h one dest], ps1, Φ1, rfl, l1, ?_, fun v hv => (allKnown_ok hi vs hr v (hpv v hv)).mono l1,
        fun _ h => (nomatch h), fun _ _ _ h => absurd hm h, i1.bd⟩
      refine blkW_ops_ctl (ops := []) hS.hok rfl (fun _ h => nomatch h)
        fun hp Ψ hΨ σ' hσ kh cs pos ks next kj kret khalt hX hk => ?_
      have hkh : khalt := by simpa [hmt] using hk
      have hfo := i1.fwd ho hΨ σ' kh
      have hfd := i1.fwd hd hΨ σ' kh
      have hrd := hS.rds Ψ σ' kh
      dsimp only [wLc, wS]
      refine ⟨set_hw hrd (i1.dom _ _ hd).2.2.1 (hfd.trans (hS.hkw _)), jw_of hrd (i1.dom _ _ ho).2.2.1
        (i1.dom _ _ hd).2.2.1 (i1.dom _ _ ho).2.2.1 (by rw [hfo]; exact one_K) (by rw [hfd]; exact hS.hI.kend)
        (by rw [hfo]; exact one_K) (fun h0 => by rw [hfo] at h0; exact one_ne_zero h0) fun _ => ⟨?_, hkh⟩⟩
      rw [hfo, hE.main hm, ofK_gpow_zero]
    · cases hc
  · cases hc

theorem stmt_call (hS : SiteOK Γ Ag cl ctx e I) (f : FnId) (args rets : List V) :
    StmtOK Γ Ag cl ctx e I (.call f args rets) := by
  have hE := hS.toEnvOK
  intro st ps r Φ tl i₀ pos hc hi hp
  rw [ckS.eq_def] at hc; dsimp only at hc
  split at hc
  · next h c ps1 =>
    rw [Bool.cond_eq_ite] at hc
    split at hc
    · next hb =>
      simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq, beq_false, Bool.or_eq_true] at hb
      obtain ⟨hcal, hself, htail, hloop, hf1, hf2, hone, hargs⟩ := hb
      split at hc
      · next st1 hn =>
        rw [Bool.cond_eq_ite] at hc
        split at hc
        · next hrets =>
          cases hc
          obtain ⟨Φ1, l1, i1, e1⟩ := hi.wr hE hf1 (ofK (addressOfIndex (I.kf.getD i₀ 0)))
          obtain ⟨Φ2, l2, i2, e2⟩ := i1.wr hE hf2 (I.kw (.entry f))
          obtain ⟨Φ3, l3, i3, g3⟩ := needVs_ok hE rets _ _ i2 hn
          have l03 := (l1.trans l2).trans l3
          obtain ⟨hla, ha⟩ := atCells_ok hE hi args _ hargs
          obtain ⟨hlr, hr⟩ := atCells_ok hE i3 rets _ hrets
          have fn := (l2.trans l3) _ _ e1
          have fe := l3 _ _ e2
          have fo := l03 _ _ (isOne_ok hi hone)
          have hu : ∀ v ∈ args ++ rets, v ∉ I.tmps := fun v hv => hp.uses v (by
            simpa [Stmt.usesList, Stmt.uses] using hv)
          refine ⟨[.call h c], ps1, Φ3, rfl, l03, ?_, fun v hv => ?_, fun es he => ⟨st1, rfl, i3⟩,
            fun _ _ h => (nomatch h), i3.bd⟩
          · have hcl0 : cl[i₀]? = some ⟨f, args, rets, true⟩ := by
              have := hp.cl 0 (by simp [walk1, outEs, calls, Ev.call?])
              simpa [walk1, outEs, calls, Ev.call?] using this
            refine blkW_ops_ctl' (ops := []) hS.hok
              [(Γ.tgt (pos + (callPre c).length + 1), ofK (addressOfIndex I.fp))]
              (by simp [walk1, outEs, calls, Ev.call?])
              ⟨fun _ h hm => by
                simp only [List.mem_singleton] at hm
                subst hm
                exact ⟨isInK_ofK _, isInK_ofK _⟩,
              fun j hj c hc hf => by
                obtain rfl : j = 0 := by simp at hj; omega
                simp [walk1, outEs, calls, Ev.call?] at hc
                subst hc
                exact absurd (hf.trans hS.hid) hself⟩
              (fun _ h => nomatch h)
              fun Ψ hΨ σ' hσ kh cs ks next kj kret khalt hXo hcs hks hk => ?_
            simp only [blockSize, Nat.add_zero] at hXo hks ⊢
            obtain ⟨-, hks⟩ := hks
            obtain ⟨⟨kfp, hks0, hkf⟩, -, hkh⟩ := hks 0 (by simp [walk1, outEs, calls, Ev.call?])
            simp only [Nat.add_zero, List.getD_cons_zero] at hks0 hkf hkh
            obtain ⟨ks', rfl⟩ : ∃ ks', ks = (i₀, kfp) :: ks' := by
              cases ks with
              | nil => simp at hks0
              | cons p ks' =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hks0; exact ⟨ks', by rw [hks0]⟩
            have hcs' : ctrlSplit cs = some (.call f args rets, tl) := by rw [hcs]; rfl
            have hrd := hS.rds Ψ σ' kh
            have hkfp : I.kf.getD i₀ 0 = kfp := by simp [List.getD_eq_getElem?_getD, hkf]
            have hfo := i3.fwd fo hΨ σ' kh
            have hfe := i3.fwd fe hΨ σ' kh
            have hfn := i3.fwd fn hΨ σ' kh
            rw [hkfp] at hfn
            have hfe1 := hfe.trans ((hS.hkw _).trans (hS.hent f))
            have hsz : ∀ {n w}, Φ3 n = some w → n < I.size := fun hn => (i3.dom _ _ hn).2.2.1
            have hargs1 : ∀ k (hk : k < c.args.length) (hk1 : k < args.length), c.args[k] < I.size ∧
                fwd I.hdr ⟨patchT I Ψ σ', kh⟩ c.args[k] = σ' args[k] := fun k hk hk1 => by
              have hg := l03 _ _ (ha k hk hk1).2
              exact ⟨hsz hg, (i3.fwd hg hΨ σ' kh).trans
                (hσ _ (hu _ (List.mem_append_left _ (List.getElem_mem _)))).symm⟩
            have hrets1 : ∀ k (hk : k < c.rets.length) (hk1 : k < rets.length), c.rets[k] < I.size ∧
                fwd I.hdr ⟨patchT I Ψ σ', kh⟩ c.rets[k] = σ' rets[k] := fun k hk hk1 => by
              have hg := (hr k hk hk1).2
              exact ⟨hsz hg, (i3.fwd hg hΨ σ' kh).trans
                (hσ _ (hu _ (List.mem_append_right _ (List.getElem_mem _)))).symm⟩
            have hent1 : fwd I.hdr ⟨patchT I Ψ σ', kh⟩ c.entry = kwOf Γ (.entry c.callee) := by
              rw [hcal]; exact hfe.trans (hS.hkw _)
            simp only [wLc, wS, hcs']
            refine ⟨fun κ L hL => (hrd κ L hL _ (hsz fn)).trans (congrArg some hfn),
              callPre_segW hrd hE.two (hsz fe) (hsz fn) hent1 hfn
              (fun k hk => ⟨(hargs1 k hk (hla ▸ hk)).1, fun κ L hL => by
                rw [(hargs1 k hk (hla ▸ hk)).2]
                exact (hS.hKid σ' Ψ kh κ L hL i₀ _ kfp hcl0 hkf).2.2.1 k (hla ▸ hk)⟩)
              (fun hl κ L hL => by
                rw [hfn]
                have := (hS.hKid σ' Ψ kh κ L hL i₀ _ kfp hcl0 hkf).2.2.2.1
                  (hS.hreg f (hloop.resolve_left fun h => by rw [h] at hl; cases hl))
                simpa [hla, argBase] using this)
              (fun κ L hL => by
                have := hS.hKid σ' Ψ kh κ L hL i₀ _ kfp hcl0 hkf
                rw [hkh] at this
                exact ⟨this.1, this.2.1⟩) (by rw [htail]; rfl),
              jw_of hrd (hsz fo) (hsz fe) (hsz fn) (by rw [hfo]; exact one_K) (by rw [hfe1]; exact isInK_ofK _)
                (by rw [hfn]; exact isInK_ofK _) (fun h0 => absurd (hfo ▸ h0) one_ne_zero) fun _ => ?_⟩
            simp only [htail, Bool.false_eq_true, ↓reduceIte]
            refine ⟨trivial, ⟨⟨_, hcl0, by rw [hcal], rfl⟩, by rw [hcal]; exact hfe1, hfn, hkh⟩, callRets_segW hrd
              (hsz fn) hfn fun k hk => ⟨(hrets1 k hk (hlr ▸ hk)).1, fun κ L hL => ?_⟩, ?_⟩
            · rw [(hrets1 k hk (hlr ▸ hk)).2]
              have := (hS.hKid σ' Ψ kh κ L hL i₀ _ kfp hcl0 hkf).2.2.2.2.1 rfl k (hlr ▸ hk)
              simpa [argBase, hla] using this
            · have := hk tl rfl
              simpa [walk1, outEs, calls, Ev.call?] using this
          · have hv1 : v ∈ args ++ rets := by
              simpa [walk1, pathVals, outEs, retVals, pathSels, sels1, Ev.uses] using hv
            rcases List.mem_append.mp hv1 with hv1 | hv1
            · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv1
              exact (ha k (hla ▸ hk) hk).1.mono l03
            · exact g3 v hv1
        · cases hc
      · cases hc
    · cases hc
  · cases hc

end

end
end LeanVM.Compiler.CheckC
