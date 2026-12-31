/-
  LeanVM.Compiler.Check.Complete.Frame.Stmts

  An accepted return and an accepted call have their words.
-/

module

public import LeanVM.Compiler.Check.Complete.Frame.Walk

/-!
# Returns and calls

`Walks.ret`, `Walks.halt`, `Walks.call`: from what the walk checks of the placed statement.
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Compiler.Kernel LeanVM.Parameters LeanVM.Core LeanVM.Semantics LeanVM.Compiler.Complete
open LeanVM.Core.Memory hiding Inst

@[expose] public section

variable {e : Env} {st st1 st2 : CSt} {ps : List PStmt} {rest : List Stmt} {hh : List LHint}

theorem beq_false (a b : ℕ) : Nat.beq a b = false ↔ a ≠ b := by rw [← Bool.not_eq_true, Nat.beq_eq]

theorem one_K : IsInK (1 : E) := (isInK_iff 1).mpr ⟨1, ofK_one.symm⟩

/-- The callee frame of the call at `i₀`. -/
theorem ksAt_one {cl : List Call} {kfs : List ℕ} {kf : ℕ → E × E} {i₀ : ℕ} {c0 : Call} {h : E × E}
    {ks : List (ℕ × ℕ)} (hks : KsAt cl kfs kf i₀ [c0] [h] ks) :
    ∃ kfp ks', ks = (i₀, kfp) :: ks' ∧ kfs[i₀]? = some kfp ∧ kf i₀ = h := by
  obtain ⟨-, hks⟩ := hks
  obtain ⟨⟨kfp, hks0, hkf⟩, -, hkh⟩ := hks 0 (by simp)
  simp only [Nat.add_zero, List.getD_cons_zero] at hks0 hkf hkh
  cases ks with
  | nil => simp at hks0
  | cons p ks' =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hks0
    exact ⟨kfp, ks', by rw [hks0], hkf, hkh⟩

theorem ret_vals {σ : Val} {vs : List V} : ∀ v ∈ pathVals σ [.ret vs] (walk1 σ (.ret vs)), v ∈ vs := fun v hv => by
  simpa [walk1, pathVals, outEs, retVals, pathSels, sels1] using hv

/-- **A return.** -/
theorem Walks.ret {vs : List V} {one : ℕ} (hm : e.id ≠ 1) (h1 : isOne e st one = true)
    (hr : atRun e st vs (Nat.add 3 e.nargs) = true) : Walks e [.ret vs] st (.ret hh one :: ps) .ret rest := by
  refine Walks.single fun {κ₀ Γ Ag cl ctx I} hS {Φ} tl i₀ pos hi _ hp => ?_
  have hE := hS.toEnvOK
  have ha := atRun_ok hE hi hr
  have ho := isOne_ok hi h1
  have hmf : ctx.isMain = false := by rw [hS.hmain]; simpa using hm
  refine ⟨[.ret hh one], ps, Φ, rfl, Le.refl _, ?_, fun v hv => ?_, fun _ h => (nomatch h), ?_, hi.bd⟩
  · refine blkW_ops_ctl (ops := []) hS.hok rfl (fun _ h => nomatch h)
      fun hp Ψ hΨ σ' hσ kh cs pos ks next kj kret khalt hX hk => ?_
    have hkr : kret := by simpa [hmf] using hk
    have hfo := hi.fwd ho hΨ σ' kh
    have h2 := hE.two
    dsimp only [wLc, wS]
    exact jw_of (hS.rds Ψ σ' kh) (hi.dom _ _ ho).2.2.1 (by omega) (by omega) (by rw [hfo]; exact one_K)
      (by simpa [fwd] using (hp.1 hmf).1) (by simpa [fwd] using (hp.1 hmf).2)
      (fun h0 => by rw [hfo] at h0; exact one_ne_zero h0) fun _ => hkr
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (ret_vals v hv)
    exact Good.of_cell (ha k hk).1 (ha k hk).2
  · intro es vs1 he _ k hk
    cases he
    exact (ha k hk).1

/-- **The return of `main`**, to the end of the program. -/
theorem Walks.halt {vs : List V} {one dest : ℕ} (hm : e.id = 1) (h1 : isOne e st one = true)
    (hf : fr e st dest = true) (hr : allKnown st vs = true) :
    Walks e [.ret vs] st (.halt hh one dest :: ps) .ret rest := by
  refine Walks.single fun {κ₀ Γ Ag cl ctx I} hS {Φ} tl i₀ pos hi _ hp => ?_
  have hE := hS.toEnvOK
  have hmt : ctx.isMain = true := by rw [hS.hmain]; simpa using hm
  obtain ⟨Φ1, l1, i1, hd⟩ := hi.wr hE hf (I.kw .endSentinel)
  have ho := l1 _ _ (isOne_ok hi h1)
  refine ⟨[.halt hh one dest], ps, Φ1, rfl, l1, ?_, fun v hv => (allKnown_ok hi hr v (ret_vals v hv)).mono l1,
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

/-- What `siteN` gives: the callee's frame pointer and entry in their cells, and its return target in the cells `sfp` and
`back`, this frame's header for a tail call, else the frame's own pointer and the return address `bk`. -/
theorem siteN_ok {I : Inst} {Φ : PF} (hE : EnvOK e I) (h : Inv e I st Φ) {s : CallSite} (hc : siteN e st s = some st1)
    (kfp bk : ℕ) : ∃ Φ1, Le Φ Φ1 ∧ Inv e I st1 Φ1 ∧ Φ1 s.nfp = some (ofK (addressOfIndex kfp)) ∧
      Φ1 s.entry = some (I.kw (.entry s.callee)) ∧
      if s.tail then s.sfp = 1 ∧ s.back = 0 else Φ1 s.sfp = some I.fpw ∧ Φ1 s.back = some (I.kw (.local bk)) := by
  unfold siteN at hc
  cases ht : s.tail
  · rw [ht] at hc
    obtain ⟨hsf, hn⟩ := ife_some
      (show ife (isSelfFp e st s.sfp) (news e [s.nfp, s.entry, s.back] st) none = some st1 from hc)
    obtain ⟨Φ2, l, i2, e2⟩ := news_ok hE [ofK (addressOfIndex kfp), I.kw (.entry s.callee), I.kw (.local bk)] rfl h hn
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e2
    exact ⟨Φ2, l, i2, e2.1, e2.2.1, (ite_eq_right Bool.false_ne_true).mpr ⟨l _ _ (isSelfFp_ok hE h hsf), e2.2.2⟩⟩
  · rw [ht] at hc
    obtain ⟨hsb, hn⟩ := ife_some
      (show ife (band (Nat.beq s.sfp 1) (Nat.beq s.back 0)) (news e [s.nfp, s.entry] st) none = some st1 from hc)
    obtain ⟨Φ2, l, i2, e2⟩ := news_ok hE [ofK (addressOfIndex kfp), I.kw (.entry s.callee)] rfl h hn
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e2
    simp only [band_iff, Nat.beq_eq] at hsb
    exact ⟨Φ2, l, i2, e2.1, e2.2, (ite_eq_left rfl).mpr hsb⟩

/-- **The return target a call gives its callee** is the words of the cells `back` and `sfp`: this frame's header for a
tail call, else the return address `bk` and this frame's pointer. -/
theorem site_ret {I : Inst} {Φ : PF} (hE : EnvOK e I) (h : Inv e I st Φ) {s : CallSite} {bk : ℕ}
    (hb : if s.tail then s.sfp = 1 ∧ s.back = 0 else Φ s.sfp = some I.fpw ∧ Φ s.back = some (I.kw (.local bk)))
    {Ψ : ℕ → E} (hΨ : Ext Φ Ψ) (σ' : Val) (kh : ℕ → E × E) : s.sfp < I.size ∧ s.back < I.size ∧
      (Complete.fwd I.hdr ⟨patchT I Ψ σ', kh⟩ s.back, Complete.fwd I.hdr ⟨patchT I Ψ σ', kh⟩ s.sfp) =
        if s.tail then I.hdr else (I.kw (.local bk), I.fpw) := by
  cases ht : s.tail <;> rw [ht] at hb
  · obtain ⟨hs, hbk⟩ := (ite_eq_right Bool.false_ne_true).mp hb
    exact ⟨(h.dom _ _ hs).2.2.1, (h.dom _ _ hbk).2.2.1, by rw [h.fwd hs hΨ, h.fwd hbk hΨ]; rfl⟩
  · obtain ⟨hs, hbk⟩ := (ite_eq_left rfl).mp hb
    rw [hs, hbk]
    exact ⟨hE.two, Nat.zero_lt_of_lt hE.two, by simp [Complete.fwd]⟩

/-- **A call.** -/
theorem Walks.call {f : FnId} {args rets : List V} {c : CallSite} (hself : c.callee ≠ e.id) (hcal : c.callee = f)
    (htail : c.tail = false) (hone : isOne e st c.oc = true)
    (hargs : atCells e st args c.args = true) (hn : siteN e st c = some st1)
    (hrets : puts e rest rets c.rets st1 = some st2) :
    Walks e [.call f args rets] st (.call hh c :: ps) (.fall st2 ps) rest := by
  subst hcal
  refine Walks.single fun {κ₀ Γ Ag cl ctx I} hS {Φ} tl i₀ pos hi ht hp => ?_
  have hE := hS.toEnvOK
  have hbk : I.kw (.local (pos + c.args.length + 6)) = Γ.tgt (pos + c.args.length + 6) :=
    hS.kwLocal hp (by simp only [stmtSize, htail, Bool.false_eq_true, ↓reduceIte]; omega)
  obtain ⟨Φ2, l2, i2, e2n, e2e, e2b⟩ := siteN_ok hE hi hn (I.kf.getD i₀ 0) (pos + c.args.length + 6)
  obtain ⟨e2s, e2b⟩ := (ite_eq_right (Bool.ne_true_of_eq_false htail)).mp e2b
  obtain ⟨Φ3, l3, i3, g3, hr⟩ := puts_ok hS.toInstOK (ht _ rfl) i2 hrets
  have l03 := l2.trans l3
  obtain ⟨ha, ga⟩ := atCells_ok hE hi hargs
  obtain ⟨hla, ha⟩ := words_get ha
  obtain ⟨hlr, hr⟩ := words_get hr
  have fn := l3 _ _ e2n
  have fe := l3 _ _ e2e
  have fs := l3 _ _ e2s
  have fb := l3 _ _ e2b
  have fo := l03 _ _ (isOne_ok hi hone)
  have hu : ∀ v ∈ args ++ rets, v ∉ I.tmps := fun v hv => hp.uses v (by
    simpa [Stmt.usesList, Stmt.uses] using hv)
  refine ⟨[.call hh c], ps, Φ3, rfl, l03, ?_, fun v hv => ?_, fun es he => ⟨st2, rfl, i3⟩,
    fun _ _ h => (nomatch h), i3.bd⟩
  · have hcl0 : cl[i₀]? = some ⟨c.callee, args, rets, true⟩ := by
      have := hp.cl 0 (by simp [walk1, outEs, calls, Ev.call?])
      simpa [walk1, outEs, calls, Ev.call?] using this
    refine blkW_ops_ctl' (ops := []) hS.hok
      [(Γ.tgt (pos + (callPre pos c).length + 1), ofK (addressOfIndex I.fp))]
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
    simp only [walk1, outEs, calls, Ev.call?, List.filterMap_cons, List.filterMap_nil] at hks
    obtain ⟨kfp, ks', rfl, hkf, hkh⟩ := ksAt_one hks
    have hcs' : ctrlSplit cs = some (.call c.callee args rets, tl) := by rw [hcs]; rfl
    have hrd := hS.rds Ψ σ' kh
    have hkfp : I.kf.getD i₀ 0 = kfp := by simp [List.getD_eq_getElem?_getD, hkf]
    have hfo := i3.fwd fo hΨ σ' kh
    have hfe := i3.fwd fe hΨ σ' kh
    have hfn := i3.fwd fn hΨ σ' kh
    rw [hkfp] at hfn
    have hfe1 := hfe.trans ((hS.hkw _).trans (hS.hent c.callee))
    have hsz : ∀ {n w}, Φ3 n = some w → n < I.size := fun hn => (i3.dom _ _ hn).2.2.1
    have hkid := fun κ L hL => hS.hKid σ' Ψ kh κ L hL i₀ _ kfp hcl0 hkf
    have hargs1 : ∀ k (hk : k < c.args.length) (hk1 : k < args.length), c.args[k] < I.size ∧
        Complete.fwd I.hdr ⟨patchT I Ψ σ', kh⟩ c.args[k] = σ' args[k] := fun k hk hk1 =>
      have hg := l03 _ _ (ha k hk hk1)
      ⟨hsz hg, (i3.fwd hg hΨ σ' kh).trans (hσ _ (hu _ (List.mem_append_left _ (List.getElem_mem _)))).symm⟩
    have hrets1 : ∀ k (hk : k < c.rets.length) (hk1 : k < rets.length), c.rets[k] < I.size ∧
        Complete.fwd I.hdr ⟨patchT I Ψ σ', kh⟩ c.rets[k] = σ' rets[k] := fun k hk hk1 =>
      have hg := hr k hk hk1
      ⟨hsz hg, (i3.fwd hg hΨ σ' kh).trans (hσ _ (hu _ (List.mem_append_right _ (List.getElem_mem _)))).symm⟩
    simp only [wLc, wS, hcs']
    refine ⟨fun κ L hL => (hrd κ L hL _ (hsz fn)).trans (congrArg some hfn),
      callPre_segW hrd (hsz fe) (hsz fn) (hsz fs) (hsz fb) (hfe.trans (hS.hkw _))
      (fun _ => (i3.fwd fb hΨ σ' kh).trans (hS.hkw _)) hfn
      (fun k hk => ⟨(hargs1 k hk (hla ▸ hk)).1, fun κ L hL => by
        rw [(hargs1 k hk (hla ▸ hk)).2]
        exact (hkid κ L hL).2.2.2.1 k (hla ▸ hk)⟩)
      (fun κ L hL => by rw [hfn]; exact (hkid κ L hL).2.2.1)
      (fun κ L hL => by
        have := hkid κ L hL
        rw [hkh] at this
        rw [i3.fwd fb hΨ σ' kh, i3.fwd fs hΨ σ' kh, hbk, ← callPre_ret htail]
        exact ⟨this.1, this.2.1⟩),
      jw_of hrd (hsz fo) (hsz fe) (hsz fn) (by rw [hfo]; exact one_K) (by rw [hfe1]; exact isInK_ofK _)
        (by rw [hfn]; exact isInK_ofK _) (fun h0 => absurd (hfo ▸ h0) one_ne_zero) fun _ => ?_⟩
    simp only [htail, Bool.false_eq_true, ↓reduceIte]
    refine ⟨trivial, ⟨⟨_, hcl0, rfl, rfl⟩, hfe1, hfn, hkh⟩, callRets_segW hrd
      (hsz fn) hfn fun k hk => ⟨(hrets1 k hk (hlr ▸ hk)).1, fun κ L hL => ?_⟩, ?_⟩
    · rw [(hrets1 k hk (hlr ▸ hk)).2]
      have := (hkid κ L hL).2.2.2.2.1 rfl k (hlr ▸ hk)
      simpa [argBase, hla] using this
    · have := hk tl rfl
      simpa [walk1, outEs, calls, Ev.call?] using this
  · have hv1 : v ∈ args ++ rets := by
      simpa [walk1, pathVals, outEs, retVals, pathSels, sels1, Ev.uses] using hv
    exact (List.mem_append.mp hv1).elim (fun h => (ga v h).mono l03) (g3 v)

end
end LeanVM.Compiler.CheckC
