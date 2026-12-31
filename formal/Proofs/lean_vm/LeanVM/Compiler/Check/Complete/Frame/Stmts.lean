/-
  LeanVM.Compiler.Check.Complete.Frame.Stmts

  An accepted return and an accepted call have their words.
-/

module

public import LeanVM.Compiler.Check.Complete.Frame.Walk

/-!
# Returns and calls

`Walks.ret`, `Walks.halt`, `Walks.call`: from what the walk checks of the placed statement. A call, a conditional call
and a fused `match` of calls share the stores of the callee's frame (`stores_segW`), the reads of the returned words
(`rets_segW`) and the callee's header (`hsOk_back`).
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
    (hr : allKnown st vs = true) : Walks e [.ret vs] st (.ret hh one :: ps) .ret rest := by
  refine Walks.single fun {κ₀ Γ Ag cl ctx I} hS {Φ} tl i₀ pos hi _ hp => ?_
  have hE := hS.toEnvOK
  have ho := isOne_ok hi h1
  have hmf : ctx.isMain = false := by rw [hS.hmain]; simpa using hm
  refine ⟨[.ret hh one], ps, Φ, rfl, Le.refl _, ?_, fun v hv => allKnown_ok hi hr v (ret_vals v hv),
    fun _ h => (nomatch h), hi.bd⟩
  refine blkW_ops_ctl (ops := []) hS.hok rfl (fun _ h => nomatch h)
    fun hp Ψ hΨ σ' hσ kh cs pos ks next kj kret khalt hX hk => ?_
  have hkr : kret := by simpa [hmf] using hk
  have hfo := hi.fwd ho hΨ σ' kh
  have h2 := hE.two
  dsimp only [wLc, wS]
  exact jw_of (hS.rds Ψ σ' kh) (hi.dom _ _ ho).2.2.1 (by omega) (by omega) (by rw [hfo]; exact one_K)
    (by simpa [fwd] using (hp.1 hmf).1) (by simpa [fwd] using (hp.1 hmf).2)
    (fun h0 => by rw [hfo] at h0; exact one_ne_zero h0) fun _ => hkr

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
    fun _ h => (nomatch h), i1.bd⟩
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

/-- What `siteN` gives: the callee's frame pointer, its entry and the return address `bk` in their cells, and the
frame's own frame pointer in the cell `selfFp`. -/
theorem siteN_ok {I : Inst} {Φ : PF} (hE : EnvOK e I) (h : Inv e I st Φ) {s : CallSite} (hc : siteN e st s = some st1)
    (kfp bk : ℕ) : ∃ Φ1, Le Φ Φ1 ∧ Inv e I st1 Φ1 ∧ Φ1 s.nfp = some (ofK (addressOfIndex kfp)) ∧
      Φ1 s.entry = some (I.kw (.entry s.callee)) ∧ Φ1 s.back = some (I.kw (.local bk)) ∧
      Φ1 selfFp = some I.fpw := by
  unfold siteN at hc
  obtain ⟨hsf, hn⟩ := ife_some hc
  obtain ⟨Φ2, l, i2, e2⟩ := news_ok hE [ofK (addressOfIndex kfp), I.kw (.entry s.callee), I.kw (.local bk)] rfl h hn
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at e2
  exact ⟨Φ2, l, i2, e2.1, e2.2.1, e2.2.2, l _ _ (isSelfFp_ok hE h hsf)⟩

section

variable {κ₀ : ℕ} {Γ : Site κ₀} {Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop} {cl : List Call}
  {ctx : Compiler.Ctx} {I : Inst} {Φ : PF}

/-- **A callee's frame stored** (`callStores`), for the call `i₀` of the path, whose callee's frame is at `kfp`: the
arguments from the cells `las`, the callee's own frame pointer from the cell `nfp`, and its header `kh i₀`, the return
address `bk` from the cell `back` and this frame's own frame pointer from the cell `selfFp`. -/
theorem stores_segW (hS : SiteOK Γ Ag cl ctx e I) (hi : Inv e I st Φ) {nfp back kfp bk i₀ : ℕ} {las : List ℕ}
    {f : FnId} {args rets : List V} {tk : Bool} (hcl : cl[i₀]? = some ⟨f, args, rets, tk⟩)
    (hkf : I.kf[i₀]? = some kfp) (fn : Φ nfp = some (ofK (addressOfIndex kfp)))
    (fb : Φ back = some (I.kw (.local bk))) (fs : Φ selfFp = some I.fpw) (hbk : I.kw (.local bk) = Γ.tgt bk)
    (hla : las.length = args.length)
    (ha : ∀ k (hk : k < las.length) (hk1 : k < args.length), Φ las[k] = some (I.σ args[k]))
    (hu : ∀ v ∈ args, v ∉ I.tmps) {Ψ : ℕ → E} (hΨ : Ext Φ Ψ) {σ' : Val} (hσ : I.Same σ') {kh : ℕ → E × E}
    (hkh : kh i₀ = (Γ.tgt bk, ofK (addressOfIndex I.fp))) :
    SegW Γ I.fp (Ag σ' Ψ kh) (callStores nfp back las) := by
  have hkid := fun κ L hL => hS.hKid σ' Ψ kh κ L hL i₀ _ kfp hcl hkf
  have hsz : ∀ {n w}, Φ n = some w → n < I.size := fun hn => (hi.dom _ _ hn).2.2.1
  have hfn := hi.fwd fn hΨ σ' kh
  refine callStores_segW (hS.rds Ψ σ' kh) (hsz fn) (hsz fb) (hsz fs) hfn
    (fun k hk => ⟨hsz (ha k hk (hla ▸ hk)), fun κ L hL => ?_⟩)
    (fun κ L hL => by rw [hfn]; exact (hkid κ L hL).2.2.1) fun κ L hL => ?_
  · rw [(hi.fwd (ha k hk (hla ▸ hk)) hΨ σ' kh).trans (hσ _ (hu _ (List.getElem_mem _))).symm]
    exact (hkid κ L hL).2.2.2.1 k (hla ▸ hk)
  · have := hkid κ L hL
    rw [hkh] at this
    rw [hi.fwd fb hΨ σ' kh, hi.fwd fs hΨ σ' kh, hbk]
    exact ⟨this.1, this.2.1⟩

/-- **The returned words read back** (`callRets`) from the callee's frame of the call `i₀` of the path, entered, into
the cells `lrs`. -/
theorem rets_segW (hS : SiteOK Γ Ag cl ctx e I) (hi : Inv e I st Φ) {nfp kfp i₀ : ℕ} {las lrs : List ℕ} {f : FnId}
    {args rets : List V} (hcl : cl[i₀]? = some ⟨f, args, rets, true⟩) (hkf : I.kf[i₀]? = some kfp)
    (fn : Φ nfp = some (ofK (addressOfIndex kfp))) (hla : las.length = args.length) (hlr : lrs.length = rets.length)
    (hr : ∀ k (hk : k < lrs.length) (hk1 : k < rets.length), Φ lrs[k] = some (I.σ rets[k]))
    (hu : ∀ v ∈ rets, v ∉ I.tmps) {Ψ : ℕ → E} (hΨ : Ext Φ Ψ) {σ' : Val} (hσ : I.Same σ') (kh : ℕ → E × E) :
    SegW Γ I.fp (Ag σ' Ψ kh) (callRets nfp las.length lrs) := by
  have hsz : ∀ {n w}, Φ n = some w → n < I.size := fun hn => (hi.dom _ _ hn).2.2.1
  refine callRets_segW (hS.rds Ψ σ' kh) (hsz fn) (hi.fwd fn hΨ σ' kh)
    fun k hk => ⟨hsz (hr k hk (hlr ▸ hk)), fun κ L hL => ?_⟩
  rw [(hi.fwd (hr k hk (hlr ▸ hk)) hΨ σ' kh).trans (hσ _ (hu _ (List.getElem_mem _))).symm]
  have := (hS.hKid σ' Ψ kh κ L hL i₀ _ kfp hcl hkf).2.2.2.2.1 rfl k (hlr ▸ hk)
  simpa [hla] using this

/-- **The header a call that comes back gives its callee**, another function: the return address `bk` and this frame's
own frame pointer. -/
theorem hsOk_back (Γ : Site κ₀) (bk : ℕ) {bc : List Call} {c0 : Call} (hbc : bc = [c0]) (hne : c0.f ≠ ctx.id) :
    HsOk I ctx bc [(Γ.tgt bk, ofK (addressOfIndex I.fp))] := by
  subst hbc
  refine ⟨fun _ h hm => ?_, fun j hj c hc hf => ?_⟩
  · rw [List.mem_singleton.mp hm]
    exact ⟨isInK_ofK _, isInK_ofK _⟩
  · obtain rfl : j = 0 := by simpa using hj
    cases hc
    exact absurd hf hne

end

/-- **A call.** -/
theorem Walks.call {f : FnId} {args rets : List V} {c : CallSite} (hself : c.callee ≠ e.id) (hcal : c.callee = f)
    (hone : isOne e st c.oc = true) (hargs : atCells e st args c.args = true) (hn : siteN e st c = some st1)
    (hrets : puts e rest rets c.rets st1 = some st2) :
    Walks e [.call f args rets] st (.call hh c :: ps) (.fall st2 ps) rest := by
  subst hcal
  refine Walks.single fun {κ₀ Γ Ag cl ctx I} hS {Φ} tl i₀ pos hi ht hp => ?_
  have hE := hS.toEnvOK
  have hbk : I.kw (.local (pos + c.args.length + 6)) = Γ.tgt (pos + c.args.length + 6) :=
    hS.kwLocal hp (by simp only [stmtSize]; omega)
  obtain ⟨Φ2, l2, i2, e2n, e2e, e2b, e2s⟩ := siteN_ok hE hi hn (I.kf.getD i₀ 0) (pos + c.args.length + 6)
  obtain ⟨Φ3, l3, i3, g3, hr⟩ := puts_ok hS.toInstOK (ht _ rfl) i2 hrets
  have l03 := l2.trans l3
  obtain ⟨ha, ga⟩ := atCells_ok hE hi hargs
  obtain ⟨hla, ha⟩ := words_get ha
  obtain ⟨hlr, hr⟩ := words_get hr
  have fn := l3 _ _ e2n
  have fe := l3 _ _ e2e
  have fo := l03 _ _ (isOne_ok hi hone)
  have hu : ∀ v ∈ args ++ rets, v ∉ I.tmps := fun v hv => hp.uses v (by
    simpa [Stmt.usesList, Stmt.uses] using hv)
  refine ⟨[.call hh c], ps, Φ3, rfl, l03, ?_, fun v hv => ?_, fun es he => ⟨st2, rfl, i3⟩, i3.bd⟩
  · have hcl0 : cl[i₀]? = some ⟨c.callee, args, rets, true⟩ := by
      have := hp.cl 0 (by simp [walk1, outEs, calls, Ev.call?])
      simpa [walk1, outEs, calls, Ev.call?] using this
    refine blkW_ops_ctl' (ops := []) hS.hok _ (by simp [walk1, outEs, calls, Ev.call?])
      (hsOk_back Γ (pos + c.args.length + 6) (c0 := ⟨c.callee, args, rets, true⟩)
        (by simp [walk1, outEs, calls, Ev.call?]) fun hf => hself (hf.trans hS.hid))
      (fun _ h => nomatch h)
      fun Ψ hΨ σ' hσ kh cs ks next kj kret khalt hXo hcs hks hk => ?_
    simp only [walk1, outEs, calls, Ev.call?, List.filterMap_cons, List.filterMap_nil] at hks
    obtain ⟨kfp, ks', rfl, hkf, hkh⟩ := ksAt_one hks
    have hcs' : ctrlSplit cs = some (.call c.callee args rets, tl) := by rw [hcs]; rfl
    have hrd := hS.rds Ψ σ' kh
    rw [show I.kf.getD i₀ 0 = kfp by simp [List.getD_eq_getElem?_getD, hkf]] at fn
    have hfo := i3.fwd fo hΨ σ' kh
    have hfe := i3.fwd fe hΨ σ' kh
    have hfn := i3.fwd fn hΨ σ' kh
    have hfe1 := hfe.trans ((hS.hkw _).trans (hS.hent c.callee))
    have hsz : ∀ {n w}, Φ3 n = some w → n < I.size := fun hn => (i3.dom _ _ hn).2.2.1
    simp only [wLc, wS, hcs']
    refine ⟨fun κ L hL => (hrd κ L hL _ (hsz fn)).trans (congrArg some hfn),
      callPre_segW hrd (hsz fe) (hsz (l3 _ _ e2b)) (hfe.trans (hS.hkw _))
        ((i3.fwd (l3 _ _ e2b) hΨ σ' kh).trans (hS.hkw _))
        (stores_segW hS i3 hcl0 hkf fn (l3 _ _ e2b) (l3 _ _ e2s) hbk hla (fun k hk hk1 => l03 _ _ (ha k hk hk1))
          (fun v hv => hu v (List.mem_append_left _ hv)) hΨ hσ hkh),
      jw_of hrd (hsz fo) (hsz fe) (hsz fn) (by rw [hfo]; exact one_K) (by rw [hfe1]; exact isInK_ofK _)
        (by rw [hfn]; exact isInK_ofK _) (fun h0 => absurd (hfo ▸ h0) one_ne_zero) fun _ => ?_⟩
    refine ⟨trivial, ⟨⟨_, hcl0, rfl, rfl⟩, hfe1, hfn, hkh⟩,
      rets_segW hS i3 hcl0 hkf fn hla hlr hr (fun v hv => hu v (List.mem_append_right _ hv)) hΨ hσ kh, ?_⟩
    have := hk tl rfl
    simpa [walk1, outEs, calls, Ev.call?] using this
  · have hv1 : v ∈ args ++ rets := by
      simpa [walk1, pathVals, outEs, retVals, pathSels, sels1, Ev.uses] using hv
    exact (List.mem_append.mp hv1).elim (fun h => (ga v h).mono l03) (g3 v)

end
end LeanVM.Compiler.CheckC
