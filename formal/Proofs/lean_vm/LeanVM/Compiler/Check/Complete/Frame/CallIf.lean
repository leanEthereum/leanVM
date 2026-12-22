/-
  LeanVM.Compiler.Check.Complete.Frame.CallIf

  The check of a conditional call that comes back is right.
-/

module

public import LeanVM.Compiler.Check.Complete.Frame.Branch

/-!
# A conditional call that comes back

`callIf_spec`: `callIfC` is right. `callIf_words` has the words of a placed `callIf`, tail call or not, entered or
skipped: the callee's frame is there either way, with its header, arguments and own pointer (`AgKids`).
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Parameters LeanVM.Core LeanVM.Semantics LeanVM.Compiler.Complete
open LeanVM.Core.Memory hiding Inst

@[expose] public section

/-- The events of a conditional call. -/
noncomputable def callIfEs (σ : Val) (c : V) (f : FnId) (args : List V) : List Ev :=
  [.inK c, if σ c = 0 then .skip f args else .call f args []]

theorem walk1_callIf (σ : Val) (c : V) (f : FnId) (args : List V) :
    walk1 σ (.callIf c f args) = .fall (callIfEs σ c f args) := by simp only [walk1, callIfEs]

theorem calls_callIf (σ : Val) (c : V) (f : FnId) (args : List V) :
    calls (callIfEs σ c f args) = [⟨f, args, [], decide (σ c ≠ 0)⟩] := by
  by_cases h : σ c = 0 <;> simp [callIfEs, calls, Ev.call?, h, List.filterMap_cons]

theorem pathVals_callIf {σ : Val} {c : V} {f : FnId} {args : List V} :
    ∀ v ∈ pathVals σ [.callIf c f args] (.fall (callIfEs σ c f args)), v ∈ c :: args := fun v hv => by
  by_cases h : σ c = 0 <;>
    simpa [callIfEs, pathVals, outEs, retVals, pathSels, sels1, walk1, Memory.Ev.uses, h] using hv

variable {κ₀ : ℕ} {Γ : Site κ₀} {Ag : Val → (ℕ → E) → (ℕ → E × E) → (κ : ℕ) → MemoryImage κ → Prop} {cl : List Call}
  {ctx : Compiler.Ctx} {e : Env} {I : Inst} {st : CSt} {Φ : PF}

/-- What `siteC` gives. -/
theorem siteC_ok (hE : EnvOK e I) (h : Inv I st Φ) {c : V} {f : FnId} {args : List V} {s : CallSite}
    (hc : siteC e st c f args s = true) (kfp : ℕ) : ∃ Φ1, Le Φ Φ1 ∧ Inv I ((st.wr s.nfp).wr s.entry) Φ1 ∧
      s.callee = f ∧ s.rets = [] ∧ (s.loop.isSome = true → e.reg f = true) ∧
      Φ1 s.nfp = some (ofK (addressOfIndex kfp)) ∧ Φ1 s.entry = some (I.kw (.entry f)) ∧ Φ1 s.oc = some (I.σ c) ∧
      s.args.length = args.length ∧
      (∀ k (hk : k < s.args.length) (hk1 : k < args.length), Φ1 s.args[k] = some (I.σ args[k])) ∧
      ∀ v ∈ c :: args, Good I Φ1 v := by
  unfold siteC at hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Nat.beq_eq] at hc
  obtain ⟨hcal, hloop, hr, hf1, hf2, hoc, ha⟩ := hc
  obtain ⟨Φ1, l1, i1, e1⟩ := h.wr hE hf1 (ofK (addressOfIndex kfp))
  obtain ⟨Φ2, l2, i2, e2⟩ := i1.wr hE hf2 (I.kw (.entry f))
  have l := l1.trans l2
  obtain ⟨hla, ha⟩ := atCells_ok hE h args _ ha
  have hc0 := atCell_ok hE h hoc
  refine ⟨Φ2, l, i2, hcal, ?_, (fun h1 => hloop.resolve_left (fun h2 => by rw [h2] at h1; cases h1)), l2 _ _ e1, e2,
    l _ _ hc0.2, hla, fun k hk hk1 => l _ _ (ha k hk hk1).2, fun v hv => ?_⟩
  · cases hs : s.rets with
    | nil => rfl
    | cons _ _ => rw [hs] at hr; cases hr
  · rcases List.mem_cons.mp hv with rfl | hv
    · exact hc0.1.mono l
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
      exact (ha k (hla ▸ hk) hk).1.mono l

/-- The callee frame of the call at `i₀`. -/
theorem ksAt_one {kf : ℕ → E × E} {i₀ : ℕ} {c0 : Call} {hh : E × E} {ks : List (ℕ × ℕ)}
    (hks : KsAt cl I.kf kf i₀ [c0] [hh] ks) :
    ∃ kfp ks', ks = (i₀, kfp) :: ks' ∧ I.kf[i₀]? = some kfp ∧ kf i₀ = hh := by
  obtain ⟨-, hks⟩ := hks
  obtain ⟨⟨kfp, hks0, hkf⟩, -, hkh⟩ := hks 0 (by simp)
  simp only [Nat.add_zero, List.getD_cons_zero] at hks0 hkf hkh
  cases ks with
  | nil => simp at hks0
  | cons p ks' =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hks0
    exact ⟨kfp, ks', by rw [hks0], hkf, hkh⟩

/-- **The words of a conditional call**, tail call or not. -/
theorem callIf_words (hS : SiteOK Γ Ag cl ctx e I) (hi : Inv I st Φ) {c : V} {f : FnId} {args : List V}
    {h : List LHint} {s : CallSite} {hh : E × E} {i₀ pos : ℕ} {tl : List Stmt}
    (hcal : s.callee = f) (hrets : s.rets = []) (hloop : s.loop.isSome = true → e.reg f = true)
    (hu : ∀ v ∈ c :: args, v ∉ I.tmps) (hcK : IsInK (I.σ c))
    (hcl : cl[i₀]? = some ⟨f, args, [], decide (I.σ c ≠ 0)⟩)
    (fn : Φ s.nfp = some (ofK (addressOfIndex (I.kf.getD i₀ 0)))) (fe : Φ s.entry = some (I.kw (.entry f)))
    (fc : Φ s.oc = some (I.σ c)) (hla : s.args.length = args.length)
    (ha : ∀ k (hk : k < s.args.length) (hk1 : k < args.length), Φ s.args[k] = some (I.σ args[k]))
    (hhh : hh = if s.tail then I.hdr else (Γ.tgt (pos + (callPre s).length + 1), ofK (addressOfIndex I.fp)))
    {Ψ : ℕ → E} (hΨ : Ext Φ Ψ) {σ' : Val} (hσ : I.Same σ') {kh : ℕ → E × E} {cs : List Stmt} {ks : List (ℕ × ℕ)}
    {next : List Stmt → List (ℕ × ℕ) → Prop} {kj : List (ℕ × ℕ) → E → E → Prop} {kret khalt : Prop}
    (hcs : ctrlSplit cs = some (.callIf c f args, tl))
    (hks : KsAt cl I.kf kh i₀ [⟨f, args, [], decide (I.σ c ≠ 0)⟩] [hh] ks) (hnext : next tl (ks.drop 1))
    (hkr : s.tail = true → kret) :
    wLc Γ I.fp σ' I.hdr ⟨patchT I Ψ σ', kh⟩ (Ag σ' Ψ kh) cl [.call h s] cs pos ks next kj kret khalt := by
  have hE := hS.toEnvOK
  obtain ⟨kfp, ks', rfl, hkf, hkh⟩ := ksAt_one hks
  have hnext1 : next tl ks' := hnext
  have hrd := hS.rds Ψ σ' kh
  have hkfp : I.kf.getD i₀ 0 = kfp := by simp [List.getD_eq_getElem?_getD, hkf]
  have hσc : σ' c = I.σ c := hσ c (hu c List.mem_cons_self)
  have hfc := hi.fwd fc hΨ σ' kh
  have hfe := hi.fwd fe hΨ σ' kh
  have hfn := hi.fwd fn hΨ σ' kh
  rw [hkfp] at hfn
  have hfe1 := hfe.trans ((hS.hkw _).trans (hS.hent f))
  have hsz : ∀ {n w}, Φ n = some w → n < I.size := fun hn => (hi.dom _ _ hn).2.2.1
  have hargs1 : ∀ k (hk : k < s.args.length) (hk1 : k < args.length), s.args[k] < I.size ∧
      fwd I.hdr ⟨patchT I Ψ σ', kh⟩ s.args[k] = σ' args[k] := fun k hk hk1 =>
    ⟨hsz (ha k hk hk1), (hi.fwd (ha k hk hk1) hΨ σ' kh).trans
      (hσ _ (hu _ (List.mem_cons_of_mem _ (List.getElem_mem _)))).symm⟩
  have hent1 : fwd I.hdr ⟨patchT I Ψ σ', kh⟩ s.entry = kwOf Γ (.entry s.callee) := by
    rw [hcal]; exact hfe.trans (hS.hkw _)
  have hrs : SegW Γ I.fp (Ag σ' Ψ kh) (callRets s.nfp s.args.length s.rets) (pos + (callPre s).length + 1) := by
    rw [hrets]
    exact callRets_segW hrd (hsz fn) hfn fun k hk => absurd hk (Nat.not_lt_zero _)
  simp only [wLc, wS, hcs]
  refine ⟨fun κ L hL => (hrd κ L hL _ (hsz fn)).trans (congrArg some hfn),
    callPre_segW (kh := hh) hrd hE.two (hsz fe) (hsz fn) hent1 hfn
    (fun k hk => ⟨(hargs1 k hk (hla ▸ hk)).1, fun κ L hL => by
      rw [(hargs1 k hk (hla ▸ hk)).2]
      exact (hS.hKid σ' Ψ kh κ L hL i₀ _ kfp hcl hkf).2.2.1 k (hla ▸ hk)⟩)
    (fun hl κ L hL => by
      rw [hfn]
      have := (hS.hKid σ' Ψ kh κ L hL i₀ _ kfp hcl hkf).2.2.2.1 (hS.hreg f (hloop hl))
      simpa [hla, argBase] using this)
    (fun κ L hL => by
      have := hS.hKid σ' Ψ kh κ L hL i₀ _ kfp hcl hkf
      rw [hkh] at this
      exact ⟨this.1, this.2.1⟩) (by rw [hhh]; simp [fwd]),
    jw_of hrd (hsz fc) (hsz fe) (hsz fn) (by rw [hfc]; exact hcK) (by rw [hfe1]; exact isInK_ofK _)
      (by rw [hfn]; exact isInK_ofK _)
      (fun h0 => ⟨fun ht => ht (by rw [hσc, ← hfc]; exact h0), hrs, hnext1⟩) fun h0 => ?_⟩
  have hc0 : I.σ c ≠ 0 := fun h => h0 (hfc.trans h)
  have hcw : ∃ c0, cl[i₀]? = some c0 ∧ c0.f = s.callee ∧ c0.taken = true := ⟨_, hcl, hcal.symm, by simp [hc0]⟩
  refine ⟨show σ' c ≠ 0 by rw [hσc]; exact hc0, ?_⟩
  cases ht : s.tail with
  | true =>
    simp only [ht, ↓reduceIte] at hhh ⊢
    exact ⟨⟨hcw, by rw [hcal]; exact hfe1, hfn, hkh.trans hhh⟩, hkr ht⟩
  | false =>
    simp only [ht, Bool.false_eq_true, ↓reduceIte] at hhh ⊢
    exact ⟨⟨hcw, by rw [hcal]; exact hfe1, hfn, hkh.trans hhh⟩, hrs, hnext1⟩

/-- What a path that passes a conditional call asks of it. -/
theorem Pre.callIf (hS : SiteOK Γ Ag cl ctx e I) {ps : List PStmt} {c : V} {f : FnId} {args : List V} {rest : List Stmt}
    {o : Out} {es : List Ev} {i₀ pos : ℕ} (hp : Pre Γ Ag cl I ps (.callIf c f args :: rest) o i₀ pos)
    (ho : outEs o = callIfEs I.σ c f args ++ es) :
    (∀ v ∈ c :: args, v ∉ I.tmps) ∧ IsInK (I.σ c) ∧ cl[i₀]? = some ⟨f, args, [], decide (I.σ c ≠ 0)⟩ := by
  refine ⟨fun v hv => hp.uses v (List.mem_append_left _ (by simpa [Stmt.uses] using hv)),
    inK_of hS (hp.es _ (by rw [ho]; simp [callIfEs])), ?_⟩
  have h1 : calls (outEs o) = ⟨f, args, [], decide (I.σ c ≠ 0)⟩ :: calls es := by
    rw [ho, calls_append', calls_callIf]; rfl
  have := hp.cl 0 (by rw [h1]; simp)
  rw [h1] at this
  exact this

/-- **A conditional call into another function.** -/
theorem callIf_spec (c : V) (f : FnId) (args : List V) : StmtSpec (callIfC c f args) (.callIf c f args) := by
  intro κ₀ Γ Ag cl ctx e I hS st ps r Φ tl i₀ pos hc hi hp
  have hE := hS.toEnvOK
  rw [walk1_callIf] at hp ⊢
  obtain ⟨hu, hcK, hcl⟩ := hp.callIf hS (es := []) (by simp [outEs])
  unfold callIfC at hc
  split at hc
  · next h s ps1 =>
    rw [Bool.cond_eq_ite] at hc
    split at hc
    · next hb =>
      cases hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_false] at hb
      obtain ⟨htail, hself, hsite⟩ := hb
      obtain ⟨Φ1, l1, i1, hcal, hrets, hloop, fn, fe, fc, hla, ha, hg⟩ := siteC_ok hE hi hsite (I.kf.getD i₀ 0)
      refine ⟨[.call h s], ps1, Φ1, rfl, l1, ?_, fun v hv => hg v (pathVals_callIf v hv), fun _ _ => ⟨_, rfl, i1⟩,
        fun _ _ h => (nomatch h), i1.bd⟩
      refine blkW_ops_ctl' (ops := []) hS.hok [(Γ.tgt (pos + (callPre s).length + 1), ofK (addressOfIndex I.fp))]
        (by simp [outEs, calls_callIf])
        ⟨fun _ h hm => by
          simp only [List.mem_singleton] at hm
          subst hm
          exact ⟨isInK_ofK _, isInK_ofK _⟩,
        fun j hj c hc hf => by
          obtain rfl : j = 0 := by simp at hj; omega
          simp only [outEs, calls_callIf, List.getElem?_cons_zero, Option.some.injEq] at hc
          subst hc
          exact absurd (hf.trans hS.hid) hself⟩
        (fun _ h => nomatch h)
        fun Ψ hΨ σ' hσ kh cs ks next kj kret khalt _ hcs hks hk => ?_
      simp only [outEs, calls_callIf] at hks
      have hk1 := hk tl rfl
      rw [calls_callIf] at hk1
      exact callIf_words hS i1 hcal hrets hloop hu hcK hcl fn fe fc hla ha (by rw [htail]; rfl) hΨ hσ (by rw [hcs]; rfl)
        hks hk1 fun h => by rw [htail] at h; cases h
    · cases hc
  · cases hc

end
end LeanVM.Compiler.CheckC
