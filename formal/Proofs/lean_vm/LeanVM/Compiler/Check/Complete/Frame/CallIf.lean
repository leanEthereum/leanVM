/-
  LeanVM.Compiler.Check.Complete.Frame.CallIf

  The check of a conditional call that comes back is right.
-/

module

public import LeanVM.Compiler.Check.Complete.Frame.Stmts

/-!
# A conditional call that comes back

`Walks.callIf`: a conditional call into another function, placed as a call, entered or skipped. The callee's frame is
there either way, with its header, its own frame pointer and its arguments (`AgKids`).
-/

namespace LeanVM.Compiler.CheckC

open LeanVM.Compiler.Kernel LeanVM.Parameters LeanVM.Core LeanVM.Semantics LeanVM.Compiler.Complete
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
  {ctx : Compiler.Ctx} {e : Env} {I : Inst} {st st1 : CSt} {Φ : PF}

/-- What `siteC` gives, `bk` the return address. -/
theorem siteC_ok (hE : EnvOK e I) (h : Inv e I st Φ) {c : V} {f : FnId} {args : List V} {s : CallSite}
    (hc : siteC e st c f args s = some st1) (kfp bk : ℕ) : ∃ Φ1, Le Φ Φ1 ∧ Inv e I st1 Φ1 ∧
      s.callee = f ∧ s.rets = [] ∧
      Φ1 s.nfp = some (ofK (addressOfIndex kfp)) ∧ Φ1 s.entry = some (I.kw (.entry f)) ∧ Φ1 s.oc = some (I.σ c) ∧
      s.args.length = args.length ∧
      (∀ k (hk : k < s.args.length) (hk1 : k < args.length), Φ1 s.args[k] = some (I.σ args[k])) ∧
      Φ1 s.back = some (I.kw (.local bk)) ∧ Φ1 selfFp = some I.fpw ∧ ∀ v ∈ c :: args, Good I Φ1 v := by
  obtain ⟨hb, hn⟩ := ife_some hc
  simp only [band_iff, Nat.beq_eq] at hb
  obtain ⟨hcal, hr, hoc, ha⟩ := hb
  obtain ⟨Φ2, l, i2, e2n, e2e, e2b, e2s⟩ := siteN_ok hE h hn kfp bk
  obtain ⟨ha, ga⟩ := atCells_ok hE h ha
  obtain ⟨hla, ha⟩ := words_get ha
  obtain ⟨gc, hc0⟩ := atCell_ok hE h hoc
  refine ⟨Φ2, l, i2, hcal, ?_, e2n, hcal ▸ e2e,
    l _ _ hc0, hla, fun k hk hk1 => l _ _ (ha k hk hk1), e2b, e2s,
    List.forall_mem_cons.mpr ⟨gc.mono l, fun v hv => (ga v hv).mono l⟩⟩
  cases hs : s.rets with
  | nil => rfl
  | cons _ _ => rw [hs] at hr; cases hr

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

/-- **A conditional call into another function**, entered or skipped. -/
theorem Walks.callIf {c : V} {f : FnId} {args : List V} {h : List LHint} {s : CallSite} {ps : List PStmt}
    {rest : List Stmt} (hself : f ≠ e.id) (hsite : siteC e st c f args s = some st1) :
    Walks e [.callIf c f args] st (.call h s :: ps) (.fall st1 ps) rest := by
  refine Walks.single fun {κ₀ Γ Ag cl ctx I} hS {Φ} tl i₀ pos hi _ hp => ?_
  rw [walk1_callIf] at hp ⊢
  obtain ⟨hu, hcK, hcl⟩ := hp.callIf hS (es := []) (by simp [outEs])
  obtain ⟨Φ1, l1, i1, hcal, hrets, fn, fe, fc, hla, ha, fb, fs, hg⟩ :=
    siteC_ok hS.toEnvOK hi hsite (I.kf.getD i₀ 0) (pos + s.args.length + 6)
  have hbk : I.kw (.local (pos + s.args.length + 6)) = Γ.tgt (pos + s.args.length + 6) :=
    hS.kwLocal hp (by simp only [stmtSize]; omega)
  refine ⟨[.call h s], ps, Φ1, rfl, l1, ?_, fun v hv => hg v (pathVals_callIf v hv), fun _ _ => ⟨_, rfl, i1⟩, i1.bd⟩
  refine blkW_ops_ctl' (ops := []) hS.hok [(Γ.tgt (pos + s.args.length + 6), ofK (addressOfIndex I.fp))]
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
  have hnext := hk tl rfl
  rw [calls_callIf] at hnext
  obtain ⟨kfp, ks', rfl, hkf, hkh⟩ := ksAt_one hks
  replace hnext : next tl ks' := hnext
  have hcs' : ctrlSplit cs = some (.callIf c f args, tl) := by rw [hcs]; rfl
  have hrd := hS.rds Ψ σ' kh
  rw [show I.kf.getD i₀ 0 = kfp by simp [List.getD_eq_getElem?_getD, hkf]] at fn
  have hσc : σ' c = I.σ c := hσ c (hu c List.mem_cons_self)
  have hfc := i1.fwd fc hΨ σ' kh
  have hfe := i1.fwd fe hΨ σ' kh
  have hfn := i1.fwd fn hΨ σ' kh
  have hfe1 : fwd I.hdr ⟨patchT I Ψ σ', kh⟩ s.entry = ofK (addressOfIndex (Γ.ent s.callee)) := by
    rw [hcal]; exact hfe.trans ((hS.hkw _).trans (hS.hent f))
  have hent : fwd I.hdr ⟨patchT I Ψ σ', kh⟩ s.entry = kwOf Γ (.entry s.callee) := by
    rw [hcal]; exact hfe.trans (hS.hkw _)
  have hsz : ∀ {n w}, Φ1 n = some w → n < I.size := fun hn => (i1.dom _ _ hn).2.2.1
  have hrs : SegW Γ I.fp (Ag σ' Ψ kh) (callRets s.nfp s.args.length s.rets) := by
    rw [hrets]
    exact callRets_segW hrd (hsz fn) hfn fun k hk => absurd hk (Nat.not_lt_zero _)
  simp only [wLc, wS, hcs']
  refine ⟨fun κ L hL => (hrd κ L hL _ (hsz fn)).trans (congrArg some hfn),
    callPre_segW hrd (hsz fe) (hsz fb) hent ((i1.fwd fb hΨ σ' kh).trans (hS.hkw _))
      (stores_segW hS i1 hcl hkf fn fb fs hbk hla ha (fun v hv => hu v (List.mem_cons_of_mem _ hv)) hΨ hσ hkh),
    jw_of hrd (hsz fc) (hsz fe) (hsz fn) (by rw [hfc]; exact hcK) (by rw [hfe1]; exact isInK_ofK _)
      (by rw [hfn]; exact isInK_ofK _)
      (fun h0 => ⟨fun ht => ht (by rw [hσc, ← hfc]; exact h0), hrs, hnext⟩) fun h0 => ?_⟩
  have hc0 : I.σ c ≠ 0 := fun h => h0 (hfc.trans h)
  exact ⟨show σ' c ≠ 0 by rw [hσc]; exact hc0, ⟨⟨_, hcl, hcal.symm, by simp [hc0]⟩, hfe1, hfn, hkh⟩, hrs, hnext⟩

end
end LeanVM.Compiler.CheckC
