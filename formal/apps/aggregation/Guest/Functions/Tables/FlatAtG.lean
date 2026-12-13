/-
  Guest.Functions.Tables.FlatAtG

  Flat bodies with `frameAddr` runs in their frame and callees depending on their frame pointers, placed by a
  tree of a predicate of the memory.
-/

module

public import Guest.Functions.KeccakGkr.FlatGB
public import Guest.Functions.Tables.FlatAtT

/-!
# Flat bodies with frame runs, placed

A flat body keeps a sponge state in a run of its frame (`frameAddr p (r :: rs)`, pointer `g^(fp + cert f r)`), hands
the pointer to its callees or returns it. `completeAt_flatGRT`: such a function complete, placed, within its frame,
its buffers and its callees' bounds (`KidsGBT`, callees depending on the frame pointers before them), by the node at
its valuation. The layouts at the frame pointer `fp` and the callees' `fps`: `Lret` the runs it returns (its
returned layout, of which `Res` holds with the returns), `Lfr` its other runs, both in its frame and the regions of
its path's runs; the valuation is chosen once the callees' returns `outs` are known, each `frameAddr`'s pointer its
run's address, its loads in the caller's words, its runs, its buffers or the callees' returned layouts; the tree
satisfies `Q fp fps rd` at it and its callees' trees `T rd`.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open Common.Parameters

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **A flat function with frame runs, complete, placed, by the node at its valuation**: within `fs f + sizes.sum +
NB` words, its returned runs `Lret` its returned layout. -/
theorem completeAt_flatGRT {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = false) (κ : ℕ) (Lin : Layout) (args : List E)
    {pre : List Stmt} {vs : List V} (hb : fn.body = pre ⧺ [.ret vs])
    (hst : pre.all Stmt.flat = true) (hnl : pre.all noLoadIte = true)
    (sizes : List ℕ) (own : ℕ → List ℕ → List (List E))
    (hown : ∀ fp fps, List.Forall₂ (fun c s => c.length ≤ s) (own fp fps) sizes)
    (Lret Lfr : ℕ → List ℕ → Layout) (hfw : ∀ fp fps, Within (Lret fp fps ++ Lfr fp fps) fp (fs f))
    (hfd : ∀ fp fps, DisjL (Lret fp fps ++ Lfr fp fps))
    (rets : ℕ → List ℕ → List E) (Res : List E → Layout → Prop)
    (hres : ∀ fp fps, Res (rets fp fps) (Lret fp fps))
    (kids : ℕ → List KidG) (Bs : List ℕ) (NB : ℕ) (T : Reader → Tree → Prop)
    (hkc : ∀ fp, KidsGBT fs cert κ T (kids fp) Bs) (hkB : ∀ fp, kidsGBound fs (kids fp) Bs ≤ NB)
    (Q : ℕ → List ℕ → Reader → Val → Prop)
    (hσ : ∀ fp (fps : List ℕ) (outs : List (List E × Layout)), fps.length = (kids fp).length →
      (∀ p ∈ fps, fp + fs f + sizes.sum ≤ p) → OutsOk (atAllG [] (kids fp) fps) outs →
      ∀ rd, LowDef κ rd → MemL rd (Lret fp fps ++ Lfr fp fps) →
      MemL rd (bufL (fp + fs f) sizes (own fp fps)) → MemL rd Lin →
      MemL rd (takenOuts (atAllG [] (kids fp) fps) outs) →
      MemL rd (Kid.lins (atAllG [] (kids fp) fps)) ∧
      RegionsOk (fun i => RegionL Lin i ∨ RegionL (Lret fp fps ++ Lfr fp fps) i ∨
          RegionL (bufL (fp + fs f) sizes (own fp fps)) i)
        (fun _ => False) (atAllG [] (kids fp) fps) outs ∧
      ∃ σ : Val, fn.params.map σ = args ∧ (∀ s ∈ pre, DispOk σ s) ∧
        Stmt.HoldsList (fun _ _ _ => True) rd σ fn.body False (fun r => r = rets fp fps) ∧
        (pre.filterMap Main.Stmt.allocSz).map (fun x => x.2.elim id fun s => logG (σ s)) = sizes ∧
        ((pre.filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
          (bases (fp + fs f) sizes).map (fun b => ofK (addressOfIndex b)) ∧
        (∀ q ∈ pre.filterMap Main.Stmt.addrS, σ q.1 = ofK (addressOfIndex (fp + cert f q.2))) ∧
        (∀ i, RegionL (Lret fp fps ++ Lfr fp fps) i →
          ∃ q ∈ runs (pre.flatMap (flEvs σ)), fp + cert f q.1 ≤ i ∧ i < fp + cert f q.1 + q.2) ∧
        CallsMatch σ (flatCalls pre σ) (atAllG [] (kids fp) fps) outs ∧
        (∀ q ∈ pre.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
          (RegionL Lin i ∨ RegionL (Lret fp fps ++ Lfr fp fps) i ∨
            RegionL (bufL (fp + fs f) sizes (own fp fps)) i ∨ outRegion (atAllG [] (kids fp) fps) outs i)) ∧
        Q fp fps rd σ) :
    CompleteAtDTBR fs cert κ f Lin args Res
      (fun rd t ↦ ∃ fp fps σ ks, t = .node f σ sizes ks ∧ Q fp fps rd σ ∧
        KidsT (flatCalls pre σ) ((kids fp).map fun _ => T rd) ks)
      (fs f + sizes.sum + NB) := by
  intro fp
  obtain ⟨N, L, outs, fps, hNB, hlen, hge, ho, hW, hD, hI, -, hK⟩ := kidsFromInT_of_kidsGBT (fs := fs)
    (cert := cert) κ T [] (kids fp) Bs (hkc fp) (fp + fs f + sizes.sum)
  have hbw := bufL_within (fp + fs f) sizes (own fp fps) (hown fp fps)
  have hwBL : Within (bufL (fp + fs f) sizes (own fp fps) ++ L) (fp + fs f) (sizes.sum + N) :=
    within_append.mpr ⟨hbw.mono le_rfl (by omega), hW.mono (by omega) (by omega)⟩
  have hdj := disj_append (hfd fp fps)
    (disj_append (bufL_disj _ _ _ (hown fp fps)) hD hbw hW le_rfl) (hfw fp fps) hwBL le_rfl
  refine ⟨fs f + sizes.sum + N, Lfr fp fps ++ (bufL (fp + fs f) sizes (own fp fps) ++ L), rets fp fps,
    Lret fp fps, by have := hkB fp; omega, hres fp fps, ?_, by simpa only [List.append_assoc] using hdj,
    fun rd hlow hm => ?_⟩
  · rw [← List.append_assoc, within_append]
    exact ⟨(hfw fp fps).mono le_rfl (by omega), hwBL.mono (by omega) (by omega)⟩
  obtain ⟨hm1, hLin⟩ := Main.memL_append.mp hm
  obtain ⟨hRet, hm2⟩ := Main.memL_append.mp hm1
  obtain ⟨hFr, hm3⟩ := Main.memL_append.mp hm2
  obtain ⟨hB, hLk⟩ := Main.memL_append.mp hm3
  have hto : MemL rd (takenOuts (atAllG [] (kids fp) fps) outs) :=
    fun q hq => hLk q (takenOuts_sub hI q hq)
  obtain ⟨hlins, hreg, σ, hp, hdo, hh, hsz, hbuf, haddr, hruns, hcm, hld, hQ⟩ :=
    hσ fp fps outs hlen hge ho rd hlow (Main.memL_append.mpr ⟨hRet, hFr⟩) hB hLin hto
  have hown' : ∀ i, RegionL (Lret fp fps ++ Lfr fp fps) i ∨ RegionL (bufL (fp + fs f) sizes (own fp fps)) i →
      ownData cert fp (fp + fs f) f sizes (pre.flatMap (flEvs σ)) i := by
    rintro i (hi | hi)
    · exact Or.inr (hruns i hi)
    · exact Or.inl (bufL_region _ _ _ (hown fp fps) i hi)
  obtain ⟨t, ht, ks, rfl, hkT⟩ := relAtInT_flatA (R := RegionL Lin) (D := RegionL (Lret fp fps))
    hf hl hb hst hp hdo hh hsz hbuf haddr _
    (kidsFromInT_mono (fun i h => h.imp_right (hown' i)) (hK rd σ _ _ _ hcm hlow hLk hlins hreg))
    (fun q hq => (hld q (by rwa [flatMap_loadsEv σ pre hnl] at hq)).imp fun _ h => ⟨h.1, by
      rcases h.2 with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (hown' _ (Or.inl h)))
      · exact Or.inr (Or.inl (hown' _ (Or.inr h)))
      · exact Or.inr (Or.inr (Or.inr h))⟩)
    (fun i hi => Or.inl (hown' i (Or.inl ⟨_, (List.mem_append_left _ hi.choose_spec.1), hi.choose_spec.2⟩)))
  exact ⟨_, ht, fp, fps, σ, ks, rfl, hQ, hkT⟩

end
end LeanVM.Guest.Functions
