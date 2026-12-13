/-
  Guest.Functions.Place.OsPlaceD

  A body at a selector's arm with frame runs and callees with demands, complete and placed,
  each callee by a tree of its own predicate.
-/

module

public import Guest.Functions.Place.OsPlaceR
public import Guest.Functions.Place.KidsDemT

/-!
# Bodies at an arm, their callees with demands

`os_completeAt_placeD`: `os_completeAt_placeR` whose callees have demands. At each frame pointer the callees' frame
pointers, results and demands are chosen first, then the buffers' words and the returns; on every memory holding the
frame runs, the buffers, the caller's words and the callees' returned layouts, a valuation with the selector at `g^r`
satisfying the body whose frames match the callees (`CallsMatch`), naming its runs at their frame cells, its loads in
the caller's words, its frame runs, its buffers or the callees' returned layouts.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open Common.Parameters

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **An arm of a selector with frame runs and callees with demands, complete placed**: at each frame pointer the
callees' frame pointers `fps`, results `outs` and demands `dems` first, then the buffers' words and the returns; on
every memory holding the frame runs, the buffers, the caller's words and the callees' returned layouts, the callees'
words and demands held and read from the caller's words, the frame runs, the buffers or earlier callees' returned
layouts, and a valuation with the selector at `g^r` satisfying the body, its frames matching the callees, naming its
runs at their frame cells, its loads in the caller's words, the frame runs, the buffers or the callees' returned
layouts. Its node placed from `fp` (`OsNodeAt`), each callee's tree satisfying its predicate of `Ts fp`. -/
theorem os_completeAt_placeD {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = false) (κ : ℕ) (Lin : Layout) (args : List E)
    (Out : List E → Layout → Prop) (Bd : Option ℕ) {body : List Stmt} {vs : List V}
    (hb : fn.body = body ⧺ [.ret vs]) (x r n : ℕ) (hrn : r < n) (hn : n < 2 ^ 64 - 1)
    (hsel : body.all (SelOk x r n) = true)
    (sizes js : List ℕ) (hjs : js.Nodup) (hjl : ∀ j ∈ js, j < sizes.length)
    (Lfr : ℕ → Layout) (hfw : ∀ fp, Within (Lfr fp) fp (fs f)) (hfd : ∀ fp, DisjL (Lfr fp))
    (hfr : ∀ fp i, RegionL (Lfr fp) i →
      ∃ q ∈ body.filterMap Stmt.runS, fp + cert f q.1 ≤ i ∧ i < fp + cert f q.1 + q.2)
    (kids : ℕ → List KidDem) (Ts : ℕ → List (Reader → Tree → Prop)) (Bs : ℕ → List ℕ)
    (hkc : ∀ fp, KidsDemT fs cert κ (kids fp) (Ts fp) (Bs fp))
    (hBd : ∀ B ∈ Bd, ∀ fp, fs f + sizes.sum + kidsDBound fs (kids fp) (Bs fp) ≤ B)
    (own : ℕ → List ℕ → List (List E × Layout) → List Layout → List (List E))
    (hown : ∀ fp fps outs dems, List.Forall₂ (fun c s => c.length ≤ s) (own fp fps outs dems) sizes)
    (rets : ℕ → List ℕ → List (List E × Layout) → List Layout → List E)
    {C : CallRel} (Q : ℕ → Val → Prop)
    (hσ : ∀ fp (fps : List ℕ) (outs : List (List E × Layout)) (dems : List Layout),
      fps.length = (kids fp).length → dems.length = (kids fp).length →
      (∀ p ∈ fps, fp + fs f + sizes.sum ≤ p) → OutsOk (atAllD [] (kids fp) fps dems) outs →
      Out (rets fp fps outs dems) (osLoutJ (fp + fs f) sizes (own fp fps outs dems) js) ∧
      ∀ rd, LowDef κ rd → MemL rd (Lfr fp) → MemL rd (bufL (fp + fs f) sizes (own fp fps outs dems)) →
        MemL rd Lin → MemL rd (takenOuts (atAllD [] (kids fp) fps dems) outs) →
        MemL rd (Kid.lins (atAllD [] (kids fp) fps dems)) ∧
        RegionsOk (fun i => RegionL Lin i ∨ RegionL (Lfr fp) i ∨
            RegionL (bufL (fp + fs f) sizes (own fp fps outs dems)) i)
          (fun _ => False) (atAllD [] (kids fp) fps dems) outs ∧
        ∃ σ : Val, σ (V.n x) = ofK (addressOfIndex r) ∧ Q fp σ ∧ fn.params.map σ = args ∧
          (∀ s ∈ body, DispOk σ s) ∧
          CallsMatch σ ((body.filterMap (Stmt.callSF σ)).map (Main.mkCall σ)) (atAllD [] (kids fp) fps dems) outs ∧
          Stmt.HoldsList C rd σ fn.body False (fun r => r = rets fp fps outs dems) ∧
          (body.filterMap Main.Stmt.allocSz).map (fun x => x.2.elim id fun s => logG (σ s)) = sizes ∧
          ((body.filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
            (bases (fp + fs f) sizes).map (fun b => ofK (addressOfIndex b)) ∧
          (∀ q ∈ body.filterMap Main.Stmt.addrS, σ q.1 = ofK (addressOfIndex (fp + cert f q.2))) ∧
          ∀ q ∈ body.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
            (RegionL Lin i ∨ RegionL (Lfr fp) i ∨ RegionL (bufL (fp + fs f) sizes (own fp fps outs dems)) i ∨
              outRegion (atAllD [] (kids fp) fps dems) outs i)) :
    CompleteAtOT fs cert κ f Lin args Out Bd
      (fun rd t => ∃ fp, OsNodeAt fs cert f fn Out sizes js fp t ∧
        FlatNodeT f fn body (Q fp) (fun _ rd => (Ts fp).map (· rd)) rd t) := by
  refine os_completeAt_placeR (C := C) hf hl κ Lin args Out Bd hb x r n hrn hn hsel sizes js hjs hjl Q
    (fun fp _ rd => (Ts fp).map (· rd)) fun fp => ?_
  obtain ⟨N, L, outs, fps, dems, hNB, hlen, hdlen, hge, ho, hW, hD, hI, hK⟩ :=
    kidsFromInT_of_kidsDemT (fs := fs) (cert := cert) κ [] (kids fp) (Ts fp) (Bs fp) (hkc fp) (fp + fs f + sizes.sum)
  obtain ⟨hout, hm⟩ := hσ fp fps outs dems hlen hdlen hge ho
  refine ⟨own fp fps outs dems, rets fp fps outs dems, Lfr fp, N, L,
    fun i => False ∨ outRegion (atAllD [] (kids fp) fps dems) outs i, hown fp fps outs dems, hout, hfw fp, hfd fp,
    hfr fp, hW, hD, fun B hB => by have := hBd B hB fp; omega, fun rd hlow hF hB hL hLin => ?_⟩
  have hto : MemL rd (takenOuts (atAllD [] (kids fp) fps dems) outs) :=
    fun q hq => hL q (takenOuts_sub hI q hq)
  obtain ⟨hlins, hreg, σ, hx, hQ, hp, hdo, hcm, hH, hsz, hbuf, hadr, hld⟩ := hm rd hlow hF hB hLin hto
  exact ⟨σ, hx, hQ, hp, hdo, hH, hsz, hbuf, hadr,
    fun q hq => (hld q hq).imp fun _ h => ⟨h.1, by
      rcases h.2 with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))⟩,
    hK rd σ _ _ _ hcm hlow hL hlins hreg⟩

end
end LeanVM.Guest.Functions
