/-
  LeanVM.Guest.B1.KeccakGkr.FlatGRBE

  A flat function with frame runs returning its buffers, placed at the frame pointer within a bound: by
  the node at its honest valuation, its callees' trees of any predicate, and by a tree exact at every
  node.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.FlatGB
public import LeanVM.Guest.B1.Tables.FlatAtT
public import LeanVM.Guest.B1.KeccakGkr.FlatGBE
import LeanVM.Guest.B1.KeccakGkr.FlatGI

/-!
# Flat bodies with frame runs, returning their buffers

`completeAt_flatGRBK`: a flat function with frame runs, complete and placed, whose caller's words and result depend on the frame pointer (`CompleteAtFBT`), its buffers returned before its returned runs (`bufL … ++ Lret`), its callees complete by trees of any predicate `Tk`. Its tree is the node at a valuation under which its dispatches are in range and its path's events are exact, which satisfies a chosen `Q`, its callees' trees of `Tk` (`KidsT`): a caller reads the node's shape and pops off it.

`completeAt_flatGRBE`: the same by a tree exact at every node, its callees' trees of `exT` (`every_node_of_exact`).

`CompleteAtFBT.monoN`: a weaker tree predicate, given the tree's name and validity.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **`CompleteAtFBT` by any predicate the trees named `f`, valid at the call, satisfy.** -/
theorem CompleteAtFBT.monoN {κ : ℕ} {f : FnId} {Lin : ℕ → Layout} {args : List E}
    {Out : ℕ → List E → Layout → Prop} {T T' : Reader → Tree → Prop} {B : ℕ}
    (h : CompleteAtFBT fs cert κ f Lin args Out T B)
    (hT : ∀ rd t rets, t.name = f → t.Valid coreProgram rd args rets → T rd t → T' rd t) :
    CompleteAtFBT fs cert κ f Lin args Out T' B := fun fp ↦
  let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm ↦
    let ⟨t, ht, hT'⟩ := hr rd hl hm
    ⟨t, ht, hT rd t rets ht.1 ht.2.1 hT'⟩⟩

/-- **A flat function with frame runs returning its buffers and runs, at the frame pointer, by the
node at its valuation**: within `fs f + sizes.sum + NB` words, its returned layout its buffers then
its returned runs `Lret`, its callees' trees of `Tk`. -/
theorem completeAt_flatGRBK {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = false) (κ : ℕ) (Lin : ℕ → Layout) (args : List E)
    {pre : List Stmt} {vs : List V} (hb : fn.body = pre ⧺ [.ret vs])
    (hst : pre.all Stmt.flat = true) (hnl : pre.all noLoadIte = true)
    (sizes : List ℕ) (own : ℕ → List ℕ → List (List E))
    (hown : ∀ fp fps, List.Forall₂ (fun c s => c.length ≤ s) (own fp fps) sizes)
    (Lret Lfr : ℕ → List ℕ → Layout) (hfw : ∀ fp fps, Within (Lret fp fps ++ Lfr fp fps) fp (fs f))
    (hfd : ∀ fp fps, DisjL (Lret fp fps ++ Lfr fp fps))
    (rets : ℕ → List ℕ → List E) (Out : ℕ → List E → Layout → Prop)
    (hres : ∀ fp fps, Out fp (rets fp fps) (bufL (fp + fs f) sizes (own fp fps) ++ Lret fp fps))
    (kids : ℕ → List KidG) (Bs : List ℕ) (NB : ℕ)
    (Tk : Reader → Tree → Prop) (Q : ℕ → Reader → Val → Prop)
    (hkc : ∀ fp, KidsGBT fs cert κ Tk (kids fp) Bs) (hkB : ∀ fp, kidsGBound fs (kids fp) Bs ≤ NB)
    (hσ : ∀ fp (fps : List ℕ) (outs : List (List E × Layout)), fps.length = (kids fp).length →
      (∀ p ∈ fps, fp + fs f + sizes.sum ≤ p) → OutsOk (atAllG [] (kids fp) fps) outs →
      ∀ rd, LowDef κ rd → MemL rd (Lret fp fps ++ Lfr fp fps) →
      MemL rd (bufL (fp + fs f) sizes (own fp fps)) → MemL rd (Lin fp) →
      MemL rd (takenOuts (atAllG [] (kids fp) fps) outs) →
      MemL rd (Kid.lins (atAllG [] (kids fp) fps)) ∧
      RegionsOk (fun i => RegionL (Lin fp) i ∨ RegionL (Lret fp fps ++ Lfr fp fps) i ∨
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
        (∀ q ∈ pre.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 =
            addressOfIndex i ∧
          (RegionL (Lin fp) i ∨ RegionL (Lret fp fps ++ Lfr fp fps) i ∨
            RegionL (bufL (fp + fs f) sizes (own fp fps)) i ∨
                outRegion (atAllG [] (kids fp) fps) outs i)) ∧
        (∀ e ∈ pre.flatMap (flEvs σ), e.Exact rd σ) ∧ Q fp rd σ) :
    CompleteAtFBT fs cert κ f Lin args Out
      (fun rd t ↦ ∃ σ ks fp, t = .node f σ sizes ks ∧ (∀ s ∈ pre, DispOk σ s) ∧
        (∀ e ∈ pre.flatMap (flEvs σ), e.Exact rd σ) ∧ Q fp rd σ ∧
        KidsT (flatCalls pre σ) ((kids fp).map fun _ ↦ Tk rd) ks)
      (fs f + sizes.sum + NB) := by
  intro fp
  obtain ⟨N, L, outs, fps, hNB, hlen, hge, ho, hW, hD, hI, -, hK⟩ :=
      kidsFromInT_of_kidsGBT (fs := fs)
    (cert := cert) κ Tk [] (kids fp) Bs (hkc fp) (fp + fs f + sizes.sum)
  have hbw := bufL_within (fp + fs f) sizes (own fp fps) (hown fp fps)
  have hwBL : Within (bufL (fp + fs f) sizes (own fp fps) ++ L) (fp + fs f) (sizes.sum + N) :=
    within_append.mpr ⟨hbw.mono le_rfl (by omega), hW.mono (by omega) (by omega)⟩
  have hdj := disj_append (hfd fp fps)
    (disj_append (bufL_disj _ _ _ (hown fp fps)) hD hbw hW le_rfl) (hfw fp fps) hwBL le_rfl
  have hperm : (Lret fp fps ++ Lfr fp fps ++ (bufL (fp + fs f) sizes (own fp fps) ++ L)).Perm
      (bufL (fp + fs f) sizes (own fp fps) ++ Lret fp fps ++ (Lfr fp fps ++ L)) := by
    simp only [List.append_assoc]
    exact (List.Perm.append_left _ (List.perm_append_comm_assoc _ _ _)).trans
      (List.perm_append_comm_assoc _ _ _)
  refine ⟨fs f + sizes.sum + N, Lfr fp fps ++ L, rets fp fps,
    bufL (fp + fs f) sizes (own fp fps) ++ Lret fp fps, by have := hkB fp; omega, hres fp fps, ?_,
    hperm.pairwise hdj fun h => h.symm, fun rd hlow hm => ?_⟩
  · intro q hq
    simp only [List.mem_append] at hq
    rcases hq with (hq | hq) | hq | hq
    · have := hbw q hq; exact ⟨by omega, by omega⟩
    · have := hfw fp fps q (List.mem_append_left _ hq); exact ⟨by omega, by omega⟩
    · have := hfw fp fps q (List.mem_append_right _ hq); exact ⟨by omega, by omega⟩
    · have := hW q hq; exact ⟨by omega, by omega⟩
  obtain ⟨hm1, hLin⟩ := Main.memL_append.mp hm
  obtain ⟨hm2, hm3⟩ := Main.memL_append.mp hm1
  obtain ⟨hB, hRet⟩ := Main.memL_append.mp hm2
  obtain ⟨hFr, hLk⟩ := Main.memL_append.mp hm3
  have hto : MemL rd (takenOuts (atAllG [] (kids fp) fps) outs) :=
    fun q hq => hLk q (takenOuts_sub hI q hq)
  obtain ⟨hlins, hreg, σ, hp, hdo, hh, hsz, hbuf, haddr, hruns, hcm, hld, hex, hQ⟩ :=
    hσ fp fps outs hlen hge ho rd hlow (Main.memL_append.mpr ⟨hRet, hFr⟩) hB hLin hto
  have hown' :
      ∀ i, RegionL (Lret fp fps ++ Lfr fp fps) i ∨ RegionL (bufL (fp + fs f) sizes (own fp fps)) i →
      ownData cert fp (fp + fs f) f sizes (pre.flatMap (flEvs σ)) i := by
    rintro i (hi | hi)
    · exact Or.inr (hruns i hi)
    · exact Or.inl (bufL_region _ _ _ (hown fp fps) i hi)
  obtain ⟨t, ht, ks, rfl, hkT⟩ := relAtInT_flatA (R := RegionL (Lin fp))
    (D := RegionL (bufL (fp + fs f) sizes (own fp fps) ++ Lret fp fps))
    hf hl hb hst hp hdo hh hsz hbuf haddr ((kids fp).map fun _ => Tk rd)
    (kidsFromInT_mono (fun i h => h.imp_right (hown' i)) (hK rd σ _ _ _ hcm hlow hLk hlins hreg))
    (fun q hq => (hld q (by rwa [flatMap_loadsEv σ pre hnl] at hq)).imp fun _ h => ⟨h.1, by
      rcases h.2 with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (hown' _ (Or.inl h)))
      · exact Or.inr (Or.inl (hown' _ (Or.inr h)))
      · exact Or.inr (Or.inr (Or.inr h))⟩)
    (fun i hi => by
      obtain ⟨q, hq, h⟩ := hi
      rcases List.mem_append.mp hq with hq | hq
      · exact Or.inl (hown' i (Or.inr ⟨q, hq, h⟩))
      · exact Or.inl (hown' i (Or.inl ⟨q, List.mem_append_left _ hq, h⟩)))
  exact ⟨_, ht, σ, ks, fp, rfl, hdo, hex, hQ, hkT⟩

/-- **A flat function with frame runs returning its buffers and runs, at the frame pointer, by a
tree exact at every node**: within `fs f + sizes.sum + NB` words, its returned layout its buffers
then its returned runs `Lret`. -/
theorem completeAt_flatGRBE {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = false) (κ : ℕ) (Lin : ℕ → Layout) (args : List E)
    {pre : List Stmt} {vs : List V} (hb : fn.body = pre ⧺ [.ret vs])
    (hst : pre.all Stmt.flat = true) (hnl : pre.all noLoadIte = true)
    (sizes : List ℕ) (own : ℕ → List ℕ → List (List E))
    (hown : ∀ fp fps, List.Forall₂ (fun c s => c.length ≤ s) (own fp fps) sizes)
    (Lret Lfr : ℕ → List ℕ → Layout) (hfw : ∀ fp fps, Within (Lret fp fps ++ Lfr fp fps) fp (fs f))
    (hfd : ∀ fp fps, DisjL (Lret fp fps ++ Lfr fp fps))
    (rets : ℕ → List ℕ → List E) (Out : ℕ → List E → Layout → Prop)
    (hres : ∀ fp fps, Out fp (rets fp fps) (bufL (fp + fs f) sizes (own fp fps) ++ Lret fp fps))
    (kids : ℕ → List KidG) (Bs : List ℕ) (NB : ℕ)
    (hkc : ∀ fp, KidsGBT fs cert κ exT (kids fp) Bs) (hkB : ∀ fp, kidsGBound fs (kids fp) Bs ≤ NB)
    (hσ : ∀ fp (fps : List ℕ) (outs : List (List E × Layout)), fps.length = (kids fp).length →
      (∀ p ∈ fps, fp + fs f + sizes.sum ≤ p) → OutsOk (atAllG [] (kids fp) fps) outs →
      ∀ rd, LowDef κ rd → MemL rd (Lret fp fps ++ Lfr fp fps) →
      MemL rd (bufL (fp + fs f) sizes (own fp fps)) → MemL rd (Lin fp) →
      MemL rd (takenOuts (atAllG [] (kids fp) fps) outs) →
      MemL rd (Kid.lins (atAllG [] (kids fp) fps)) ∧
      RegionsOk (fun i => RegionL (Lin fp) i ∨ RegionL (Lret fp fps ++ Lfr fp fps) i ∨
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
          (RegionL (Lin fp) i ∨ RegionL (Lret fp fps ++ Lfr fp fps) i ∨
            RegionL (bufL (fp + fs f) sizes (own fp fps)) i ∨ outRegion (atAllG [] (kids fp) fps) outs i)) ∧
        ∀ e ∈ pre.flatMap (flEvs σ), e.Exact rd σ) :
    CompleteAtFBT fs cert κ f Lin args Out exT (fs f + sizes.sum + NB) := by
  refine CompleteAtFBT.monoN (completeAt_flatGRBK hf hl κ Lin args hb hst hnl sizes own hown Lret Lfr
    hfw hfd rets Out hres kids Bs NB exT
    (fun fp _ σ ↦ (flatCalls pre σ).length ≤ (kids fp).length) hkc hkB
    fun fp fps outs hlen hge ho rd hlow hRF hB hLin hto ↦ ?_)
    fun rd t _ _ hv ⟨σ, ks, fp, ht, hdo, hex, hlc, hkT⟩ ↦ ?_
  · obtain ⟨hlins, hreg, σ, hp, hdo, hh, hsz, hbuf, haddr, hruns, hcm, hld, hex⟩ :=
      hσ fp fps outs hlen hge ho rd hlow hRF hB hLin hto
    exact ⟨hlins, hreg, σ, hp, hdo, hh, hsz, hbuf, haddr, hruns, hcm, hld, hex,
      (callsMatch_length hcm).trans_le (by rw [atAllG_length, hlen, Nat.min_self])⟩
  · subst ht
    have hw : walk σ fn.body = .ret (pre.flatMap (flEvs σ)) vs := hb ▸ walk_flat σ vs pre hst hdo
    have hc : calls (pre.flatMap (flEvs σ)) = flatCalls pre σ := (flat_parts σ pre hst).2.2.2.1
    refine every_node_of_exact (Ts := (kids fp).map fun _ => exT rd) hf hw hex hv
      (by rw [hc, List.length_map]; exact hlc) (fun T hT t hTt => ?_) (hc ▸ hkT)
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hT
    exact hTt

end
end LeanVM.Guest.B1
