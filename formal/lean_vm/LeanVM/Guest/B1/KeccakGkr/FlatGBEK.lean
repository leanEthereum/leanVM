/-
  LeanVM.Guest.B1.KeccakGkr.FlatGBEK

  Flat bodies placed within a bound by trees exact at every node, their node's valuation and their callees' trees
  meeting given predicates.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.FlatGBE
import LeanVM.Guest.Exact.Kids
import LeanVM.Guest.B1.KeccakGkr.FlatGI
import LeanVM.Guest.B1.Tables.FlatAtT
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.Memory.GuestWf
import Mathlib.Data.List.GetD

/-!
# Flat bodies, exact, with node facts

`completeAt_flatOutFBE` and `completeAt_flatGBE` (`FlatGBE.lean`) with two more things: the callees complete by
trees of a predicate `Tk` that gives `exT` and `Every Qe` (`exKT` for the Keccak reduction), and the honest
valuation meeting a predicate `Q`. The tree is then `exT`, its node's valuation meets `Q` and its callees' trees
`Every Qe` (`NodeQ`): `completeAt_flatOutFBEQ`, `completeAt_flatGBEQ`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

/-- **A node of `f` whose valuation meets `Q` and whose callees' trees `Every Qe`.** -/
def NodeQ (f : FnId) (Q : Val → Prop) (Qe : FnId → Val → Prop) (t : Tree) : Prop :=
  ∃ σ bufs ks, t = .node f σ bufs ks ∧ Q σ ∧ Tree.EveryKids Qe ks

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **The callees of a valid node whose entered trees satisfy predicates giving `Every Qe` are `Every Qe`.** -/
theorem everyKids_of_node {rd : Reader} {Qe : FnId → Val → Prop} {f : FnId} {fn : Fn} {σ : Val} {es : List Ev}
    {vs : List V} {bufs : List ℕ} {ks : List Tree} {Ts : List (Tree → Prop)} {args rets : List E}
    (hf : coreProgram.find? f = some fn) (hw : walk σ fn.body = .ret es vs)
    (hv : (Memory.Tree.node f σ bufs ks).Valid coreProgram rd args rets) (hl : (calls es).length ≤ Ts.length)
    (hT : ∀ T ∈ Ts, ∀ t, T t → t.Every Qe) (hK : KidsT (calls es) Ts ks) : Tree.EveryKids Qe ks := by
  obtain ⟨fn', hf', -, es', vs', hw', -, -, hkv⟩ := hv
  rw [hf, Option.some.injEq] at hf'
  subst hf'
  rw [hw, Out.ret.injEq] at hw'
  obtain ⟨rfl, rfl⟩ := hw'
  exact everyKids_of_kidsT hkv hl hK fun _ T hc _ t _ _ hTt => hT T (List.of_mem_zip hc).2 t hTt

/-- **`completeAt_flatOutFBE` with node facts**: its callees complete by trees of `Tk` (which gives `exT` and
`Every Qe`), the honest valuation meeting `Q`; the tree `exT`, its node `NodeQ`. -/
theorem completeAt_flatOutFBEQ {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = false) (κ : ℕ) (Lin : ℕ → Layout) (args : List E)
    (rets : ℕ → List E) (Out : ℕ → List E → Layout → Prop)
    {pre : List Stmt} {vs : List V} (hb : fn.body = pre ⧺ [.ret vs])
    (hst : pre.all Stmt.flat = true) (haddrs : pre.filterMap Main.Stmt.addrS = [])
    (hnl : pre.all noLoadIte = true)
    (sizes : List ℕ) (own : ℕ → List (List E))
    (hown : ∀ fp, List.Forall₂ (fun c s => c.length ≤ s) (own fp) sizes)
    (hout : ∀ fp, Out fp (rets fp) (bufL (fp + fs f) sizes (own fp))) (kids : ℕ → List Kid)
    (bd : Kid → ℕ) (NB : ℕ) {Tk : Reader → Tree → Prop} (hTk : ∀ rd t, Tk rd t → exT rd t)
    {Qe : FnId → Val → Prop} (hTe : ∀ rd t, Tk rd t → t.Every Qe) (Q : Reader → Val → Prop)
    (hkc : ∀ fp, ∀ k ∈ kids fp, k.taken = true → CompleteAtDTBR fs cert κ k.f k.Lin k.args k.Out Tk (bd k))
    (hkB : ∀ fp, kidsBound fs bd (kids fp) ≤ NB)
    (hkr : ∀ fp, ∀ k ∈ kids fp, k.taken = true → ∀ i, RegionL k.Lin i →
      RegionL (Lin fp) i ∨ RegionL (bufL (fp + fs f) sizes (own fp)) i)
    (hkm : ∀ fp rd, MemL rd (bufL (fp + fs f) sizes (own fp)) → MemL rd (Lin fp) → ∀ k ∈ kids fp,
      MemL rd k.Lin)
    (hσ : ∀ fp (outs : List (List E × Layout)), OutsOk (kids fp) outs → ∀ rd, LowDef κ rd →
      MemL rd (bufL (fp + fs f) sizes (own fp)) → MemL rd (Lin fp) →
      ∃ σ : Val, fn.params.map σ = args ∧ (∀ s ∈ pre, DispOk σ s) ∧
        Stmt.HoldsList (coreProgram.Rel rd) rd σ fn.body False (fun r => r = rets fp) ∧
        (pre.filterMap Main.Stmt.allocSz).map (fun x => x.2.elim id fun s => logG (σ s)) = sizes ∧
        ((pre.filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
          (bases (fp + fs f) sizes).map (fun b => ofK (addressOfIndex b)) ∧
        CallsMatch σ ((pre.filterMap (Stmt.callSF σ)).map (Main.mkCall σ)) (kids fp) outs ∧
        (∀ q ∈ pre.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 =
            addressOfIndex i ∧
          (RegionL (Lin fp) i ∨ RegionL (bufL (fp + fs f) sizes (own fp)) i)) ∧
        (∀ e ∈ pre.flatMap (flEvs σ), e.Exact rd σ) ∧ Q rd σ) :
    CompleteAtFBT fs cert κ f Lin args Out (fun rd t => exT rd t ∧ NodeQ f (Q rd) Qe t)
      (fs f + sizes.sum + NB) := by
  intro fp
  obtain ⟨N, L, outs, hNB, ho, hW, hD, -, hK⟩ := kidsFromInT_of_kidsDTBR (fs := fs) (cert := cert) κ
    (kids fp) _ _ (kidsDTBR_of κ Tk bd (kids fp) (hkc fp)) (fp + fs f + sizes.sum)
  rw [kidsBoundL_map] at hNB
  refine ⟨fs f + sizes.sum + N, L, rets fp, bufL (fp + fs f) sizes (own fp),
    by have := hkB fp; omega, hout fp, ?_,
    disj_append (bufL_disj _ _ _ (hown fp)) hD (bufL_within _ _ _ (hown fp)) hW le_rfl,
    fun rd hlow hL => ?_⟩
  · simp only [within_append]
    exact ⟨(bufL_within _ _ _ (hown fp)).mono (by omega) (by omega), hW.mono (by omega) (by omega)⟩
  obtain ⟨hLm, hLin⟩ := Main.memL_append.mp hL
  obtain ⟨hB, hLk⟩ := Main.memL_append.mp hLm
  obtain ⟨σ, hp, hdo, hh, hsz, hbuf, hcm, hld, hex, hQ⟩ := hσ fp outs ho rd hlow hB hLin
  have hw : walk σ fn.body = .ret (pre.flatMap (flEvs σ)) vs := hb ▸ walk_flat σ vs pre hst hdo
  have hc : calls (pre.flatMap (flEvs σ)) = flatCalls pre σ := (flat_parts σ pre hst).2.2.2.1
  obtain ⟨t, ht, ks, rfl, hkT⟩ := relAtInT_flat (R := RegionL (Lin fp)) hf hl hb hst haddrs (hown fp) hp hdo
    hh hsz hbuf _ (hK rd σ _ _ _ hcm hlow hLk (memL_lins (hkm fp rd hB hLin))
      (regionsOk_of fun k hk ht i hi => Or.inl (hkr fp k hk ht i hi)))
    (fun q hq => (hld q (by rwa [flatMap_loadsEv σ pre hnl] at hq)).imp fun _ h =>
      ⟨h.1, h.2.imp_right Or.inl⟩)
    (fun i hi => Or.inl hi)
  have hlen : (calls (pre.flatMap (flEvs σ))).length ≤ ((kids fp).map fun _ => Tk rd).length := by
    rw [hc, List.length_map]; exact (callsMatch_length hcm).le
  have hmem : ∀ T ∈ (kids fp).map (fun _ => Tk rd), T = Tk rd := fun T hT => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hT
    rfl
  refine ⟨_, ht, every_node_of_exact (Ts := (kids fp).map fun _ => Tk rd) hf hw hex ht.2.1 hlen
    (fun T hT t hTt => hTk rd t (hmem T hT ▸ hTt)) (hc ▸ hkT),
    σ, _, ks, rfl, hQ, everyKids_of_node hf hw ht.2.1 hlen
      (fun T hT t hTt => hTe rd t (hmem T hT ▸ hTt)) (hc ▸ hkT)⟩

/-- **`completeAt_flatGBE` with node facts**: the function's paths exact, its callees within `Bs` by trees of
`Tk` (which gives `exT` and `Every Qe`), the honest valuation meeting `Q`; the tree `exT`, its node `NodeQ`. -/
theorem completeAt_flatGBEQ {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = false) (hpx : PathExactFn fn) (κ : ℕ) (Lin : Layout) (args rets : List E)
    {pre : List Stmt} {vs : List V} (hb : fn.body = pre ⧺ [.ret vs])
    (hst : pre.all Stmt.flat = true) (haddrs : pre.filterMap Main.Stmt.addrS = [])
    (hnl : pre.all noLoadIte = true)
    (sizes : List ℕ) (own : ℕ → List ℕ → List (List E))
    (hown : ∀ fp fps, List.Forall₂ (fun c s => c.length ≤ s) (own fp fps) sizes)
    (kids : ℕ → List KidG) (Bs : List ℕ) (NB : ℕ) {Tk : Reader → Tree → Prop}
    (hTk : ∀ rd t, Tk rd t → exT rd t) {Qe : FnId → Val → Prop} (hTe : ∀ rd t, Tk rd t → t.Every Qe)
    (Q : Reader → Val → Prop) (hkc : ∀ fp, KidsGBT fs cert κ Tk (kids fp) Bs)
    (hkB : ∀ fp, kidsGBound fs (kids fp) Bs ≤ NB)
    (hσ : ∀ fp (fps : List ℕ) (outs : List (List E × Layout)), fps.length = (kids fp).length →
      (∀ p ∈ fps, fp + fs f + sizes.sum ≤ p) → OutsOk (atAllG [] (kids fp) fps) outs →
      ∀ rd, LowDef κ rd → MemL rd (bufL (fp + fs f) sizes (own fp fps)) → MemL rd Lin →
      MemL rd (takenOuts (atAllG [] (kids fp) fps) outs) →
      MemL rd (Kid.lins (atAllG [] (kids fp) fps)) ∧
      RegionsOk (fun i => RegionL Lin i ∨ RegionL (bufL (fp + fs f) sizes (own fp fps)) i)
        (fun _ => False) (atAllG [] (kids fp) fps) outs ∧
      ∃ σ : Val, fn.params.map σ = args ∧ (∀ s ∈ pre, DispOk σ s) ∧
        Stmt.HoldsList (fun _ _ _ => True) rd σ fn.body False (fun r => r = rets) ∧
        (pre.filterMap Main.Stmt.allocSz).map (fun x => x.2.elim id fun s => logG (σ s)) = sizes ∧
        ((pre.filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
          (bases (fp + fs f) sizes).map (fun b => ofK (addressOfIndex b)) ∧
        CallsMatch σ ((pre.filterMap (Stmt.callSF σ)).map (Main.mkCall σ))
          (atAllG [] (kids fp) fps) outs ∧
        (∀ q ∈ pre.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 =
            addressOfIndex i ∧
          (RegionL Lin i ∨ RegionL (bufL (fp + fs f) sizes (own fp fps)) i ∨
            outRegion (atAllG [] (kids fp) fps) outs i)) ∧ Q rd σ) :
    CompleteAtDTBR fs cert κ f Lin args (Returns rets) (fun rd t => exT rd t ∧ NodeQ f (Q rd) Qe t)
      (fs f + sizes.sum + NB) := by
  intro fp
  obtain ⟨N, L, outs, fps, hNB, hlen, hge, ho, hW, hD, hI, -, hK⟩ := kidsFromInT_of_kidsGBT (fs := fs)
    (cert := cert) κ Tk [] (kids fp) Bs (hkc fp) (fp + fs f + sizes.sum)
  have hdj := disj_append (bufL_disj _ _ _ (hown fp fps)) hD (bufL_within _ _ _ (hown fp fps)) hW
    le_rfl
  refine ⟨fs f + sizes.sum + N, bufL (fp + fs f) sizes (own fp fps) ++ L, rets, [],
    by have := hkB fp; omega, ⟨rfl, rfl⟩, ?_, by simpa using hdj, fun rd hlow hL => ?_⟩
  · simp only [List.nil_append, within_append]
    exact ⟨(bufL_within _ _ _ (hown fp fps)).mono (by omega) (by omega),
      hW.mono (by omega) (by omega)⟩
  simp only [List.nil_append] at hL
  obtain ⟨hLm, hLin⟩ := Main.memL_append.mp hL
  obtain ⟨hB, hLk⟩ := Main.memL_append.mp hLm
  have hto : MemL rd (takenOuts (atAllG [] (kids fp) fps) outs) :=
    fun q hq => hLk q (takenOuts_sub hI q hq)
  obtain ⟨hlins, hreg, σ, hp, hdo, hh, hsz, hbuf, hcm, hld, hQ⟩ :=
    hσ fp fps outs hlen hge ho rd hlow hB hLin hto
  have hw : walk σ fn.body = .ret (pre.flatMap (flEvs σ)) vs := hb ▸ walk_flat σ vs pre hst hdo
  have hc : calls (pre.flatMap (flEvs σ)) = flatCalls pre σ := (flat_parts σ pre hst).2.2.2.1
  have hsat := walk_sat (P := coreProgram) fn.body (coreProgram_wf fn (List.mem_of_find?_eq_some hf)) hh
  rw [hw] at hsat
  obtain ⟨t, ht, ks, rfl, hkT⟩ := relAtInT_flat (R := RegionL Lin) (D := RegionL []) hf hl hb hst haddrs
    (hown fp fps) hp hdo hh hsz hbuf _ (hK rd σ _ _ _ hcm hlow hLk hlins hreg)
    (fun q hq => (hld q (by rwa [flatMap_loadsEv σ pre hnl] at hq)).imp fun _ h =>
      ⟨h.1, h.2.imp_right (Or.imp_right Or.inr)⟩)
    (fun i hi => by obtain ⟨q, hq, _⟩ := hi; simp at hq)
  have hlen' : (calls (pre.flatMap (flEvs σ))).length ≤ ((kids fp).map fun _ => Tk rd).length := by
    rw [hc, List.length_map]
    exact (callsMatch_length hcm).trans_le (by rw [atAllG_length, hlen, Nat.min_self])
  have hmem : ∀ T ∈ (kids fp).map (fun _ => Tk rd), T = Tk rd := fun T hT => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp hT
    rfl
  refine ⟨_, ht, every_node_of_exact (Ts := (kids fp).map fun _ => Tk rd) hf hw
    (hpx rd σ _ vs hw fun e he => (hsat.1 e he).1) ht.2.1 hlen'
    (fun T hT t hTt => hTk rd t (hmem T hT ▸ hTt)) (hc ▸ hkT),
    σ, _, ks, rfl, hQ, everyKids_of_node hf hw ht.2.1 hlen'
      (fun T hT t hTt => hTe rd t (hmem T hT ▸ hTt)) (hc ▸ hkT)⟩

end
end LeanVM.Guest.B1
