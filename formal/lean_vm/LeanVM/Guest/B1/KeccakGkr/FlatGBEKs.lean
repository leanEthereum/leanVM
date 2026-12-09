/-
  LeanVM.Guest.B1.KeccakGkr.FlatGBEKs

  Flat bodies placed within a bound, each callee by trees of its own predicate, the node's callees' trees aligned
  with its calls.
-/

module

public import LeanVM.Guest.B1.KeccakGkr.FlatGBEK
import LeanVM.Guest.Exact.Kids
import LeanVM.Guest.B1.KeccakGkr.FlatGI
import LeanVM.Guest.B1.Tables.FlatAtT
import LeanVM.Guest.StmtsAppend
import LeanVM.Guest.Memory.GuestWf
import Mathlib.Data.List.GetD

/-!
# Flat bodies, each callee by its own predicate

`KidsGBTs fs cert κ Ts ks Bs`: `KidsGBT` with a predicate per call (`Ts`, in order). `kidsFromInT_of_kidsGBTs`
places them. `completeAt_flatGBEQs`: `completeAt_flatGBEQ` with the callees' predicates per call, depending on the
frame pointer; the tree is `exT`, a node whose honest valuation meets `Q` at some frame pointer and whose callees'
trees meet their calls' predicates there (`KidsT`), the calls those of its path. `completeAt_flatOutFBEQk`:
`completeAt_flatOutFBEQ` keeping its callees' trees (`NodeTk`).
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Value LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- The entered calls are complete within their bounds `Bs` (in order), at every prefix of frame pointers, by trees
of their predicates `Ts` (in order). -/
def KidsGBTs (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) :
    List (Reader → Tree → Prop) → List KidG → List ℕ → Prop
  | Ts, k :: ks, Bs => (k.taken = true → ∀ ps, CompleteAtFBT fs cert κ k.f (fun p => k.Lin (ps ++ [p]))
      (k.args ps) (fun p => k.Out (ps ++ [p])) (Ts.headD fun _ _ => True) (Bs.headD 0)) ∧
      KidsGBTs fs cert κ Ts.tail ks Bs.tail
  | _, [], _ => True

theorem map_headD_app {α : Type} (Ts : List (α → Tree → Prop)) (a : α) :
    (Ts.map fun T => T a).headD (fun _ => True) = (Ts.headD fun _ _ => True) a := by
  cases Ts <;> rfl

/-- **The callees composed within their bounds, each by trees of its predicate** (`kidsFromInT_of_kidsGBT`). -/
theorem kidsFromInT_of_kidsGBTs (κ : ℕ) : ∀ (Ts : List (Reader → Tree → Prop)) (pre : List ℕ) (ks : List KidG)
    (Bs : List ℕ), KidsGBTs fs cert κ Ts ks Bs →
    ∀ b : ℕ, ∃ (N : ℕ) (L : Layout) (outs : List (List E × Layout)) (fps : List ℕ),
      N ≤ kidsGBound fs ks Bs ∧ fps.length = ks.length ∧ (∀ p ∈ fps, b ≤ p) ∧
      OutsOk (atAllG pre ks fps) outs ∧ Within L b N ∧ DisjL L ∧
      OutsIn (atAllG pre ks fps) outs L ∧ (∃ Lw, L.Perm (takenOuts (atAllG pre ks fps) outs ++ Lw)) ∧
      ∀ (rd : Reader) (σ : Val) (cs : List Call) (R Dacc : ℕ → Prop),
        CallsMatch σ cs (atAllG pre ks fps) outs → LowDef κ rd → MemL rd L →
        MemL rd (Kid.lins (atAllG pre ks fps)) → RegionsOk R Dacc (atAllG pre ks fps) outs →
        KidsFromInT coreProgram fs cert rd σ R Dacc cs (Ts.map fun T => T rd) b N
          (fun i => Dacc i ∨ outRegion (atAllG pre ks fps) outs i)
  | _, _, [], _, _, b => ⟨0, [], [], [], le_rfl, rfl, fun _ h => by simp at h, trivial, fun _ h => by simp at h,
      disj_nil, trivial, ⟨[], by simp [atAllG, takenOuts]⟩, fun rd σ cs R Dacc hc _ _ _ _ => by
      match cs, hc with
      | [], _ => exact ⟨rfl, fun i hi => hi.elim id fun h => h.elim⟩⟩
  | Ts, pre, k :: ks, Bs, hok, b => by
    have htl : ∀ rd, (Ts.map fun T => T rd).tail = Ts.tail.map fun T => T rd := fun rd => by cases Ts <;> rfl
    by_cases ht : k.taken = true
    · obtain ⟨n, Lown, rets, Lout, hnB, hout, hw, hd, hrel⟩ := hok.1 ht pre b
      obtain ⟨N, L, outs, fps, hNB, hlen, hge, ho, hW, hD, hI, ⟨Lw, hP⟩, hK⟩ :=
        kidsFromInT_of_kidsGBTs κ Ts.tail (pre ++ [b]) ks Bs.tail hok.2 (b + n)
      refine ⟨n + N, Lout ++ Lown ++ L, (rets, Lout) :: outs, b :: fps,
        by simp only [kidsGBound, ht, ↓reduceIte]; omega, by simp [hlen],
        fun p hp => ?_, ⟨fun _ => hout, ho⟩, ?_, disj_append hd hD hw hW le_rfl,
        ⟨fun _ q hq => by simp [hq], hI.mono fun q hq => by simp [hq]⟩, ⟨Lown ++ Lw, ?_⟩, ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact le_rfl
        · have := hge p hp; omega
      · rw [within_append]
        exact ⟨hw.mono le_rfl (by omega), hW.mono (by omega) (by omega)⟩
      · simp only [atAllG, takenOuts, ht, ↓reduceIte, List.append_assoc]
        refine List.Perm.append_left Lout ?_
        exact (List.Perm.append_left Lown hP).trans (by
          rw [← List.append_assoc, ← List.append_assoc]
          exact List.Perm.append_right Lw List.perm_append_comm)
      · intro rd σ cs R Dacc hc hlow hL hLin hRg
        match cs, hc with
        | c :: cs, ⟨hf, hct, hcar, hc⟩ =>
          obtain ⟨hL1, hL2⟩ := Main.memL_append.mp hL
          simp only [atAllG, Kid.lins, List.flatMap_cons] at hLin
          obtain ⟨hLk, hLs⟩ := Main.memL_append.mp hLin
          obtain ⟨hR1, hR2⟩ := hRg
          obtain ⟨ha, hr⟩ := hcar ht
          refine ⟨n, N, RegionL (k.Lin (pre ++ [b])), RegionL Lout, rfl, hR1 ht, ?_, ?_⟩
          · rw [hct]
            simp only [ht, ↓reduceIte]
            rw [hf, ha, hr, map_headD_app]
            exact hrel rd hlow (Main.memL_append.mpr ⟨hL1, hLk⟩)
          · rw [htl]
            refine kidsFromInT_dend cs _ _ _ _ ?_ (hK rd σ cs R _ hc hlow hL2 hLs ?_)
            · intro i hi
              rcases hi with hi | ⟨_, hi⟩ | hi
              · exact Or.inl (Or.inl hi)
              · exact Or.inl (Or.inr ⟨by rw [hct]; exact ht, hi⟩)
              · exact Or.inr hi
            · simpa [hct, atAllG] using hR2
    · obtain ⟨N, L, outs, fps, hNB, hlen, hge, ho, hW, hD, hI, ⟨Lw, hP⟩, hK⟩ :=
        kidsFromInT_of_kidsGBTs κ Ts.tail (pre ++ [b]) ks Bs.tail hok.2 (b + fs (tailKey k.f))
      refine ⟨fs (tailKey k.f) + N, L, ([], []) :: outs, b :: fps,
        by simp only [kidsGBound, ht, Bool.false_eq_true, ↓reduceIte]; omega, by simp [hlen],
        fun p hp => ?_,
        ⟨fun h => absurd h ht, ho⟩, hW.mono (by omega) (by omega), hD, ⟨fun h => absurd h ht, hI⟩,
        ⟨Lw, by simpa [atAllG, takenOuts, ht] using hP⟩, ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact le_rfl
        · have := hge p hp; omega
      intro rd σ cs R Dacc hc hlow hL hLin hRg
      match cs, hc with
      | c :: cs, ⟨hf, hct, _, hc⟩ =>
        simp only [atAllG, Kid.lins, List.flatMap_cons] at hLin
        refine ⟨fs (tailKey k.f), N, fun _ => False, fun _ => False, rfl, fun _ h => h.elim, ?_, ?_⟩
        · have ht' : k.taken = false := by simpa using ht
          rw [hct]
          simp only [ht', Bool.false_eq_true, ↓reduceIte]
          rw [hf]
        · rw [htl]
          refine kidsFromInT_dend cs _ _ _ _ ?_ (hK rd σ cs R _ hc hlow hL (Main.memL_append.mp hLin).2 ?_)
          · intro i hi
            rcases hi with hi | ⟨h, _⟩ | hi
            · exact Or.inl (Or.inl hi)
            · exact absurd h ht
            · exact Or.inr hi
          · have := hRg.2
            simp only [hct, ht, Bool.false_eq_true, false_and, or_false] at this ⊢
            exact this

/-- **A node of `f` at a frame pointer**: its honest valuation meeting `Q fp rd`, its path's calls' callees' trees
meeting their predicates `Ts fp`. -/
def NodeKs (f : FnId) (Q : ℕ → Reader → Val → Prop) (Ts : ℕ → List (Reader → Tree → Prop)) (rd : Reader)
    (t : Tree) : Prop :=
  ∃ fp σ bufs ks fn es vs, t = .node f σ bufs ks ∧ coreProgram.find? f = some fn ∧ walk σ fn.body = .ret es vs ∧
    Q fp rd σ ∧ KidsT (calls es) ((Ts fp).map fun T => T rd) ks

/-- **`completeAt_flatGBEQ` with a predicate per callee**, depending on the frame pointer: the tree `exT`, its node
`NodeKs`. -/
theorem completeAt_flatGBEQs {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = false) (hpx : PathExactFn fn) (κ : ℕ) (Lin : Layout) (args rets : List E)
    {pre : List Stmt} {vs : List V} (hb : fn.body = pre ⧺ [.ret vs])
    (hst : pre.all Stmt.flat = true) (haddrs : pre.filterMap Main.Stmt.addrS = [])
    (hnl : pre.all noLoadIte = true)
    (sizes : List ℕ) (own : ℕ → List ℕ → List (List E))
    (hown : ∀ fp fps, List.Forall₂ (fun c s => c.length ≤ s) (own fp fps) sizes)
    (kids : ℕ → List KidG) (Bs : List ℕ) (NB : ℕ) (Ts : ℕ → List (Reader → Tree → Prop))
    (hTl : ∀ fp, (Ts fp).length = (kids fp).length)
    (hTk : ∀ fp rd, ∀ T ∈ Ts fp, ∀ t, T rd t → exT rd t)
    (Q : ℕ → Reader → Val → Prop) (hkc : ∀ fp, KidsGBTs fs cert κ (Ts fp) (kids fp) Bs)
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
            outRegion (atAllG [] (kids fp) fps) outs i)) ∧ Q fp rd σ) :
    CompleteAtDTBR fs cert κ f Lin args (Returns rets) (fun rd t => exT rd t ∧ NodeKs f Q Ts rd t)
      (fs f + sizes.sum + NB) := by
  intro fp
  obtain ⟨N, L, outs, fps, hNB, hlen, hge, ho, hW, hD, hI, -, hK⟩ := kidsFromInT_of_kidsGBTs (fs := fs)
    (cert := cert) κ (Ts fp) [] (kids fp) Bs (hkc fp) (fp + fs f + sizes.sum)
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
  have hlen' : (calls (pre.flatMap (flEvs σ))).length ≤ ((Ts fp).map fun T => T rd).length := by
    rw [hc, List.length_map, hTl]
    exact (callsMatch_length hcm).trans_le (by rw [atAllG_length, hlen, Nat.min_self])
  refine ⟨_, ht, every_node_of_exact (Ts := (Ts fp).map fun T => T rd) hf hw
    (hpx rd σ _ vs hw fun e he => (hsat.1 e he).1) ht.2.1 hlen'
    (fun T hT t hTt => by
      obtain ⟨T', hT', rfl⟩ := List.mem_map.mp hT
      exact hTk fp rd T' hT' t hTt) (hc ▸ hkT),
    fp, σ, _, ks, fn, _, vs, rfl, hf, hw, hQ, hc ▸ hkT⟩

/-- **A node of `f` whose honest valuation meets `Q`**, its path's calls' callees' trees meeting `Tk`. -/
def NodeTk (f : FnId) (fn : Fn) (Q : Val → Prop) (Tk : Tree → Prop) (t : Tree) : Prop :=
  ∃ σ bufs ks es vs, t = .node f σ bufs ks ∧ walk σ fn.body = .ret es vs ∧ Q σ ∧
    ∃ Ts : List (Tree → Prop), (∀ T ∈ Ts, T = Tk) ∧ (calls es).length ≤ Ts.length ∧ KidsT (calls es) Ts ks

/-- **`completeAt_flatOutFBE` with node facts and its callees' trees**: its callees complete by trees of `Tk`
(which gives `exT`), the honest valuation meeting `Q`; the tree `exT`, its node `NodeTk`. -/
theorem completeAt_flatOutFBEQk {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = false) (κ : ℕ) (Lin : ℕ → Layout) (args : List E)
    (rets : ℕ → List E) (Out : ℕ → List E → Layout → Prop)
    {pre : List Stmt} {vs : List V} (hb : fn.body = pre ⧺ [.ret vs])
    (hst : pre.all Stmt.flat = true) (haddrs : pre.filterMap Main.Stmt.addrS = [])
    (hnl : pre.all noLoadIte = true)
    (sizes : List ℕ) (own : ℕ → List (List E))
    (hown : ∀ fp, List.Forall₂ (fun c s => c.length ≤ s) (own fp) sizes)
    (hout : ∀ fp, Out fp (rets fp) (bufL (fp + fs f) sizes (own fp))) (kids : ℕ → List Kid)
    (bd : Kid → ℕ) (NB : ℕ) {Tk : Reader → Tree → Prop} (hTk : ∀ rd t, Tk rd t → exT rd t)
    (Q : Reader → Val → Prop)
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
    CompleteAtFBT fs cert κ f Lin args Out (fun rd t => exT rd t ∧ NodeTk f fn (Q rd) (Tk rd) t)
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
    σ, _, ks, _, vs, rfl, hw, hQ, (kids fp).map fun _ => Tk rd, hmem, hlen, hc ▸ hkT⟩

end
end LeanVM.Guest.B1
