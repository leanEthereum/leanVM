/-
  Guest.Functions.KeccakGkr.FlatGB

  A flat function with callees depending on their frame pointers, complete within a bound (`CompleteAtB`): the function's frame, its buffers and its
  callees' bounds.
-/

module

public import Guest.Functions.KeccakGkr.FlatG
import Guest.StmtsAppend
public import Guest.Memory.UniformF
public import Guest.Functions.Main.KidsT
public import Guest.Functions.Tables.FlatAt

/-!
# Callees reading earlier callees' buffers, within a bound

* `KidsGB fs cert κ ks Bs`: each entered call of `ks` is complete within its bound in `Bs` (in
  order), at every prefix of frame pointers (`CompleteAtFB`).
* `kidsGBound fs ks Bs`: the callees' words, an entered call's bound, a skipped call's frame.
* `CompleteAtFBT`, `KidsGBT`: the same by trees satisfying a predicate of the memory.
* `kidsFromInT_of_kidsGBT`: the callees composed along the caller's calls, the total at most
  `kidsGBound`, their layout a permutation of their returned buffers and the rest;
  `kidsFromIn_of_kidsGB`: the same without the trees' predicates.
* `completeAt_flatGB`: the flat function complete within `fs f + sizes.sum + NB`, the callees' words at most
  `NB` at every frame pointer.

-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory Common.Parameters
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- The entered calls are complete within their bounds `Bs` (in order), at every prefix of frame
pointers. -/
def KidsGB (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) : List KidG → List ℕ → Prop
  | k :: ks, Bs => (k.taken = true → ∀ ps, CompleteAtFB fs cert κ k.f (fun p => k.Lin (ps ++ [p]))
      (k.args ps) (fun p => k.Out (ps ++ [p])) (Bs.headD 0)) ∧ KidsGB fs cert κ ks Bs.tail
  | [], _ => True

/-- The callees' words: an entered call's bound, a skipped call's frame. -/
def kidsGBound (fs : FnId → ℕ) : List KidG → List ℕ → ℕ
  | k :: ks, Bs => (if k.taken then Bs.headD 0 else fs (tailKey k.f)) + kidsGBound fs ks Bs.tail
  | [], _ => 0

/-- **`CompleteAtFB` by a tree satisfying a predicate of the memory.** -/
def CompleteAtFBT (fs : FnId → ℕ) (cert : FnId → V → ℕ) (k : ℕ) (f : FnId) (Lin : ℕ → Layout)
    (args : List E) (Out : ℕ → List E → Layout → Prop) (T : Reader → Tree → Prop) (B : ℕ) : Prop :=
  ∀ fp, ∃ (n : ℕ) (Lown : Layout) (rets : List E) (Lout : Layout), n ≤ B ∧ Out fp rets Lout ∧
    Within (Lout ++ Lown) fp n ∧ DisjL (Lout ++ Lown) ∧ ∀ rd, LowDef k rd →
      MemL rd (Lout ++ Lown ++ Lin fp) →
      RelAtInT coreProgram fs cert rd (RegionL (Lin fp)) (RegionL Lout) fp n f args rets (T rd)

theorem CompleteAtFBT.mono_bound {k : ℕ} {f : FnId} {Lin : ℕ → Layout} {args : List E}
    {Out : ℕ → List E → Layout → Prop} {T : Reader → Tree → Prop} {B B' : ℕ}
    (h : CompleteAtFBT fs cert k f Lin args Out T B) (hB : B ≤ B') : CompleteAtFBT fs cert k f Lin args Out T B' :=
  fun fp => let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp; ⟨n, Lown, rets, Lout, hn.trans hB, ho, hw, hd, hr⟩

/-- **`CompleteAtFBT` without its trees' predicate.** -/
theorem CompleteAtFBT.toFB {k : ℕ} {f : FnId} {Lin : ℕ → Layout} {args : List E}
    {Out : ℕ → List E → Layout → Prop} {T : Reader → Tree → Prop} {B : ℕ}
    (h : CompleteAtFBT fs cert k f Lin args Out T B) : CompleteAtFB fs cert k f Lin args Out B :=
  fun fp => let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
    ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm => (hr rd hl hm).relAtIn⟩

/-- `CompleteAtFB` by trees of the trivial predicate. -/
theorem CompleteAtFB.toFBT {k : ℕ} {f : FnId} {Lin : ℕ → Layout} {args : List E}
    {Out : ℕ → List E → Layout → Prop} {B : ℕ} (h : CompleteAtFB fs cert k f Lin args Out B) :
    CompleteAtFBT fs cert k f Lin args Out (fun _ _ ↦ True) B :=
  fun fp => let ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
    ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm => (hr rd hl hm).relAtInT⟩

/-- The entered calls are complete within their bounds `Bs` (in order), at every prefix of frame pointers, by trees
of `T`. -/
def KidsGBT (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (T : Reader → Tree → Prop) :
    List KidG → List ℕ → Prop
  | k :: ks, Bs => (k.taken = true → ∀ ps, CompleteAtFBT fs cert κ k.f (fun p => k.Lin (ps ++ [p]))
      (k.args ps) (fun p => k.Out (ps ++ [p])) T (Bs.headD 0)) ∧ KidsGBT fs cert κ T ks Bs.tail
  | [], _ => True

theorem KidsGB.toT {κ : ℕ} : ∀ {ks : List KidG} {Bs : List ℕ}, KidsGB fs cert κ ks Bs →
    KidsGBT fs cert κ (fun _ _ ↦ True) ks Bs
  | [], _, _ => trivial
  | _ :: _, _, ⟨h, hs⟩ => ⟨fun ht ps ↦ (h ht ps).toFBT, hs.toT⟩

/-- **The callees composed within their bounds, by trees of `T`** (`Bs`, an entered call's; a
skipped call's frame): the total `N` at most `kidsGBound fs ks Bs`, their layout a permutation of
their returned buffers and the rest. -/
theorem kidsFromInT_of_kidsGBT (κ : ℕ) (T : Reader → Tree → Prop) : ∀ (pre : List ℕ) (ks : List KidG)
    (Bs : List ℕ), KidsGBT fs cert κ T ks Bs →
    ∀ b : ℕ, ∃ (N : ℕ) (L : Layout) (outs : List (List E × Layout)) (fps : List ℕ),
      N ≤ kidsGBound fs ks Bs ∧ fps.length = ks.length ∧ (∀ p ∈ fps, b ≤ p) ∧
      OutsOk (atAllG pre ks fps) outs ∧ Within L b N ∧ DisjL L ∧
      OutsIn (atAllG pre ks fps) outs L ∧ (∃ Lw, L.Perm (takenOuts (atAllG pre ks fps) outs ++ Lw)) ∧
      ∀ (rd : Reader) (σ : Val) (cs : List Call) (R Dacc : ℕ → Prop),
        CallsMatch σ cs (atAllG pre ks fps) outs → LowDef κ rd → MemL rd L →
        MemL rd (Kid.lins (atAllG pre ks fps)) → RegionsOk R Dacc (atAllG pre ks fps) outs →
        KidsFromInT coreProgram fs cert rd σ R Dacc cs (ks.map fun _ => T rd) b N
          (fun i => Dacc i ∨ outRegion (atAllG pre ks fps) outs i)
  | _, [], _, _, b => ⟨0, [], [], [], le_rfl, rfl, fun _ h => by simp at h, trivial, fun _ h => by simp at h,
      disj_nil, trivial, ⟨[], by simp [atAllG, takenOuts]⟩, fun rd σ cs R Dacc hc _ _ _ _ => by
      match cs, hc with
      | [], _ => exact ⟨rfl, fun i hi => hi.elim id fun h => h.elim⟩⟩
  | pre, k :: ks, Bs, hok, b => by
    by_cases ht : k.taken = true
    · obtain ⟨n, Lown, rets, Lout, hnB, hout, hw, hd, hrel⟩ := hok.1 ht pre b
      obtain ⟨N, L, outs, fps, hNB, hlen, hge, ho, hW, hD, hI, ⟨Lw, hP⟩, hK⟩ :=
        kidsFromInT_of_kidsGBT κ T (pre ++ [b]) ks Bs.tail hok.2 (b + n)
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
            simp only [ht, ↓reduceIte, List.map_cons, List.headD_cons]
            rw [hf, ha, hr]
            exact hrel rd hlow (Main.memL_append.mpr ⟨hL1, hLk⟩)
          · refine kidsFromInT_dend cs _ _ _ _ ?_ (hK rd σ cs R _ hc hlow hL2 hLs ?_)
            · intro i hi
              rcases hi with hi | ⟨_, hi⟩ | hi
              · exact Or.inl (Or.inl hi)
              · exact Or.inl (Or.inr ⟨by rw [hct]; exact ht, hi⟩)
              · exact Or.inr hi
            · simpa [hct, atAllG] using hR2
    · obtain ⟨N, L, outs, fps, hNB, hlen, hge, ho, hW, hD, hI, ⟨Lw, hP⟩, hK⟩ :=
        kidsFromInT_of_kidsGBT κ T (pre ++ [b]) ks Bs.tail hok.2 (b + fs (tailKey k.f))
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
        · refine kidsFromInT_dend cs _ _ _ _ ?_ (hK rd σ cs R _ hc hlow hL (Main.memL_append.mp hLin).2 ?_)
          · intro i hi
            rcases hi with hi | ⟨h, _⟩ | hi
            · exact Or.inl (Or.inl hi)
            · exact absurd h ht
            · exact Or.inr hi
          · have := hRg.2
            simp only [hct, ht, Bool.false_eq_true, false_and, or_false] at this ⊢
            exact this

/-- **The callees composed within their bounds** (`Bs`, an entered call's; a skipped call's
frame): the total `N` at most `kidsGBound fs ks Bs`, their layout a permutation of their returned
buffers and the rest (`kidsFromInT_of_kidsGBT`, the trees' predicates dropped). -/
theorem kidsFromIn_of_kidsGB (κ : ℕ) (pre : List ℕ) (ks : List KidG) (Bs : List ℕ)
    (hok : KidsGB fs cert κ ks Bs) (b : ℕ) :
    ∃ (N : ℕ) (L : Layout) (outs : List (List E × Layout)) (fps : List ℕ),
      N ≤ kidsGBound fs ks Bs ∧ fps.length = ks.length ∧ (∀ p ∈ fps, b ≤ p) ∧
      OutsOk (atAllG pre ks fps) outs ∧ Within L b N ∧ DisjL L ∧
      OutsIn (atAllG pre ks fps) outs L ∧ (∃ Lw, L.Perm (takenOuts (atAllG pre ks fps) outs ++ Lw)) ∧
      ∀ (rd : Reader) (σ : Val) (cs : List Call) (R Dacc : ℕ → Prop),
        CallsMatch σ cs (atAllG pre ks fps) outs → LowDef κ rd → MemL rd L →
        MemL rd (Kid.lins (atAllG pre ks fps)) → RegionsOk R Dacc (atAllG pre ks fps) outs →
        KidsFromIn coreProgram fs cert rd σ R Dacc cs b N
          (fun i => Dacc i ∨ outRegion (atAllG pre ks fps) outs i) := by
  obtain ⟨N, L, outs, fps, hNB, hlen, hge, ho, hW, hD, hI, hP, hK⟩ :=
    kidsFromInT_of_kidsGBT κ (fun _ _ ↦ True) pre ks Bs hok.toT b
  exact ⟨N, L, outs, fps, hNB, hlen, hge, ho, hW, hD, hI, hP,
    fun rd σ cs R Dacc hc hlow hL hLin hRg ↦ (hK rd σ cs R Dacc hc hlow hL hLin hRg).kidsFromIn⟩

/-- **A flat function complete within `fs f + sizes.sum + NB` words**: the callees within `Bs`, their
words (`kidsGBound`) at most `NB` at every frame pointer. -/
theorem completeAt_flatGB {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = false) (κ : ℕ) (Lin : Layout) (args rets : List E)
    {pre : List Stmt} {vs : List V} (hb : fn.body = pre ⧺ [.ret vs])
    (hst : pre.all Stmt.flat = true) (haddrs : pre.filterMap Main.Stmt.addrS = [])
    (hnl : pre.all noLoadIte = true)
    (sizes : List ℕ) (own : ℕ → List ℕ → List (List E))
    (hown : ∀ fp fps, List.Forall₂ (fun c s => c.length ≤ s) (own fp fps) sizes)
    (kids : ℕ → List KidG) (Bs : List ℕ) (NB : ℕ) (hkc : ∀ fp, KidsGB fs cert κ (kids fp) Bs)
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
        ∀ q ∈ pre.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 =
            addressOfIndex i ∧
          (RegionL Lin i ∨ RegionL (bufL (fp + fs f) sizes (own fp fps)) i ∨
            outRegion (atAllG [] (kids fp) fps) outs i)) :
    CompleteAtB fs cert κ f Lin args (Returns rets) (fs f + sizes.sum + NB) := by
  intro fp
  obtain ⟨N, L, outs, fps, hNB, hlen, hge, ho, hW, hD, hI, -, hK⟩ := kidsFromIn_of_kidsGB (fs := fs)
    (cert := cert) κ [] (kids fp) Bs (hkc fp) (fp + fs f + sizes.sum)
  have hdj := disj_append (bufL_disj _ _ _ (hown fp fps)) hD (bufL_within _ _ _ (hown fp fps)) hW
    le_rfl
  refine ⟨fs f + sizes.sum + N, bufL (fp + fs f) sizes (own fp fps) ++ L, rets, [], ⟨rfl, rfl⟩, ?_,
    by simpa using hdj, by have := hkB fp; omega, fun rd hlow hL => ?_⟩
  · simp only [List.nil_append, within_append]
    exact ⟨(bufL_within _ _ _ (hown fp fps)).mono (by omega) (by omega),
      hW.mono (by omega) (by omega)⟩
  simp only [List.nil_append] at hL
  obtain ⟨hLm, hLin⟩ := Main.memL_append.mp hL
  obtain ⟨hB, hLk⟩ := Main.memL_append.mp hLm
  have hto : MemL rd (takenOuts (atAllG [] (kids fp) fps) outs) :=
    fun q hq => hLk q (takenOuts_sub hI q hq)
  obtain ⟨hlins, hreg, σ, hp, hdo, hh, hsz, hbuf, hcm, hld⟩ :=
    hσ fp fps outs hlen hge ho rd hlow hB hLin hto
  exact relAtIn_flat (D := RegionL []) hf hl hb hst haddrs (hown fp fps) hp hdo hh hsz hbuf
    (hK rd σ _ _ _ hcm hlow hLk hlins hreg)
    (fun q hq => (hld q (by rwa [flatMap_loadsEv σ pre hnl] at hq)).imp fun _ h =>
      ⟨h.1, h.2.imp_right (Or.imp_right Or.inr)⟩)
    (fun i hi => by obtain ⟨q, hq, _⟩ := hi; simp at hq)

end
end LeanVM.Guest.Functions
