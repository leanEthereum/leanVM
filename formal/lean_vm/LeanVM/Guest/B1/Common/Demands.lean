/-
  LeanVM.Guest.B1.Common.Demands

  Placed completeness with demands: a callee writes cells its caller owns (a sponge pointer into a
  record), so it names them and their words with its tree, and its caller picks its own words after.
-/

module

public import LeanVM.Guest.B1.Tables.FlatAtG
public import LeanVM.Guest.Budget.BoundedWalk
import LeanVM.Guest.Memory.GuestWf

/-!
# Demands

A callee that stores a pointer into its caller's buffer (a `frameAddr` of its frame, or of a
callee's, stored into a record the caller allocated) reads caller-owned cells whose words depend on
where its tree lies. `CompleteAtDem … Lin args Out T B` is `CompleteAtFBT` where the callee also
names, with its tree, the layout `Ldem` of those cells (its demand): the memory holds them, its
loads may read them, and `Out fp rets Lout Ldem` says where they lie and what they hold.

* `CompleteAtDem.ofFBT`, `CompleteAtDem.toFBT`: no demand.
* `KidDem`, `KidDem.at`, `atAllD`: a call whose words and results depend on the frame pointers before it
  and its own, read with its demand as a `Kid` (an entered call's demand joins its caller's words).
* `KidsDem`, `kidsDBound`: the entered calls complete with demands within their bounds.
* `completeAt_flatDem`: a flat function with frame runs (`completeAt_flatGRT`) whose callees have
  demands: its buffers' words chosen after the callees' demands, its own demand `Dem` on its caller.
* `completeAt_walkDem`: the same for any body that is not a loop, from its returning path, by a node
  of honest shape (`Budget.NodeHonest`).
* `CompleteAtLRDem`, `loop_stepDem`, `completeAt_ofLRDem`: a loop's iterations from one on (frames
  from `fp`, subtrees from `c`), one iteration on the rest, the loop entered; `loop_stepDemK` keeps the
  callees' and the rest's trees' predicate.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **`f` complete at every frame pointer `fp`, within `B` words, by a tree satisfying `T`, with a
demand**: the caller's words `Lin fp`, and the cells `Ldem` it writes in its caller's memory, named
with its tree (`Out fp rets Lout Ldem`). -/
def CompleteAtDem (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (f : FnId) (Lin : ℕ → Layout)
    (args : List E) (Out : ℕ → List E → Layout → Layout → Prop) (T : Reader → Tree → Prop) (B : ℕ) :
    Prop :=
  ∀ fp, ∃ (n : ℕ) (Lown : Layout) (rets : List E) (Lout Ldem : Layout), n ≤ B ∧
    Out fp rets Lout Ldem ∧ Within (Lout ++ Lown) fp n ∧ DisjL (Lout ++ Lown) ∧ ∀ rd, LowDef κ rd →
      MemL rd (Lout ++ Lown ++ Lin fp ++ Ldem) →
      RelAtInT coreProgram fs cert rd (fun i => RegionL (Lin fp) i ∨ RegionL Ldem i) (RegionL Lout) fp n
        f args rets (T rd)

/-- A layout's region joined with the empty layout's is the layout's. -/
theorem region_or_nil (L : Layout) : (fun i => RegionL L i ∨ RegionL ([] : Layout) i) = RegionL L := by
  funext i
  simp [RegionL]

/-- No demand. -/
theorem CompleteAtDem.ofFBT {κ : ℕ} {f : FnId} {Lin : ℕ → Layout} {args : List E}
    {Out : ℕ → List E → Layout → Prop} {T : Reader → Tree → Prop} {B : ℕ}
    (h : CompleteAtFBT fs cert κ f Lin args Out T B) :
    CompleteAtDem fs cert κ f Lin args (fun fp rets Lout Ldem => Out fp rets Lout ∧ Ldem = []) T B := by
  intro fp
  obtain ⟨n, Lown, rets, Lout, hn, ho, hw, hd, hr⟩ := h fp
  refine ⟨n, Lown, rets, Lout, [], hn, ⟨ho, rfl⟩, hw, hd, fun rd hl hm => ?_⟩
  rw [region_or_nil]
  exact hr rd hl (by simpa using hm)

/-- No demand, back. -/
theorem CompleteAtDem.toFBT {κ : ℕ} {f : FnId} {Lin : ℕ → Layout} {args : List E}
    {Out : ℕ → List E → Layout → Prop} {T : Reader → Tree → Prop} {B : ℕ}
    (h : CompleteAtDem fs cert κ f Lin args (fun fp rets Lout Ldem => Out fp rets Lout ∧ Ldem = []) T B) :
    CompleteAtFBT fs cert κ f Lin args Out T B := by
  intro fp
  obtain ⟨n, Lown, rets, Lout, Ldem, hn, ⟨ho, rfl⟩, hw, hd, hr⟩ := h fp
  refine ⟨n, Lown, rets, Lout, hn, ho, hw, hd, fun rd hl hm => ?_⟩
  have := hr rd hl (by simpa using hm)
  rwa [region_or_nil] at this

/-! ## Calls with demands -/

/-- A call whose arguments, words and results depend on the frame pointers before it and its own,
its results naming its demand. -/
structure KidDem where
  f : FnId
  taken : Bool
  args : List ℕ → List E
  Lin : List ℕ → Layout
  Out : List ℕ → List E → Layout → Layout → Prop

/-- The call placed at `p` after the frame pointers `pre`, with the demand `Ldem`: a `Kid` whose
words are its own and, when entered, its demand. -/
def KidDem.at (k : KidDem) (pre : List ℕ) (p : ℕ) (Ldem : Layout) : Kid :=
  ⟨k.f, k.taken, k.args pre, k.Lin (pre ++ [p]) ++ cond k.taken Ldem [],
    fun rets Lout => k.Out (pre ++ [p]) rets Lout Ldem⟩

/-- The calls placed at `fps` with the demands `dems`, after the frame pointers `pre`. -/
def atAllD : List ℕ → List KidDem → List ℕ → List Layout → List Kid
  | pre, k :: ks, p :: ps, d :: ds => k.at pre p d :: atAllD (pre ++ [p]) ks ps ds
  | _, _, _, _ => []

/-- The entered calls complete with demands within their bounds `Bs` (in order), by trees
satisfying `T`, at every prefix of frame pointers. -/
def KidsDem (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (T : Reader → Tree → Prop) :
    List KidDem → List ℕ → Prop
  | k :: ks, Bs => (k.taken = true → ∀ ps, CompleteAtDem fs cert κ k.f (fun p => k.Lin (ps ++ [p]))
      (k.args ps) (fun p => k.Out (ps ++ [p])) T (Bs.headD 0)) ∧ KidsDem fs cert κ T ks Bs.tail
  | [], _ => True

/-- The callees' words: an entered call's bound, a skipped call's frame. -/
def kidsDBound (fs : FnId → ℕ) : List KidDem → List ℕ → ℕ
  | k :: ks, Bs => (if k.taken then Bs.headD 0 else fs (tailKey k.f)) + kidsDBound fs ks Bs.tail
  | [], _ => 0

theorem regionL_append_eq (L L' : Layout) : RegionL (L ++ L') = fun i => RegionL L i ∨ RegionL L' i := by
  funext i
  simp only [RegionL, List.mem_append]
  exact propext ⟨fun ⟨q, hq, h⟩ => hq.imp (fun hq => ⟨q, hq, h⟩) fun hq => ⟨q, hq, h⟩,
    fun h => h.elim (fun ⟨q, hq, h⟩ => ⟨q, Or.inl hq, h⟩) fun ⟨q, hq, h⟩ => ⟨q, Or.inr hq, h⟩⟩

/-- **The callees with demands composed within their bounds** (`kidsFromInT_of_kidsGBT`): their
frame pointers `fps` and demands `dems` (a skipped call's empty), the total `N` at most
`kidsDBound fs ks Bs`. -/
theorem kidsFromInT_of_kidsDem (κ : ℕ) (T : Reader → Tree → Prop) : ∀ (pre : List ℕ) (ks : List KidDem)
    (Bs : List ℕ), KidsDem fs cert κ T ks Bs →
    ∀ b : ℕ, ∃ (N : ℕ) (L : Layout) (outs : List (List E × Layout)) (fps : List ℕ) (dems : List Layout),
      N ≤ kidsDBound fs ks Bs ∧ fps.length = ks.length ∧ dems.length = ks.length ∧ (∀ p ∈ fps, b ≤ p) ∧
      OutsOk (atAllD pre ks fps dems) outs ∧ Within L b N ∧ DisjL L ∧
      OutsIn (atAllD pre ks fps dems) outs L ∧
      ∀ (rd : Reader) (σ : Val) (cs : List Call) (R Dacc : ℕ → Prop),
        CallsMatch σ cs (atAllD pre ks fps dems) outs → LowDef κ rd → MemL rd L →
        MemL rd (Kid.lins (atAllD pre ks fps dems)) → RegionsOk R Dacc (atAllD pre ks fps dems) outs →
        KidsFromInT coreProgram fs cert rd σ R Dacc cs (ks.map fun _ => T rd) b N
          (fun i => Dacc i ∨ outRegion (atAllD pre ks fps dems) outs i)
  | _, [], _, _, b => ⟨0, [], [], [], [], le_rfl, rfl, rfl, fun _ h => by simp at h, trivial,
      fun _ h => by simp at h, disj_nil, trivial, fun rd σ cs R Dacc hc _ _ _ _ => by
      match cs, hc with
      | [], _ => exact ⟨rfl, fun i hi => hi.elim id fun h => h.elim⟩⟩
  | pre, k :: ks, Bs, hok, b => by
    by_cases ht : k.taken = true
    · obtain ⟨n, Lown, rets, Lout, Ldem, hnB, hout, hw, hd, hrel⟩ := hok.1 ht pre b
      obtain ⟨N, L, outs, fps, dems, hNB, hlen, hdlen, hge, ho, hW, hD, hI, hK⟩ :=
        kidsFromInT_of_kidsDem κ T (pre ++ [b]) ks Bs.tail hok.2 (b + n)
      refine ⟨n + N, Lout ++ Lown ++ L, (rets, Lout) :: outs, b :: fps, Ldem :: dems,
        by simp only [kidsDBound, ht, ↓reduceIte]; omega, by simp [hlen], by simp [hdlen],
        fun p hp => ?_, ⟨fun _ => hout, ho⟩, ?_, disj_append hd hD hw hW le_rfl,
        ⟨fun _ q hq => by simp [hq], hI.mono fun q hq => by simp [hq]⟩, ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact le_rfl
        · have := hge p hp; omega
      · rw [within_append]
        exact ⟨hw.mono le_rfl (by omega), hW.mono (by omega) (by omega)⟩
      · intro rd σ cs R Dacc hc hlow hL hLin hRg
        match cs, hc with
        | c :: cs, ⟨hf, hct, hcar, hc⟩ =>
          obtain ⟨hL1, hL2⟩ := Main.memL_append.mp hL
          simp only [atAllD, KidDem.at, Kid.lins, List.flatMap_cons, ht, Bool.cond_true] at hLin
          obtain ⟨hLk, hLs⟩ := Main.memL_append.mp hLin
          obtain ⟨hR1, hR2⟩ := hRg
          obtain ⟨ha, hr⟩ := hcar ht
          refine ⟨n, N, RegionL (k.Lin (pre ++ [b]) ++ Ldem), RegionL Lout, rfl,
            fun i hi => hR1 ht i (by simpa only [KidDem.at, ht, Bool.cond_true] using hi), ?_, ?_⟩
          · rw [hct]
            simp only [KidDem.at, ht, ↓reduceIte, List.map_cons, List.headD_cons]
            rw [hf, ha, hr, regionL_append_eq]
            exact hrel rd hlow (by simpa only [List.append_assoc] using Main.memL_append.mpr ⟨hL1, hLk⟩)
          · refine kidsFromInT_dend cs _ _ _ _ ?_ (hK rd σ cs R _ hc hlow hL2 hLs ?_)
            · intro i hi
              rcases hi with hi | ⟨_, hi⟩ | hi
              · exact Or.inl (Or.inl hi)
              · exact Or.inl (Or.inr ⟨by rw [hct]; exact ht, hi⟩)
              · exact Or.inr hi
            · simpa [hct, atAllD, KidDem.at, ht] using hR2
    · obtain ⟨N, L, outs, fps, dems, hNB, hlen, hdlen, hge, ho, hW, hD, hI, hK⟩ :=
        kidsFromInT_of_kidsDem κ T (pre ++ [b]) ks Bs.tail hok.2 (b + fs (tailKey k.f))
      refine ⟨fs (tailKey k.f) + N, L, ([], []) :: outs, b :: fps, [] :: dems,
        by simp only [kidsDBound, ht, Bool.false_eq_true, ↓reduceIte]; omega, by simp [hlen],
        by simp [hdlen], fun p hp => ?_,
        ⟨fun h => absurd h ht, ho⟩, hW.mono (by omega) (by omega), hD, ⟨fun h => absurd h ht, hI⟩, ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact le_rfl
        · have := hge p hp; omega
      intro rd σ cs R Dacc hc hlow hL hLin hRg
      match cs, hc with
      | c :: cs, ⟨hf, hct, _, hc⟩ =>
        simp only [atAllD, KidDem.at, Kid.lins, List.flatMap_cons] at hLin
        refine ⟨fs (tailKey k.f), N, fun _ => False, fun _ => False, rfl, fun _ h => h.elim, ?_, ?_⟩
        · have ht' : k.taken = false := by simpa using ht
          rw [hct]
          simp only [KidDem.at, ht', Bool.false_eq_true, ↓reduceIte]
          rw [hf]
          rfl
        · refine kidsFromInT_dend cs _ _ _ _ ?_ (hK rd σ cs R _ hc hlow hL (Main.memL_append.mp hLin).2 ?_)
          · intro i hi
            rcases hi with hi | ⟨h, _⟩ | hi
            · exact Or.inl (Or.inl hi)
            · exact absurd h ht
            · exact Or.inr hi
          · have := hRg.2
            simp only [hct, KidDem.at, ht, Bool.false_eq_true, false_and, or_false] at this ⊢
            exact this

theorem length_atAllD : ∀ (pre : List ℕ) (ks : List KidDem) (fps : List ℕ) (dems : List Layout),
    fps.length = ks.length → dems.length = ks.length → (atAllD pre ks fps dems).length = ks.length
  | _, [], _, _, _, _ => by simp [atAllD]
  | pre, _ :: ks, p :: ps, _ :: ds, h1, h2 => by
    simp only [atAllD, List.length_cons, Nat.add_right_cancel_iff]
    exact length_atAllD (pre ++ [p]) ks ps ds (by simpa using h1) (by simpa using h2)
  | _, _ :: _, [], _, h1, _ => by simp at h1
  | _, _ :: _, _ :: _, [], _, h2 => by simp at h2

/-! ## A flat function -/

/-- **A flat function with frame runs and callees with demands, complete, placed, by the node at
its valuation** (`completeAt_flatGRT` with demands): the callees' frame pointers `fps`, results
`outs` and demands `dems` chosen first, then its buffers' words `own`, its returns `rets` and its
own demand `Dem` on its caller; the callees' words and demands read from the caller's words, its own
demand, its runs, its buffers or earlier callees' returned layouts (`RegionsOk`). -/
theorem completeAt_flatDem {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = false) (κ : ℕ) (Lin : ℕ → Layout) (args : List E)
    {pre : List Stmt} {vs : List V} (hb : fn.body = pre ⧺ [.ret vs])
    (hst : pre.all Stmt.flat = true) (hnl : pre.all noLoadIte = true)
    (sizes : List ℕ) (Lret Lfr : ℕ → List ℕ → Layout)
    (hfw : ∀ fp fps, Within (Lret fp fps ++ Lfr fp fps) fp (fs f))
    (hfd : ∀ fp fps, DisjL (Lret fp fps ++ Lfr fp fps))
    (kids : ℕ → List KidDem) (Bs : List ℕ) (NB : ℕ) (T : Reader → Tree → Prop)
    (hkc : ∀ fp, KidsDem fs cert κ T (kids fp) Bs) (hkB : ∀ fp, kidsDBound fs (kids fp) Bs ≤ NB)
    (own : ℕ → List ℕ → List (List E × Layout) → List Layout → List (List E))
    (hown : ∀ fp fps outs dems, List.Forall₂ (fun c s => c.length ≤ s) (own fp fps outs dems) sizes)
    (rets : ℕ → List ℕ → List (List E × Layout) → List Layout → List E)
    (Dem : ℕ → List ℕ → List (List E × Layout) → List Layout → Layout)
    (Res : ℕ → List E → Layout → Layout → Prop)
    (Q : ℕ → List ℕ → Reader → Val → Prop)
    (hσ : ∀ fp (fps : List ℕ) (outs : List (List E × Layout)) (dems : List Layout),
      fps.length = (kids fp).length → dems.length = (kids fp).length →
      (∀ p ∈ fps, fp + fs f + sizes.sum ≤ p) → OutsOk (atAllD [] (kids fp) fps dems) outs →
      Res fp (rets fp fps outs dems) (Lret fp fps) (Dem fp fps outs dems) ∧
      ∀ rd, LowDef κ rd → MemL rd (Lret fp fps ++ Lfr fp fps) →
      MemL rd (bufL (fp + fs f) sizes (own fp fps outs dems)) → MemL rd (Lin fp) →
      MemL rd (Dem fp fps outs dems) → MemL rd (takenOuts (atAllD [] (kids fp) fps dems) outs) →
      MemL rd (Kid.lins (atAllD [] (kids fp) fps dems)) ∧
      RegionsOk (fun i => RegionL (Lin fp) i ∨ RegionL (Dem fp fps outs dems) i ∨
          RegionL (Lret fp fps ++ Lfr fp fps) i ∨ RegionL (bufL (fp + fs f) sizes (own fp fps outs dems)) i)
        (fun _ => False) (atAllD [] (kids fp) fps dems) outs ∧
      ∃ σ : Val, fn.params.map σ = args ∧ (∀ s ∈ pre, DispOk σ s) ∧
        Stmt.HoldsList (fun _ _ _ => True) rd σ fn.body False (fun r => r = rets fp fps outs dems) ∧
        (pre.filterMap Main.Stmt.allocSz).map (fun x => x.2.elim id fun s => logG (σ s)) = sizes ∧
        ((pre.filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
          (bases (fp + fs f) sizes).map (fun b => ofK (addressOfIndex b)) ∧
        (∀ q ∈ pre.filterMap Main.Stmt.addrS, σ q.1 = ofK (addressOfIndex (fp + cert f q.2))) ∧
        (∀ i, RegionL (Lret fp fps ++ Lfr fp fps) i →
          ∃ q ∈ runs (pre.flatMap (flEvs σ)), fp + cert f q.1 ≤ i ∧ i < fp + cert f q.1 + q.2) ∧
        CallsMatch σ (flatCalls pre σ) (atAllD [] (kids fp) fps dems) outs ∧
        (∀ q ∈ pre.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
          (RegionL (Lin fp) i ∨ RegionL (Dem fp fps outs dems) i ∨ RegionL (Lret fp fps ++ Lfr fp fps) i ∨
            RegionL (bufL (fp + fs f) sizes (own fp fps outs dems)) i ∨
            outRegion (atAllD [] (kids fp) fps dems) outs i)) ∧
        Q fp fps rd σ) :
    CompleteAtDem fs cert κ f Lin args Res
      (fun rd t ↦ ∃ fp fps σ ks, t = .node f σ sizes ks ∧ Q fp fps rd σ ∧
        KidsT (flatCalls pre σ) ((kids fp).map fun _ => T rd) ks)
      (fs f + sizes.sum + NB) := by
  intro fp
  obtain ⟨N, L, outs, fps, dems, hNB, hlen, hdlen, hge, ho, hW, hD, hI, hK⟩ :=
    kidsFromInT_of_kidsDem (fs := fs) (cert := cert) κ T [] (kids fp) Bs (hkc fp) (fp + fs f + sizes.sum)
  obtain ⟨hres, hσ⟩ := hσ fp fps outs dems hlen hdlen hge ho
  have hbw := bufL_within (fp + fs f) sizes _ (hown fp fps outs dems)
  have hwBL : Within (bufL (fp + fs f) sizes (own fp fps outs dems) ++ L) (fp + fs f) (sizes.sum + N) :=
    within_append.mpr ⟨hbw.mono le_rfl (by omega), hW.mono (by omega) (by omega)⟩
  have hdj := disj_append (hfd fp fps)
    (disj_append (bufL_disj _ _ _ (hown fp fps outs dems)) hD hbw hW le_rfl) (hfw fp fps) hwBL le_rfl
  refine ⟨fs f + sizes.sum + N, Lfr fp fps ++ (bufL (fp + fs f) sizes (own fp fps outs dems) ++ L),
    rets fp fps outs dems, Lret fp fps, Dem fp fps outs dems, by have := hkB fp; omega, hres, ?_,
    by simpa only [List.append_assoc] using hdj, fun rd hlow hm => ?_⟩
  · rw [← List.append_assoc, within_append]
    exact ⟨(hfw fp fps).mono le_rfl (by omega), hwBL.mono (by omega) (by omega)⟩
  obtain ⟨hm0, hDem⟩ := Main.memL_append.mp hm
  obtain ⟨hm1, hLin⟩ := Main.memL_append.mp hm0
  obtain ⟨hRet, hm2⟩ := Main.memL_append.mp hm1
  obtain ⟨hFr, hm3⟩ := Main.memL_append.mp hm2
  obtain ⟨hB, hLk⟩ := Main.memL_append.mp hm3
  have hto : MemL rd (takenOuts (atAllD [] (kids fp) fps dems) outs) :=
    fun q hq => hLk q (takenOuts_sub hI q hq)
  obtain ⟨hlins, hreg, σ, hp, hdo, hh, hsz, hbuf, haddr, hruns, hcm, hld, hQ⟩ :=
    hσ rd hlow (Main.memL_append.mpr ⟨hRet, hFr⟩) hB hLin hDem hto
  have hown' : ∀ i, RegionL (Lret fp fps ++ Lfr fp fps) i ∨
      RegionL (bufL (fp + fs f) sizes (own fp fps outs dems)) i →
      ownData cert fp (fp + fs f) f sizes (pre.flatMap (flEvs σ)) i := by
    rintro i (hi | hi)
    · exact Or.inr (hruns i hi)
    · exact Or.inl (bufL_region _ _ _ (hown fp fps outs dems) i hi)
  obtain ⟨t, ht, ks, rfl, hkT⟩ := relAtInT_flatA
    (R := fun i => RegionL (Lin fp) i ∨ RegionL (Dem fp fps outs dems) i) (D := RegionL (Lret fp fps))
    hf hl hb hst hp hdo hh hsz hbuf haddr _
    (kidsFromInT_mono (fun i h => by
      rcases h with h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (hown' i (Or.inl h))
      · exact Or.inr (hown' i (Or.inr h))) (hK rd σ _ _ _ hcm hlow hLk hlins hreg))
    (fun q hq => (hld q (by rwa [flatMap_loadsEv σ pre hnl] at hq)).imp fun _ h => ⟨h.1, by
      rcases h.2 with h | h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (Or.inl (hown' _ (Or.inl h)))
      · exact Or.inr (Or.inl (hown' _ (Or.inr h)))
      · exact Or.inr (Or.inr (Or.inr h))⟩)
    (fun i hi => Or.inl (hown' i (Or.inl ⟨_, (List.mem_append_left _ hi.choose_spec.1), hi.choose_spec.2⟩)))
  exact ⟨_, ht, fp, fps, σ, ks, rfl, hQ, hkT⟩

/-- **A function that is not a loop, with frame runs and callees with demands, complete, placed, by
a node of honest shape** (`completeAt_flatDem` on any body, `completeAt_walkOutDTBR` with demands):
the callees' frame pointers, results and demands chosen first, then its buffers' words `own`, its
returns `rets` and its demand `Dem`; on every memory holding them, a valuation satisfying its body
whose returning path places its buffers `sizes`, covers its runs `Lret ++ Lfr`, sets up the callees
and loads within the caller's words, its demand, its runs, its buffers or the callees' returned
layouts. -/
theorem completeAt_walkDem {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = false) (κ : ℕ) (Lin : ℕ → Layout) (args : List E)
    (sizes : List ℕ) (Lret Lfr : ℕ → List ℕ → Layout)
    (hfw : ∀ fp fps, Within (Lret fp fps ++ Lfr fp fps) fp (fs f))
    (hfd : ∀ fp fps, DisjL (Lret fp fps ++ Lfr fp fps))
    (kids : ℕ → List KidDem) (Bs : List ℕ) (NB : ℕ) (T : Reader → Tree → Prop)
    (hkc : ∀ fp, KidsDem fs cert κ T (kids fp) Bs) (hkB : ∀ fp, kidsDBound fs (kids fp) Bs ≤ NB)
    (own : ℕ → List ℕ → List (List E × Layout) → List Layout → List (List E))
    (hown : ∀ fp fps outs dems, List.Forall₂ (fun c s => c.length ≤ s) (own fp fps outs dems) sizes)
    (rets : ℕ → List ℕ → List (List E × Layout) → List Layout → List E)
    (Dem : ℕ → List ℕ → List (List E × Layout) → List Layout → Layout)
    (Res : ℕ → List E → Layout → Layout → Prop)
    (Q : ℕ → List ℕ → Reader → Val → Prop)
    (hσ : ∀ fp (fps : List ℕ) (outs : List (List E × Layout)) (dems : List Layout),
      fps.length = (kids fp).length → dems.length = (kids fp).length →
      (∀ p ∈ fps, fp + fs f + sizes.sum ≤ p) → OutsOk (atAllD [] (kids fp) fps dems) outs →
      Res fp (rets fp fps outs dems) (Lret fp fps) (Dem fp fps outs dems) ∧
      ∀ rd, LowDef κ rd → MemL rd (Lret fp fps ++ Lfr fp fps) →
      MemL rd (bufL (fp + fs f) sizes (own fp fps outs dems)) → MemL rd (Lin fp) →
      MemL rd (Dem fp fps outs dems) → MemL rd (takenOuts (atAllD [] (kids fp) fps dems) outs) →
      MemL rd (Kid.lins (atAllD [] (kids fp) fps dems)) ∧
      RegionsOk (fun i => RegionL (Lin fp) i ∨ RegionL (Dem fp fps outs dems) i ∨
          RegionL (Lret fp fps ++ Lfr fp fps) i ∨ RegionL (bufL (fp + fs f) sizes (own fp fps outs dems)) i)
        (fun _ => False) (atAllD [] (kids fp) fps dems) outs ∧
      ∃ (σ : Val) (C : CallRel), fn.params.map σ = args ∧
        Stmt.HoldsList C rd σ fn.body False (fun r => r = rets fp fps outs dems) ∧
        (∀ es vs, walk σ fn.body = .ret es vs →
          allocs σ es = sizes ∧
          (allocDsts es).map σ = (bases (fp + fs f) sizes).map (fun b => ofK (addressOfIndex b)) ∧
          (∀ q ∈ addrs es, σ q.1 = ofK (addressOfIndex (fp + cert f q.2))) ∧
          (∀ i, RegionL (Lret fp fps ++ Lfr fp fps) i →
            ∃ q ∈ runs es, fp + cert f q.1 ≤ i ∧ i < fp + cert f q.1 + q.2) ∧
          CallsMatch σ (calls es) (atAllD [] (kids fp) fps dems) outs ∧
          ∀ A ∈ loadAddrs σ es, ∃ i, A = addressOfIndex i ∧
            (RegionL (Lin fp) i ∨ RegionL (Dem fp fps outs dems) i ∨ RegionL (Lret fp fps ++ Lfr fp fps) i ∨
              RegionL (bufL (fp + fs f) sizes (own fp fps outs dems)) i ∨
              outRegion (atAllD [] (kids fp) fps dems) outs i)) ∧
        Q fp fps rd σ) :
    CompleteAtDem fs cert κ f Lin args Res
      (fun rd t ↦ ∃ fp fps, Budget.NodeHonest coreProgram f (Q fp fps rd) (fun σ ↦ calls (retEvs fn σ))
        (fun _ ↦ sizes) ((kids fp).map fun _ => T rd) t)
      (fs f + sizes.sum + NB) := by
  intro fp
  obtain ⟨N, L, outs, fps, dems, hNB, hlen, hdlen, hge, ho, hW, hD, hI, hK⟩ :=
    kidsFromInT_of_kidsDem (fs := fs) (cert := cert) κ T [] (kids fp) Bs (hkc fp) (fp + fs f + sizes.sum)
  obtain ⟨hres, hσ⟩ := hσ fp fps outs dems hlen hdlen hge ho
  have hbw := bufL_within (fp + fs f) sizes _ (hown fp fps outs dems)
  have hwBL : Within (bufL (fp + fs f) sizes (own fp fps outs dems) ++ L) (fp + fs f) (sizes.sum + N) :=
    within_append.mpr ⟨hbw.mono le_rfl (by omega), hW.mono (by omega) (by omega)⟩
  have hdj := disj_append (hfd fp fps)
    (disj_append (bufL_disj _ _ _ (hown fp fps outs dems)) hD hbw hW le_rfl) (hfw fp fps) hwBL le_rfl
  refine ⟨fs f + sizes.sum + N, Lfr fp fps ++ (bufL (fp + fs f) sizes (own fp fps outs dems) ++ L),
    rets fp fps outs dems, Lret fp fps, Dem fp fps outs dems, by have := hkB fp; omega, hres, ?_,
    by simpa only [List.append_assoc] using hdj, fun rd hlow hm => ?_⟩
  · rw [← List.append_assoc, within_append]
    exact ⟨(hfw fp fps).mono le_rfl (by omega), hwBL.mono (by omega) (by omega)⟩
  obtain ⟨hm0, hDem⟩ := Main.memL_append.mp hm
  obtain ⟨hm1, hLin⟩ := Main.memL_append.mp hm0
  obtain ⟨hRet, hm2⟩ := Main.memL_append.mp hm1
  obtain ⟨hFr, hm3⟩ := Main.memL_append.mp hm2
  obtain ⟨hB, hLk⟩ := Main.memL_append.mp hm3
  have hto : MemL rd (takenOuts (atAllD [] (kids fp) fps dems) outs) :=
    fun q hq => hLk q (takenOuts_sub hI q hq)
  obtain ⟨hlins, hreg, σ, C, hp, hh, hwk, hQ⟩ :=
    hσ rd hlow (Main.memL_append.mpr ⟨hRet, hFr⟩) hB hLin hDem hto
  have hsat := walk_sat (P := coreProgram) fn.body (coreProgram_wf fn (List.mem_of_find?_eq_some hf)) hh
  obtain ⟨es, vs, hw⟩ : ∃ es vs, walk σ fn.body = .ret es vs := by
    match walk σ fn.body, hsat with
    | .ret es vs, _ => exact ⟨es, vs, rfl⟩
    | .fall _, h => exact h.2.elim
    | .stuck, h => exact h.elim
  rw [hw] at hsat
  obtain ⟨hal, hbuf, haddr, hruns, hcm, hld⟩ := hwk es vs hw
  have hown' : ∀ i, RegionL (Lret fp fps ++ Lfr fp fps) i ∨
      RegionL (bufL (fp + fs f) sizes (own fp fps outs dems)) i →
      ownData cert fp (fp + fs f) f (allocs σ es) es i := by
    rintro i (hi | hi)
    · exact Or.inr (hruns i hi)
    · rw [hal]; exact Or.inl (bufL_region _ _ _ (hown fp fps outs dems) i hi)
  have hk : KidsFromInT coreProgram fs cert rd σ
      (fun i => (RegionL (Lin fp) i ∨ RegionL (Dem fp fps outs dems) i) ∨
        ownData cert fp (fp + fs f) f (allocs σ es) es i)
      (fun _ => False) (calls es) ((kids fp).map fun _ => T rd) (fp + fs f + sizes.sum) N
      (fun i => False ∨ outRegion (atAllD [] (kids fp) fps dems) outs i) := kidsFromInT_mono (fun i h => by
      rcases h with h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (hown' i (Or.inl h))
      · exact Or.inr (hown' i (Or.inr h))) (hK rd σ _ _ _ hcm hlow hLk hlins hreg)
  rw [← hal] at hk hbuf
  obtain ⟨t, ht, ks, rfl, hkT⟩ := relAtInWT_of_walk (P := coreProgram)
    (R := fun i => RegionL (Lin fp) i ∨ RegionL (Dem fp fps outs dems) i) (D := RegionL (Lret fp fps))
    (Dk := fun i => False ∨ outRegion (atAllD [] (kids fp) fps dems) outs i) coreProgram_wf hf (Or.inl hl) hp hw
    hsat.2 (fun e he => (hsat.1 e he).1) hbuf haddr _ hk
    (fun A hA => by
      obtain ⟨i, hi, h | h | h | h | h⟩ := hld A hA
      · exact ⟨i, hi, Or.inr (Or.inl (Or.inl h))⟩
      · exact ⟨i, hi, Or.inr (Or.inl (Or.inr h))⟩
      · exact ⟨i, hi, Or.inl (hown' i (Or.inl h))⟩
      · exact ⟨i, hi, Or.inl (hown' i (Or.inr h))⟩
      · exact ⟨i, hi, Or.inr (Or.inr (Or.inr h))⟩)
    (fun i ⟨q, hq, h⟩ => Or.inl (hown' i (Or.inl ⟨q, List.mem_append_left _ hq, h⟩)))
  rw [hal] at ht
  refine ⟨_, ht, fp, fps, σ, ks, rfl, hQ, fun fn' es' vs' hf' hw' => ?_, ?_, ?_⟩
  · rw [hf] at hf'
    cases hf'
    beta_reduce
    rw [retEvs_of_walk hw]
    rw [hw] at hw'
    cases hw'
    rfl
  · beta_reduce
    rw [retEvs_of_walk hw, callsMatch_length hcm, length_atAllD [] _ _ _ hlen hdlen, List.length_map]
  · beta_reduce
    rw [retEvs_of_walk hw]
    exact hkT

/-! ## Loops -/

/-- The layout `L` lies in the loop's frames `[fp, fp + B)` or its subtrees' words `[c, c + n)`. -/
def WithinLR (L : Layout) (fp B c n : ℕ) : Prop :=
  ∀ q ∈ L, (fp ≤ q.1 ∧ q.1 + q.2.length ≤ fp + B) ∨ (c ≤ q.1 ∧ q.1 + q.2.length ≤ c + n)

/-- **A loop's iterations from one on, complete with a demand**: their frames, `B` words, from every
`fp`, the rest of their subtrees, `n` words with `Bd (B + n)`, from every `c ≥ fp + B`; its returned
layout and its own words in either; the caller's words `Lin fp`. -/
def CompleteAtLRDem (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (f : FnId) (Lin : ℕ → Layout)
    (args : List E) (Out : ℕ → List E → Layout → Layout → Prop) (T : Reader → Tree → Prop)
    (B : ℕ) (Bd : ℕ → Prop) : Prop :=
  ∀ fp c, fp + B ≤ c → ∃ (n : ℕ) (Lown : Layout) (rets : List E) (Lout Ldem : Layout),
    Bd (B + n) ∧ Out fp rets Lout Ldem ∧ WithinLR (Lout ++ Lown) fp B c n ∧ DisjL (Lout ++ Lown) ∧
    ∀ rd, LowDef κ rd → MemL rd (Lout ++ Lown ++ Lin fp ++ Ldem) →
      RelAtInCT coreProgram fs cert rd (fun i => RegionL (Lin fp) i ∨ RegionL Ldem i) (RegionL Lout) fp c B n
        f args rets (T rd)

/-- **One iteration on the rest of the loop**: a loop iteration whose body is flat but its last call,
the tail call of `f` on `args'` entered iff `tk`; its frame at `fp`, the next at `fp + fs f`; its
callees `kids` (with demands) placed from `c`, after them the rest's subtrees; the rest complete
with a demand when entered (`htail`, its frames `Bt` words, its words `LinT` and results `OutT`, no
returns, at the next frame pointer),
the iteration's buffers' words, returns and demand chosen after the callees' and the rest's results
and demands, as in `completeAt_flatDem`; its tree the node at the valuation, its callees and the rest
on every walk of its body satisfying `T` (`KidsT`). -/
theorem loop_stepDemK {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = true) (κ : ℕ) (Lin : ℕ → Layout) (args : List E)
    {pre : List Stmt} {c0 : V} {args' : List V} {vs : List V}
    (hb : fn.body = pre ++ [.callIf c0 f args', .ret vs])
    (hst : pre.all Stmt.flat = true) (hnl : pre.all noLoadIte = true)
    (Lret Lfr : ℕ → List ℕ → Layout)
    (hfw : ∀ fp fps, Within (Lret fp fps ++ Lfr fp fps) fp (fs f))
    (hfd : ∀ fp fps, DisjL (Lret fp fps ++ Lfr fp fps))
    (kids : ℕ → List KidDem) (Bs : List ℕ) (NB : ℕ) (T : Reader → Tree → Prop)
    (hkc : ∀ fp, KidsDem fs cert κ T (kids fp) Bs) (hkB : ∀ fp, kidsDBound fs (kids fp) Bs ≤ NB)
    (tk : Bool) (argsT : ℕ → List ℕ → List (List E × Layout) → List Layout → List E)
    (LinT : ℕ → List ℕ → List (List E × Layout) → List Layout → ℕ → Layout)
    (OutT : ℕ → List E → Layout → Layout → Prop) (hOutT : ∀ fp r Lo Ld, OutT fp r Lo Ld → r = [])
    (Bt : ℕ) (BdT : ℕ → Prop)
    (htail : tk = true → ∀ fp fps outs dems, CompleteAtLRDem fs cert κ f (LinT fp fps outs dems)
      (argsT fp fps outs dems) OutT T Bt BdT)
    (Bd : ℕ → Prop)
    (hBd : ∀ x, (tk = true → BdT x) → (tk = false → x = fs (tailKey f)) → ∀ y ≤ NB, Bd (fs f + y + x))
    (rets : ℕ → List ℕ → List (List E × Layout) → List Layout → Layout × Layout → List E)
    (Dem : ℕ → List ℕ → List (List E × Layout) → List Layout → Layout × Layout → Layout)
    (Res : ℕ → List E → Layout → Layout → Prop)
    (Q : ℕ → List ℕ → Reader → Val → Prop)
    (hσ : ∀ fp (fps : List ℕ) (outs : List (List E × Layout)) (dems : List Layout)
        (rest : Layout × Layout),
      fps.length = (kids fp).length → dems.length = (kids fp).length →
      OutsOk (atAllD [] (kids fp) fps dems) outs →
      (tk = true → ∃ r, OutT (fp + fs f) r rest.1 rest.2) →
      Res fp (rets fp fps outs dems rest) (Lret fp fps ++ (if tk then rest.1 else []))
        (Dem fp fps outs dems rest) ∧
      ∀ rd, LowDef κ rd → MemL rd (Lret fp fps ++ Lfr fp fps) → MemL rd (Lin fp) →
      MemL rd (Dem fp fps outs dems rest) → MemL rd (takenOuts (atAllD [] (kids fp) fps dems) outs) →
      (tk = true → MemL rd rest.1) →
      MemL rd (Kid.lins (atAllD [] (kids fp) fps dems)) ∧
      (tk = true → MemL rd (LinT fp fps outs dems (fp + fs f) ++ rest.2)) ∧
      RegionsOk (fun i => RegionL (Lin fp) i ∨ RegionL (Dem fp fps outs dems rest) i ∨
          RegionL (Lret fp fps ++ Lfr fp fps) i)
        (fun _ => False) (atAllD [] (kids fp) fps dems) outs ∧
      (tk = true → ∀ i, RegionL (LinT fp fps outs dems (fp + fs f) ++ rest.2) i →
        RegionL (Lin fp) i ∨ RegionL (Dem fp fps outs dems rest) i ∨ RegionL (Lret fp fps ++ Lfr fp fps) i ∨
          outRegion (atAllD [] (kids fp) fps dems) outs i) ∧
      ∃ σ : Val, fn.params.map σ = args ∧ (∀ s ∈ pre, DispOk σ s) ∧
        Stmt.HoldsList (fun _ _ _ => True) rd σ fn.body False (fun r => r = rets fp fps outs dems rest) ∧
        (pre.filterMap Main.Stmt.allocSz) = [] ∧
        (∀ q ∈ pre.filterMap Main.Stmt.addrS, σ q.1 = ofK (addressOfIndex (fp + cert f q.2))) ∧
        (∀ i, RegionL (Lret fp fps ++ Lfr fp fps) i →
          ∃ q ∈ runs (pre.flatMap (flEvs σ)), fp + cert f q.1 ≤ i ∧ i < fp + cert f q.1 + q.2) ∧
        CallsMatch σ (flatCalls pre σ) (atAllD [] (kids fp) fps dems) outs ∧
        (σ c0 ≠ 0 ↔ tk = true) ∧ args'.map σ = argsT fp fps outs dems ∧
        (∀ q ∈ pre.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
          (RegionL (Lin fp) i ∨ RegionL (Dem fp fps outs dems rest) i ∨ RegionL (Lret fp fps ++ Lfr fp fps) i ∨
            outRegion (atAllD [] (kids fp) fps dems) outs i)) ∧
        Q fp fps rd σ) :
    CompleteAtLRDem fs cert κ f Lin args Res
      (fun rd t ↦ ∃ fp fps σ ks, Q fp fps rd σ ∧ t = .node f σ [] ks ∧ ∀ es vs', walk σ fn.body = .ret es vs' →
        KidsT (calls es) ((kids fp).map (fun _ => T rd) ++ [T rd]) ks ∧
          (calls es).length ≤ ((kids fp).map (fun _ => T rd) ++ [T rd]).length)
      (fs f + if tk then Bt else fs (tailKey f)) Bd := by
  obtain ⟨Bt', hBt'⟩ : ∃ x, x = if tk then Bt else fs (tailKey f) := ⟨_, rfl⟩
  rw [← hBt']
  intro fp c hc
  obtain ⟨N, L, outs, fps, dems, hNB, hlen, hdlen, -, ho, hW, hD, hI, hK⟩ :=
    kidsFromInT_of_kidsDem (fs := fs) (cert := cert) κ T [] (kids fp) Bs (hkc fp) c
  -- the rest of the loop, after the callees
  obtain ⟨m, Lt, rest, hOt, hnt, hWt, hDt, hRt⟩ : ∃ (m : ℕ) (Lt : Layout) (rest : Layout × Layout),
      (tk = true → (∃ r, OutT (fp + fs f) r rest.1 rest.2) ∧ BdT (Bt' + m)) ∧
      (tk = false → m = 0 ∧ rest = ([], [])) ∧
      WithinLR (rest.1 ++ Lt) (fp + fs f) Bt' (c + N) m ∧ DisjL (rest.1 ++ Lt) ∧
      ∀ rd, LowDef κ rd → MemL rd (rest.1 ++ Lt ++ LinT fp fps outs dems (fp + fs f) ++ rest.2) →
        tk = true → RelAtInCT coreProgram fs cert rd
          (fun i => RegionL (LinT fp fps outs dems (fp + fs f)) i ∨ RegionL rest.2 i) (RegionL rest.1)
          (fp + fs f) (c + N) Bt' m f (argsT fp fps outs dems) [] (T rd) := by
    cases tk
    · exact ⟨0, [], ([], []), fun h => absurd h (by simp), fun _ => ⟨rfl, rfl⟩, fun q hq => by simp at hq,
        disj_nil, fun _ _ _ h => absurd h (by simp)⟩
    · simp only [↓reduceIte] at hBt'
      subst hBt'
      obtain ⟨m, Lt, r, Lo, Ld, hBd', hO, hw, hd, hr⟩ :=
        htail rfl fp fps outs dems (fp + fs f) (c + N) (by omega)
      obtain rfl := hOutT _ _ _ _ hO
      exact ⟨m, Lt, (Lo, Ld), fun _ => ⟨⟨[], hO⟩, hBd'⟩, fun h => absurd h (by simp), hw, hd,
        fun rd hl hm _ => hr rd hl hm⟩
  have hif : (if tk then rest.1 else []) = rest.1 := by
    cases tk
    · rw [(hnt rfl).2]; rfl
    · rfl
  obtain ⟨hres, hσ⟩ := hσ fp fps outs dems rest hlen hdlen ho (fun h => (hOt h).1)
  have hBt0 : tk = false → Bt' = fs (tailKey f) := fun h => by rw [hBt', h]; rfl
  have hsep : ∀ q ∈ Lret fp fps ++ Lfr fp fps, ∀ q' ∈ rest.1 ++ Lt,
      q.1 + q.2.length ≤ q'.1 ∨ q'.1 + q'.2.length ≤ q.1 := fun q hq q' hq' => by
    have := hfw fp fps q hq
    rcases hWt q' hq' with h | h <;> omega
  have hsepL : ∀ q ∈ L, ∀ q' ∈ rest.1 ++ Lt, q.1 + q.2.length ≤ q'.1 ∨ q'.1 + q'.2.length ≤ q.1 :=
    fun q hq q' hq' => by
      have := hW q hq
      rcases hWt q' hq' with h | h <;> omega
  have hsepF : ∀ q ∈ Lret fp fps ++ Lfr fp fps, ∀ q' ∈ L ++ (rest.1 ++ Lt),
      q.1 + q.2.length ≤ q'.1 ∨ q'.1 + q'.2.length ≤ q.1 := fun q hq q' hq' => by
    rcases List.mem_append.mp hq' with h | h
    · have := hfw fp fps q hq; have := hW q' h; omega
    · exact hsep q hq q' h
  have hdj : DisjL (Lret fp fps ++ Lfr fp fps ++ (L ++ (rest.1 ++ Lt))) :=
    List.pairwise_append.mpr ⟨hfd fp fps, List.pairwise_append.mpr ⟨hD, hDt, hsepL⟩, hsepF⟩
  refine ⟨N + m, Lfr fp fps ++ L ++ Lt, rets fp fps outs dems rest, Lret fp fps ++ (if tk then rest.1 else []),
    Dem fp fps outs dems rest, ?_, hres, ?_, ?_, fun rd hlow hm => ?_⟩
  · have := hBd (Bt' + m) (fun h => (hOt h).2) (fun h => by simp [(hnt h).1, hBt0 h]) N
      (hNB.trans (hkB fp))
    rwa [show fs f + N + (Bt' + m) = fs f + Bt' + (N + m) by omega] at this
  · rw [hif]
    intro q hq
    simp only [List.mem_append] at hq
    rcases hq with (h | h) | (h | h) | h
    · have := hfw fp fps q (List.mem_append_left _ h); exact Or.inl ⟨by omega, by omega⟩
    · rcases hWt q (List.mem_append_left _ h) with h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
    · have := hfw fp fps q (List.mem_append_right _ h); exact Or.inl ⟨by omega, by omega⟩
    · have := hW q h; exact Or.inr ⟨by omega, by omega⟩
    · rcases hWt q (List.mem_append_right _ h) with h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
  · rw [hif]
    refine (List.Perm.pairwise ?_ hdj fun h => h.symm)
    simp only [List.append_assoc]
    refine List.Perm.append_left _ ?_
    have := (List.perm_append_comm (l₁ := Lfr fp fps ++ L) (l₂ := rest.1)).append_right Lt
    simpa only [List.append_assoc] using this
  -- the memory
  rw [hif] at hm
  obtain ⟨hm0, hDem⟩ := Main.memL_append.mp hm
  obtain ⟨hm1, hLin⟩ := Main.memL_append.mp hm0
  obtain ⟨hOut, hOwn⟩ := Main.memL_append.mp hm1
  obtain ⟨hRet, hR1⟩ := Main.memL_append.mp hOut
  obtain ⟨hFL, hLt⟩ := Main.memL_append.mp hOwn
  obtain ⟨hFr, hL⟩ := Main.memL_append.mp hFL
  have hto : MemL rd (takenOuts (atAllD [] (kids fp) fps dems) outs) :=
    fun q hq => hL q (takenOuts_sub hI q hq)
  obtain ⟨hlins, hLinT, hreg, hsub, σ, hp, hdo, hh, hsz, haddr, hruns, hcm, hc0, hargs, hld, hQ⟩ :=
    hσ rd hlow (Main.memL_append.mpr ⟨hRet, hFr⟩) hLin hDem hto (fun _ => hR1)
  -- the path
  have hst' : (pre ++ [Stmt.callIf c0 f args']).all Stmt.flat = true := by
    rw [List.all_append, hst]; rfl
  have hdo' : ∀ s ∈ pre ++ [Stmt.callIf c0 f args'], DispOk σ s := fun s hs => by
    rcases List.mem_append.mp hs with hs | hs
    · exact hdo s hs
    · rw [List.mem_singleton.mp hs]; trivial
  have hw : walk σ fn.body = .ret ((pre ++ [Stmt.callIf c0 f args']).flatMap (flEvs σ)) vs := by
    rw [hb, show pre ++ [Stmt.callIf c0 f args', .ret vs] = pre ++ [Stmt.callIf c0 f args'] ++ [.ret vs] by simp]
    exact walk_flat σ vs _ hst' hdo'
  obtain ⟨i1, i2, i3, i4, i5⟩ := flat_parts σ _ hst'
  have hsat := walk_sat (P := coreProgram) fn.body (coreProgram_wf fn (List.mem_of_find?_eq_some hf)) hh
  rw [hw] at hsat
  have hal : allocs σ ((pre ++ [Stmt.callIf c0 f args']).flatMap (flEvs σ)) = [] := by
    rw [i2, List.filterMap_append, hsz]; rfl
  have hald : allocDsts ((pre ++ [Stmt.callIf c0 f args']).flatMap (flEvs σ)) = [] := by
    rw [i1, List.filterMap_append, hsz]; rfl
  have hadd : addrs ((pre ++ [Stmt.callIf c0 f args']).flatMap (flEvs σ)) = pre.filterMap Main.Stmt.addrS := by
    rw [i3, List.filterMap_append]; exact List.append_nil _
  have hcalls : calls ((pre ++ [Stmt.callIf c0 f args']).flatMap (flEvs σ)) =
      flatCalls pre σ ++ [⟨f, args', [], decide (σ c0 ≠ 0)⟩] := by
    rw [i4, List.filterMap_append, List.map_append]; rfl
  have hloads : (pre ++ [Stmt.callIf c0 f args']).flatMap (loadsEv σ) = pre.filterMap Stmt.loadS := by
    rw [List.flatMap_append, flatMap_loadsEv σ pre hnl]; exact List.append_nil _
  have hrun : ∀ q ∈ runs (pre.flatMap (flEvs σ)),
      q ∈ runs ((pre ++ [Stmt.callIf c0 f args']).flatMap (flEvs σ)) := fun q hq => by
    rw [List.flatMap_append, runs, List.filterMap_append]
    exact List.mem_append_left _ hq
  have hown : ∀ i, RegionL (Lret fp fps ++ Lfr fp fps) i →
      ownData cert fp c f [] ((pre ++ [Stmt.callIf c0 f args']).flatMap (flEvs σ)) i := fun i hi => by
    obtain ⟨q, hq, h⟩ := hruns i hi
    exact Or.inr ⟨q, hrun q hq, h⟩
  have hdc : decide (σ c0 ≠ 0) = tk := Bool.eq_iff_iff.mpr (by rw [decide_eq_true_iff]; exact hc0)
  have hR1t : ∀ i, RegionL rest.1 i → decide (σ c0 ≠ 0) = true := fun i h => by
    rw [hdc]
    cases tk
    · rw [(hnt rfl).2] at h
      obtain ⟨_, hq, _⟩ := h
      simp at hq
    · rfl
  have h := relAtInWT_of_walk_loop (P := coreProgram) (fs := fs) (cert := cert) (σ := σ) (rd := rd)
    (R := fun i => RegionL (Lin fp) i ∨ RegionL (Dem fp fps outs dems rest) i)
    (D := RegionL (Lret fp fps ++ (if tk then rest.1 else [])))
    (Dk := fun i => False ∨ outRegion (atAllD [] (kids fp) fps dems) outs i)
    (Rt := if tk then fun i => RegionL (LinT fp fps outs dems (fp + fs f)) i ∨ RegionL rest.2 i
      else fun _ => False)
    (Dt := RegionL rest.1) (fp := fp) (c := c) (Bt := Bt') (m := m) (N := N)
    (Ts := (kids fp).map fun _ => T rd) (Tt := T rd)
    coreProgram_wf hf hl hp hw hsat.2 (fun e he => (hsat.1 e he).1) hcalls
    (by
      rw [hal, List.sum_nil, Nat.add_zero]
      dsimp only
      rw [hdc]
      cases tk
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨hBt0 rfl, (hnt rfl).1⟩
      · simp only [↓reduceIte]
        rw [hargs, List.map_nil]
        exact hRt rd hlow (by
          have := hLinT rfl
          obtain ⟨hA, hB⟩ := Main.memL_append.mp this
          exact Main.memL_append.mpr ⟨Main.memL_append.mpr ⟨Main.memL_append.mpr ⟨hR1, hLt⟩, hA⟩, hB⟩) rfl)
    (by rw [hald, hal]; rfl)
    (by rw [hadd]; exact haddr)
    (by rw [List.length_map, callsMatch_length hcm, length_atAllD [] _ _ _ hlen hdlen])
    (by
      rw [hal, List.sum_nil, Nat.add_zero]
      refine kidsFromInT_mono (fun i h => ?_) (hK rd σ _ _ _ hcm hlow hL hlins hreg)
      rcases h with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (hown i h))
    (fun i hi => by
      rw [hal]
      cases tk
      · simp only [Bool.false_eq_true, ↓reduceIte] at hi
      · simp only [↓reduceIte] at hi
        rcases hsub rfl i (by rw [regionL_append_eq]; exact hi) with h | h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inl (hown i h))
        · exact Or.inr (Or.inr (Or.inr h)))
    (fun A hA => by
      rw [i5, hloads] at hA
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hA
      obtain ⟨i, hi, h⟩ := hld q hq
      refine ⟨i, hi, ?_⟩
      rw [hal]
      rcases h with h | h | h | h
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inl (hown i h)
      · exact Or.inr (Or.inr (Or.inl (Or.inr h))))
    (fun i hi => by
      rw [hif, regionL_append_eq] at hi
      rw [hal]
      rcases hi with ⟨q, hq, h⟩ | h
      · exact Or.inl (hown i ⟨q, List.mem_append_left _ hq, h⟩)
      · exact Or.inr (Or.inr ⟨hR1t i h, h⟩))
  rw [hal, List.sum_nil, Nat.zero_add] at h
  obtain ⟨t, ht, ks, rfl, hk⟩ := h
  refine ⟨_, ht, fp, fps, σ, ks, hQ, rfl, fun es' vs' hw' => ?_⟩
  rw [hw] at hw'
  injection hw' with he
  subst he
  refine ⟨hk, ?_⟩
  rw [hcalls, List.length_append, List.length_append, List.length_map, callsMatch_length hcm,
    length_atAllD [] _ _ _ hlen hdlen]
  exact le_rfl

/-- `CompleteAtLRDem` for trees weaker on the valid ones. -/
theorem CompleteAtLRDem.monoV {κ : ℕ} {f : FnId} {Lin : ℕ → Layout} {args : List E}
    {Out : ℕ → List E → Layout → Layout → Prop} {T T' : Reader → Tree → Prop} {B : ℕ} {Bd : ℕ → Prop}
    (h : CompleteAtLRDem fs cert κ f Lin args Out T B Bd)
    (hT : ∀ rd t rets, t.Valid coreProgram rd args rets → T rd t → T' rd t) :
    CompleteAtLRDem fs cert κ f Lin args Out T' B Bd := fun fp c hc =>
  let ⟨n, Lown, rets, Lout, Ldem, hn, ho, hw, hd, hr⟩ := h fp c hc
  ⟨n, Lown, rets, Lout, Ldem, hn, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ht, hTt⟩ := hr rd hl hm
    ⟨t, ht, hT rd t rets ht.2.1 hTt⟩⟩

/-- **One iteration on the rest of the loop** (`loop_stepDemK`), its tree the node at the valuation. -/
theorem loop_stepDem {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = true) (κ : ℕ) (Lin : ℕ → Layout) (args : List E)
    {pre : List Stmt} {c0 : V} {args' : List V} {vs : List V}
    (hb : fn.body = pre ++ [.callIf c0 f args', .ret vs])
    (hst : pre.all Stmt.flat = true) (hnl : pre.all noLoadIte = true)
    (Lret Lfr : ℕ → List ℕ → Layout)
    (hfw : ∀ fp fps, Within (Lret fp fps ++ Lfr fp fps) fp (fs f))
    (hfd : ∀ fp fps, DisjL (Lret fp fps ++ Lfr fp fps))
    (kids : ℕ → List KidDem) (Bs : List ℕ) (NB : ℕ) (T : Reader → Tree → Prop)
    (hkc : ∀ fp, KidsDem fs cert κ T (kids fp) Bs) (hkB : ∀ fp, kidsDBound fs (kids fp) Bs ≤ NB)
    (tk : Bool) (argsT : ℕ → List ℕ → List (List E × Layout) → List Layout → List E)
    (LinT : ℕ → List ℕ → List (List E × Layout) → List Layout → ℕ → Layout)
    (OutT : ℕ → List E → Layout → Layout → Prop) (hOutT : ∀ fp r Lo Ld, OutT fp r Lo Ld → r = [])
    (Bt : ℕ) (BdT : ℕ → Prop)
    (htail : tk = true → ∀ fp fps outs dems, CompleteAtLRDem fs cert κ f (LinT fp fps outs dems)
      (argsT fp fps outs dems) OutT T Bt BdT)
    (Bd : ℕ → Prop)
    (hBd : ∀ x, (tk = true → BdT x) → (tk = false → x = fs (tailKey f)) → ∀ y ≤ NB, Bd (fs f + y + x))
    (rets : ℕ → List ℕ → List (List E × Layout) → List Layout → Layout × Layout → List E)
    (Dem : ℕ → List ℕ → List (List E × Layout) → List Layout → Layout × Layout → Layout)
    (Res : ℕ → List E → Layout → Layout → Prop)
    (Q : ℕ → List ℕ → Reader → Val → Prop)
    (hσ : ∀ fp (fps : List ℕ) (outs : List (List E × Layout)) (dems : List Layout)
        (rest : Layout × Layout),
      fps.length = (kids fp).length → dems.length = (kids fp).length →
      OutsOk (atAllD [] (kids fp) fps dems) outs →
      (tk = true → ∃ r, OutT (fp + fs f) r rest.1 rest.2) →
      Res fp (rets fp fps outs dems rest) (Lret fp fps ++ (if tk then rest.1 else []))
        (Dem fp fps outs dems rest) ∧
      ∀ rd, LowDef κ rd → MemL rd (Lret fp fps ++ Lfr fp fps) → MemL rd (Lin fp) →
      MemL rd (Dem fp fps outs dems rest) → MemL rd (takenOuts (atAllD [] (kids fp) fps dems) outs) →
      (tk = true → MemL rd rest.1) →
      MemL rd (Kid.lins (atAllD [] (kids fp) fps dems)) ∧
      (tk = true → MemL rd (LinT fp fps outs dems (fp + fs f) ++ rest.2)) ∧
      RegionsOk (fun i => RegionL (Lin fp) i ∨ RegionL (Dem fp fps outs dems rest) i ∨
          RegionL (Lret fp fps ++ Lfr fp fps) i)
        (fun _ => False) (atAllD [] (kids fp) fps dems) outs ∧
      (tk = true → ∀ i, RegionL (LinT fp fps outs dems (fp + fs f) ++ rest.2) i →
        RegionL (Lin fp) i ∨ RegionL (Dem fp fps outs dems rest) i ∨ RegionL (Lret fp fps ++ Lfr fp fps) i ∨
          outRegion (atAllD [] (kids fp) fps dems) outs i) ∧
      ∃ σ : Val, fn.params.map σ = args ∧ (∀ s ∈ pre, DispOk σ s) ∧
        Stmt.HoldsList (fun _ _ _ => True) rd σ fn.body False (fun r => r = rets fp fps outs dems rest) ∧
        (pre.filterMap Main.Stmt.allocSz) = [] ∧
        (∀ q ∈ pre.filterMap Main.Stmt.addrS, σ q.1 = ofK (addressOfIndex (fp + cert f q.2))) ∧
        (∀ i, RegionL (Lret fp fps ++ Lfr fp fps) i →
          ∃ q ∈ runs (pre.flatMap (flEvs σ)), fp + cert f q.1 ≤ i ∧ i < fp + cert f q.1 + q.2) ∧
        CallsMatch σ (flatCalls pre σ) (atAllD [] (kids fp) fps dems) outs ∧
        (σ c0 ≠ 0 ↔ tk = true) ∧ args'.map σ = argsT fp fps outs dems ∧
        (∀ q ∈ pre.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
          (RegionL (Lin fp) i ∨ RegionL (Dem fp fps outs dems rest) i ∨ RegionL (Lret fp fps ++ Lfr fp fps) i ∨
            outRegion (atAllD [] (kids fp) fps dems) outs i)) ∧
        Q fp fps rd σ) :
    CompleteAtLRDem fs cert κ f Lin args Res
      (fun rd t ↦ ∃ fp fps σ ks, Q fp fps rd σ ∧ t = .node f σ [] ks)
      (fs f + if tk then Bt else fs (tailKey f)) Bd :=
  (loop_stepDemK hf hl κ Lin args hb hst hnl Lret Lfr hfw hfd kids Bs NB T hkc hkB tk argsT LinT OutT hOutT Bt BdT
    htail Bd hBd rets Dem Res Q hσ).monoV fun _ _ _ _ ⟨fp, fps, σ, ks, hQ, ht, _⟩ => ⟨fp, fps, σ, ks, hQ, ht⟩

/-- **The loop entered**: its iterations' frames from the frame pointer, their subtrees right
after. -/
theorem completeAt_ofLRDem {κ : ℕ} {f : FnId} {Lin : ℕ → Layout} {args : List E}
    {Out : ℕ → List E → Layout → Layout → Prop} {T : Reader → Tree → Prop} {Bl : ℕ} {Bd : ℕ → Prop}
    {B : ℕ} (h : CompleteAtLRDem fs cert κ f Lin args Out T Bl Bd) (hB : ∀ x, Bd x → x ≤ B) :
    CompleteAtDem fs cert κ f Lin args Out T B := by
  intro fp
  obtain ⟨n, Lown, rets, Lout, Ldem, hn, ho, hw, hd, hr⟩ := h fp (fp + Bl) le_rfl
  refine ⟨Bl + n, Lown, rets, Lout, Ldem, hB _ hn, ho, fun q hq => ?_, hd,
    fun rd hlow hm => (hr rd hlow hm).relAtInT⟩
  rcases hw q hq with h | h <;> omega

end
end LeanVM.Guest.B1
