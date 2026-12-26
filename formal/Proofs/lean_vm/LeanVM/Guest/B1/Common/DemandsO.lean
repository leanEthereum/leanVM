/-
  LeanVM.Guest.B1.Common.DemandsO

  Demands with callees that read their earlier siblings' results, and functions that return their
  callees' layouts.
-/

module

public import LeanVM.Guest.B1.Common.Demands
import LeanVM.Guest.Memory.GuestWf

/-!
# Demands, the callees' results passed on

`Demands`' composition gives each callee words fixed by the frame pointers before it, and returns
its caller's own frame runs only. A chain of calls that hands a state on through a run in a
callee's tree (a callee stores the pointer to its run in its caller's buffer, the next callee reads
the run) needs both: `KidO` is `KidDem` whose words also depend on the earlier callees' results and
demands, and the lemmas here return the entered callees' layouts with the caller's frame runs.

* `KidO`, `KidO.at`, `atAllO`, `KidsDemO`, `kidsOBound`: as `KidDem`, `KidDem.at`, `atAllD`,
  `KidsDem`, `kidsDBound`, a callee's words read from the results `po` and demands `pd` before it.
* `kidsFromInT_of_kidsDemO`: the callees composed, their returned layouts (`takenOuts`) apart.
* `completeAt_flatDemO`, `completeAt_walkDemO`, `loop_stepDemO`: `completeAt_flatDem`,
  the walk of a function that is not a loop and `loop_stepDem`, returning the entered callees' layouts after the frame
  runs (and, for `completeAt_walkDemO`, the buffers it returns).
* `loop_stepDemOK`: `loop_stepDemO` keeping the callees' and the rest's trees' predicate, as
  `loop_stepDemK`.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Core LeanVM.Core.Memory LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- A call whose arguments depend on the frame pointers before it, whose words depend on them, its
own and the earlier calls' results and demands, its results naming its demand. -/
structure KidO where
  f : FnId
  taken : Bool
  args : List ℕ → List E
  Lin : List ℕ → List (List E × Layout) → List Layout → Layout
  Out : List ℕ → List E → Layout → Layout → Prop

/-- The call placed at `p` after the frame pointers `pre`, the results `po` and the demands `pd`,
with the demand `Ldem`. -/
def KidO.at (k : KidO) (pre : List ℕ) (po : List (List E × Layout)) (pd : List Layout) (p : ℕ)
    (Ldem : Layout) : Kid :=
  ⟨k.f, k.taken, k.args pre, k.Lin (pre ++ [p]) po pd ++ Ldem, fun rets Lout => k.Out (pre ++ [p]) rets Lout Ldem⟩

/-- The calls placed at `fps` with the results `outs` and the demands `dems`, after `pre`, `po`,
`pd`. -/
def atAllO : List ℕ → List (List E × Layout) → List Layout → List KidO → List ℕ →
    List (List E × Layout) → List Layout → List Kid
  | pre, po, pd, k :: ks, p :: ps, o :: os, d :: ds =>
    k.at pre po pd p d :: atAllO (pre ++ [p]) (po ++ [o]) (pd ++ [d]) ks ps os ds
  | _, _, _, _, _, _, _ => []

/-- The entered calls complete with demands within their bounds `Bs` (in order), by trees
satisfying `T`, at every prefix of frame pointers, results and demands. -/
def KidsDemO (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (T : Reader → Tree → Prop) :
    List KidO → List ℕ → Prop
  | k :: ks, Bs => (k.taken = true → ∀ ps os ds, CompleteAtDem fs cert κ k.f
      (fun p => k.Lin (ps ++ [p]) os ds) (k.args ps) (fun p => k.Out (ps ++ [p])) T (Bs.headD 0)) ∧
      KidsDemO fs cert κ T ks Bs.tail
  | [], _ => True

/-- The callees' words: an entered call's bound, a skipped call's frame. -/
def kidsOBound (fs : FnId → ℕ) : List KidO → List ℕ → ℕ
  | k :: ks, Bs => (if k.taken then Bs.headD 0 else fs (tailKey k.f)) + kidsOBound fs ks Bs.tail
  | [], _ => 0

/-- A skipped call returns nothing and demands nothing. -/
def SkipNil : List KidO → List (List E × Layout) → List Layout → Prop
  | k :: ks, o :: os, d :: ds => (k.taken = false → o = ([], []) ∧ d = []) ∧ SkipNil ks os ds
  | _, _, _ => True

theorem length_atAllO : ∀ (pre : List ℕ) (po : List (List E × Layout)) (pd : List Layout) (ks : List KidO)
    (fps : List ℕ) (outs : List (List E × Layout)) (dems : List Layout),
    fps.length = ks.length → outs.length = ks.length → dems.length = ks.length →
    (atAllO pre po pd ks fps outs dems).length = ks.length
  | _, _, _, [], _, _, _, _, _, _ => by simp [atAllO]
  | pre, po, pd, _ :: ks, p :: ps, o :: os, d :: ds, h1, h2, h3 => by
    simp only [atAllO, List.length_cons, Nat.add_right_cancel_iff]
    exact length_atAllO _ _ _ ks ps os ds (by simpa using h1) (by simpa using h2) (by simpa using h3)
  | _, _, _, _ :: _, [], _, _, h1, _, _ => by simp at h1
  | _, _, _, _ :: _, _ :: _, [], _, _, h2, _ => by simp at h2
  | _, _, _, _ :: _, _ :: _, _ :: _, [], _, _, h3 => by simp at h3

/-! ## Layouts -/

theorem memL_sub {rd : Reader} {L L' : Layout} (h : MemL rd L) (hs : ∀ q ∈ L', q ∈ L) : MemL rd L' :=
  fun q hq => h q (hs q hq)

theorem regionL_left {L L' : Layout} {i : ℕ} (h : RegionL L i) : RegionL (L ++ L') i :=
  let ⟨q, hq, h⟩ := h
  ⟨q, List.mem_append_left _ hq, h⟩

/-- The entered callees' returned layouts lie in their out region. -/
theorem regionL_takenOuts : ∀ {ks : List Kid} {outs : List (List E × Layout)} {i : ℕ},
    RegionL (takenOuts ks outs) i → outRegion ks outs i
  | k :: ks, o :: os, i, h => by
    rw [takenOuts, regionL_append_eq] at h
    rcases h with h | h
    · by_cases ht : k.taken = true
      · rw [ite_eq_left ht] at h
        exact Or.inl ⟨ht, h⟩
      · rw [ite_eq_right ht] at h
        obtain ⟨_, hq, _⟩ := h
        simp at hq
    · exact Or.inr (regionL_takenOuts h)
  | [], _, _, h => by obtain ⟨_, hq, _⟩ := h; simp [takenOuts] at hq
  | _ :: _, [], _, h => by obtain ⟨_, hq, _⟩ := h; simp [takenOuts] at hq

/-- Pairwise disjoint layouts stay so in any order. -/
theorem DisjL.perm {L L' : Layout} (h : DisjL L) (hp : L.Perm L') : DisjL L' :=
  hp.pairwise h fun h => h.symm

theorem Within.of_mem {L L' : Layout} {b n : ℕ} (h : Within L b n) (hs : ∀ q ∈ L', q ∈ L) : Within L' b n :=
  fun q hq => h q (hs q hq)

/-- `CompleteAtDem` for weaker trees and a larger bound. -/
theorem CompleteAtDem.mono {κ : ℕ} {f : FnId} {Lin : ℕ → Layout} {args : List E}
    {Out : ℕ → List E → Layout → Layout → Prop} {T T' : Reader → Tree → Prop} {B B' : ℕ}
    (h : CompleteAtDem fs cert κ f Lin args Out T B) (hT : ∀ rd t, T rd t → T' rd t) (hB : B ≤ B') :
    CompleteAtDem fs cert κ f Lin args Out T' B' := fun fp =>
  let ⟨n, Lown, rets, Lout, Ldem, hn, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, Ldem, hn.trans hB, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ht, hTt⟩ := hr rd hl hm
    ⟨t, ht, hT rd t hTt⟩⟩

/-- `CompleteAtLRDem` for weaker trees and word predicates. -/
theorem CompleteAtLRDem.mono {κ : ℕ} {f : FnId} {Lin : ℕ → Layout} {args : List E}
    {Out : ℕ → List E → Layout → Layout → Prop} {T T' : Reader → Tree → Prop} {B : ℕ}
    {Bd Bd' : ℕ → Prop} (h : CompleteAtLRDem fs cert κ f Lin args Out T B Bd)
    (hT : ∀ rd t, T rd t → T' rd t) (hB : ∀ x, Bd x → Bd' x) :
    CompleteAtLRDem fs cert κ f Lin args Out T' B Bd' := fun fp c hc =>
  let ⟨n, Lown, rets, Lout, Ldem, hn, ho, hw, hd, hr⟩ := h fp c hc
  ⟨n, Lown, rets, Lout, Ldem, hB _ hn, ho, hw, hd, fun rd hl hm =>
    let ⟨t, ht, hTt⟩ := hr rd hl hm
    ⟨t, ht, hT rd t hTt⟩⟩

/-! ## The callees -/

/-- **The callees with demands composed within their bounds** (`kidsFromInT_of_kidsDem`): their
frame pointers `fps`, results `outs` and demands `dems` (a skipped call's empty), the total `N` at
most `kidsOBound fs ks Bs`, their layouts the returned ones (`takenOuts`) and the rest `Lw`. -/
theorem kidsFromInT_of_kidsDemO (κ : ℕ) (T : Reader → Tree → Prop) : ∀ (pre : List ℕ)
    (po : List (List E × Layout)) (pd : List Layout) (ks : List KidO) (Bs : List ℕ),
    KidsDemO fs cert κ T ks Bs →
    ∀ b : ℕ, ∃ (N : ℕ) (Lw : Layout) (outs : List (List E × Layout)) (fps : List ℕ) (dems : List Layout),
      N ≤ kidsOBound fs ks Bs ∧ fps.length = ks.length ∧ outs.length = ks.length ∧
      dems.length = ks.length ∧ (∀ p ∈ fps, b ≤ p) ∧
      OutsOk (atAllO pre po pd ks fps outs dems) outs ∧ SkipNil ks outs dems ∧
      Within (takenOuts (atAllO pre po pd ks fps outs dems) outs ++ Lw) b N ∧
      DisjL (takenOuts (atAllO pre po pd ks fps outs dems) outs ++ Lw) ∧
      ∀ (rd : Reader) (σ : Val) (cs : List Call) (R Dacc : ℕ → Prop),
        CallsMatch σ cs (atAllO pre po pd ks fps outs dems) outs → LowDef κ rd →
        MemL rd (takenOuts (atAllO pre po pd ks fps outs dems) outs ++ Lw) →
        MemL rd (Kid.lins (atAllO pre po pd ks fps outs dems)) →
        RegionsOk R Dacc (atAllO pre po pd ks fps outs dems) outs →
        KidsFromInT coreProgram fs cert rd σ R Dacc cs (ks.map fun _ => T rd) b N
          (fun i => Dacc i ∨ outRegion (atAllO pre po pd ks fps outs dems) outs i)
  | _, _, _, [], _, _, b => ⟨0, [], [], [], [], le_rfl, rfl, rfl, rfl, fun _ h => by simp at h, trivial,
      trivial, fun _ h => by simp [atAllO, takenOuts] at h, by simp [atAllO, takenOuts, disj_nil],
      fun rd σ cs R Dacc hc _ _ _ _ => by
      match cs, hc with
      | [], _ => exact ⟨rfl, fun i hi => hi.elim id fun h => h.elim⟩⟩
  | pre, po, pd, k :: ks, Bs, hok, b => by
    by_cases ht : k.taken = true
    · obtain ⟨n, Lown, rets, Lout, Ldem, hnB, hout, hw, hd, hrel⟩ := hok.1 ht pre po pd b
      obtain ⟨N, Lw, outs, fps, dems, hNB, hlen, holen, hdlen, hge, ho, hsk, hW, hD, hK⟩ :=
        kidsFromInT_of_kidsDemO κ T (pre ++ [b]) (po ++ [(rets, Lout)]) (pd ++ [Ldem]) ks Bs.tail hok.2 (b + n)
      have hto : takenOuts (atAllO pre po pd (k :: ks) (b :: fps) ((rets, Lout) :: outs) (Ldem :: dems))
          ((rets, Lout) :: outs) =
          Lout ++ takenOuts (atAllO (pre ++ [b]) (po ++ [(rets, Lout)]) (pd ++ [Ldem]) ks fps outs dems) outs := by
        simp only [atAllO, takenOuts, KidO.at, ht, ↓reduceIte]
      refine ⟨n + N, Lown ++ Lw, (rets, Lout) :: outs, b :: fps, Ldem :: dems,
        by simp only [kidsOBound, ht, ↓reduceIte]; omega, by simp [hlen], by simp [holen], by simp [hdlen],
        fun p hp => ?_, ⟨fun _ => hout, ho⟩, ⟨fun h => absurd h (by simp [ht]), hsk⟩, ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact le_rfl
        · have := hge p hp; omega
      · rw [hto]
        intro q hq
        simp only [List.mem_append] at hq
        rcases hq with (h | h) | (h | h)
        · have := hw q (List.mem_append_left _ h); omega
        · have := hW q (List.mem_append_left _ h); omega
        · have := hw q (List.mem_append_right _ h); omega
        · have := hW q (List.mem_append_right _ h); omega
      · rw [hto]
        refine (disj_append hd hD hw hW le_rfl).perm ?_
        classical
        exact List.perm_iff_count.mpr fun a => by simp only [List.count_append]; omega
      · intro rd σ cs R Dacc hc hlow hL hLin hRg
        rw [hto] at hL
        match cs, hc with
        | c :: cs, ⟨hf, hct, hcar, hc⟩ =>
          simp only [atAllO, KidO.at, Kid.lins, List.flatMap_cons] at hLin
          obtain ⟨hLk, hLs⟩ := Main.memL_append.mp hLin
          obtain ⟨hR1, hR2⟩ := hRg
          obtain ⟨ha, hr⟩ := hcar ht
          refine ⟨n, N, RegionL (k.Lin (pre ++ [b]) po pd ++ Ldem), RegionL Lout, rfl, hR1 ht, ?_, ?_⟩
          · rw [hct]
            simp only [KidO.at, ht, ↓reduceIte, List.map_cons, List.headD_cons]
            rw [hf, ha, hr, regionL_append_eq]
            refine hrel rd hlow (memL_sub (Main.memL_append.mpr ⟨hL, hLk⟩) fun q hq => ?_)
            simp only [List.mem_append] at hq ⊢
            tauto
          · refine kidsFromInT_dend cs _ _ _ _ ?_ (hK rd σ cs R _ hc hlow
              (memL_sub hL fun q hq => by simp only [List.mem_append] at hq ⊢; tauto) hLs ?_)
            · intro i hi
              rcases hi with hi | ⟨_, hi⟩ | hi
              · exact Or.inl (Or.inl hi)
              · exact Or.inl (Or.inr ⟨by rw [hct]; exact ht, hi⟩)
              · exact Or.inr hi
            · simpa [hct, atAllO, KidO.at] using hR2
    · obtain ⟨N, Lw, outs, fps, dems, hNB, hlen, holen, hdlen, hge, ho, hsk, hW, hD, hK⟩ :=
        kidsFromInT_of_kidsDemO κ T (pre ++ [b]) (po ++ [([], [])]) (pd ++ [[]]) ks Bs.tail hok.2
          (b + fs (tailKey k.f))
      have hto : takenOuts (atAllO pre po pd (k :: ks) (b :: fps) (([], []) :: outs) ([] :: dems))
          (([], []) :: outs) =
          takenOuts (atAllO (pre ++ [b]) (po ++ [([], [])]) (pd ++ [[]]) ks fps outs dems) outs := by
        simp only [atAllO, takenOuts, KidO.at, ht, Bool.false_eq_true, ↓reduceIte, List.nil_append]
      refine ⟨fs (tailKey k.f) + N, Lw, ([], []) :: outs, b :: fps, [] :: dems,
        by simp only [kidsOBound, ht, Bool.false_eq_true, ↓reduceIte]; omega, by simp [hlen],
        by simp [holen], by simp [hdlen], fun p hp => ?_, ⟨fun h => absurd h ht, ho⟩,
        ⟨fun _ => ⟨rfl, rfl⟩, hsk⟩,
        by rw [hto]; exact hW.mono (by omega) (by omega), by rw [hto]; exact hD, ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact le_rfl
        · have := hge p hp; omega
      intro rd σ cs R Dacc hc hlow hL hLin hRg
      rw [hto] at hL
      match cs, hc with
      | c :: cs, ⟨hf, hct, _, hc⟩ =>
        simp only [atAllO, KidO.at, Kid.lins, List.flatMap_cons] at hLin
        refine ⟨fs (tailKey k.f), N, fun _ => False, fun _ => False, rfl, fun _ h => h.elim, ?_, ?_⟩
        · have ht' : k.taken = false := by simpa using ht
          rw [hct]
          simp only [KidO.at, ht', Bool.false_eq_true, ↓reduceIte]
          rw [hf]
          rfl
        · refine kidsFromInT_dend cs _ _ _ _ ?_ (hK rd σ cs R _ hc hlow hL (Main.memL_append.mp hLin).2 ?_)
          · intro i hi
            rcases hi with hi | ⟨h, _⟩ | hi
            · exact Or.inl (Or.inl hi)
            · exact absurd h ht
            · exact Or.inr hi
          · have := hRg.2
            simp only [hct, KidO.at, ht, Bool.false_eq_true, false_and, or_false] at this ⊢
            exact this

/-! ## A flat function -/

/-- **A flat function with frame runs and callees with demands, complete, placed, returning its
callees' layouts** (`completeAt_flatDem`): the callees' words read from the earlier callees'
results and demands (`KidO`); its returned layout its frame runs `Lret` and the entered callees'
(`takenOuts`). -/
theorem completeAt_flatDemO {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = false) (κ : ℕ) (Lin : ℕ → Layout) (args : List E)
    {pre : List Stmt} {vs : List V} (hb : fn.body = pre ⧺ [.ret vs])
    (hst : pre.all Stmt.flat = true) (hnl : pre.all noLoadIte = true)
    (sizes : List ℕ) (Lret Lfr : ℕ → List ℕ → Layout)
    (hfw : ∀ fp fps, Within (Lret fp fps ++ Lfr fp fps) fp (fs f))
    (hfd : ∀ fp fps, DisjL (Lret fp fps ++ Lfr fp fps))
    (kids : ℕ → List KidO) (Bs : List ℕ) (NB : ℕ) (T : Reader → Tree → Prop)
    (hkc : ∀ fp, KidsDemO fs cert κ T (kids fp) Bs) (hkB : ∀ fp, kidsOBound fs (kids fp) Bs ≤ NB)
    (own : ℕ → List ℕ → List (List E × Layout) → List Layout → List (List E))
    (hown : ∀ fp fps outs dems, List.Forall₂ (fun c s => c.length ≤ s) (own fp fps outs dems) sizes)
    (rets : ℕ → List ℕ → List (List E × Layout) → List Layout → List E)
    (Dem : ℕ → List ℕ → List (List E × Layout) → List Layout → Layout)
    (Res : ℕ → List E → Layout → Layout → Prop)
    (Q : ℕ → List ℕ → Reader → Val → Prop)
    (hσ : ∀ fp (fps : List ℕ) (outs : List (List E × Layout)) (dems : List Layout),
      fps.length = (kids fp).length → outs.length = (kids fp).length → dems.length = (kids fp).length →
      (∀ p ∈ fps, fp + fs f + sizes.sum ≤ p) → OutsOk (atAllO [] [] [] (kids fp) fps outs dems) outs →
      SkipNil (kids fp) outs dems →
      Res fp (rets fp fps outs dems) (Lret fp fps ++ takenOuts (atAllO [] [] [] (kids fp) fps outs dems) outs)
        (Dem fp fps outs dems) ∧
      ∀ rd, LowDef κ rd → MemL rd (Lret fp fps ++ Lfr fp fps) →
      MemL rd (bufL (fp + fs f) sizes (own fp fps outs dems)) → MemL rd (Lin fp) →
      MemL rd (Dem fp fps outs dems) → MemL rd (takenOuts (atAllO [] [] [] (kids fp) fps outs dems) outs) →
      MemL rd (Kid.lins (atAllO [] [] [] (kids fp) fps outs dems)) ∧
      RegionsOk (fun i => RegionL (Lin fp) i ∨ RegionL (Dem fp fps outs dems) i ∨
          RegionL (Lret fp fps ++ Lfr fp fps) i ∨ RegionL (bufL (fp + fs f) sizes (own fp fps outs dems)) i)
        (fun _ => False) (atAllO [] [] [] (kids fp) fps outs dems) outs ∧
      ∃ σ : Val, fn.params.map σ = args ∧ (∀ s ∈ pre, DispOk σ s) ∧
        Stmt.HoldsList (fun _ _ _ => True) rd σ fn.body False (fun r => r = rets fp fps outs dems) ∧
        (pre.filterMap Main.Stmt.allocSz).map (fun x => x.2.elim id fun s => logG (σ s)) = sizes ∧
        ((pre.filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
          (bases (fp + fs f) sizes).map (fun b => ofK (addressOfIndex b)) ∧
        (∀ q ∈ pre.filterMap Main.Stmt.addrS, σ q.1 = ofK (addressOfIndex (fp + cert f q.2))) ∧
        (∀ i, RegionL (Lret fp fps ++ Lfr fp fps) i →
          ∃ q ∈ runs (pre.flatMap (flEvs σ)), fp + cert f q.1 ≤ i ∧ i < fp + cert f q.1 + q.2) ∧
        CallsMatch σ (flatCalls pre σ) (atAllO [] [] [] (kids fp) fps outs dems) outs ∧
        (∀ q ∈ pre.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
          (RegionL (Lin fp) i ∨ RegionL (Dem fp fps outs dems) i ∨ RegionL (Lret fp fps ++ Lfr fp fps) i ∨
            RegionL (bufL (fp + fs f) sizes (own fp fps outs dems)) i ∨
            outRegion (atAllO [] [] [] (kids fp) fps outs dems) outs i)) ∧
        Q fp fps rd σ) :
    CompleteAtDem fs cert κ f Lin args Res
      (fun rd t ↦ ∃ fp fps σ ks, t = .node f σ sizes ks ∧ Q fp fps rd σ ∧
        KidsT (flatCalls pre σ) ((kids fp).map fun _ => T rd) ks)
      (fs f + sizes.sum + NB) := by
  intro fp
  obtain ⟨N, Lw, outs, fps, dems, hNB, hlen, holen, hdlen, hge, ho, hsk, hW, hD, hK⟩ :=
    kidsFromInT_of_kidsDemO (fs := fs) (cert := cert) κ T [] [] [] (kids fp) Bs (hkc fp) (fp + fs f + sizes.sum)
  set TO := takenOuts (atAllO [] [] [] (kids fp) fps outs dems) outs with hTO
  obtain ⟨hres, hσ⟩ := hσ fp fps outs dems hlen holen hdlen hge ho hsk
  have hbw := bufL_within (fp + fs f) sizes _ (hown fp fps outs dems)
  have hwBL : Within (bufL (fp + fs f) sizes (own fp fps outs dems) ++ (TO ++ Lw)) (fp + fs f)
      (sizes.sum + N) :=
    within_append.mpr ⟨hbw.mono le_rfl (by omega), hW.mono (by omega) (by omega)⟩
  have hdj := disj_append (hfd fp fps)
    (disj_append (bufL_disj _ _ _ (hown fp fps outs dems)) hD hbw hW le_rfl) (hfw fp fps) hwBL le_rfl
  refine ⟨fs f + sizes.sum + N, Lfr fp fps ++ (bufL (fp + fs f) sizes (own fp fps outs dems) ++ Lw),
    rets fp fps outs dems, Lret fp fps ++ TO, Dem fp fps outs dems, by have := hkB fp; omega, hres, ?_,
    hdj.perm ?_, fun rd hlow hm => ?_⟩
  · refine Within.of_mem (L := Lret fp fps ++ Lfr fp fps ++ (bufL (fp + fs f) sizes
      (own fp fps outs dems) ++ (TO ++ Lw))) ?_ fun q hq => by simp only [List.mem_append] at hq ⊢; tauto
    rw [within_append]
    exact ⟨(hfw fp fps).mono le_rfl (by omega), hwBL.mono (by omega) (by omega)⟩
  · classical
    exact List.perm_iff_count.mpr fun a => by simp only [List.count_append]; omega
  have hm' : ∀ L, (∀ q ∈ L, q ∈ Lret fp fps ++ TO ++ (Lfr fp fps ++
      (bufL (fp + fs f) sizes (own fp fps outs dems) ++ Lw)) ++ Lin fp ++ Dem fp fps outs dems) →
      MemL rd L := fun L h => memL_sub hm h
  have hLk : MemL rd (TO ++ Lw) := hm' _ fun q hq => by simp only [List.mem_append] at hq ⊢; tauto
  have hto : MemL rd TO := hm' _ fun q hq => by simp only [List.mem_append] at hq ⊢; tauto
  obtain ⟨hlins, hreg, σ, hp, hdo, hh, hsz, hbuf, haddr, hruns, hcm, hld, hQ⟩ :=
    hσ rd hlow (hm' _ fun q hq => by simp only [List.mem_append] at hq ⊢; tauto)
      (hm' _ fun q hq => by simp only [List.mem_append] at hq ⊢; tauto)
      (hm' _ fun q hq => by simp only [List.mem_append] at hq ⊢; tauto)
      (hm' _ fun q hq => by simp only [List.mem_append] at hq ⊢; tauto) hto
  have hown' : ∀ i, RegionL (Lret fp fps ++ Lfr fp fps) i ∨
      RegionL (bufL (fp + fs f) sizes (own fp fps outs dems)) i →
      ownData cert fp (fp + fs f) f sizes (pre.flatMap (flEvs σ)) i := by
    rintro i (hi | hi)
    · exact Or.inr (hruns i hi)
    · exact Or.inl (bufL_region _ _ _ (hown fp fps outs dems) i hi)
  obtain ⟨t, ht, ks, rfl, hkT⟩ := relAtInT_flatA
    (R := fun i => RegionL (Lin fp) i ∨ RegionL (Dem fp fps outs dems) i) (D := RegionL (Lret fp fps ++ TO))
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
    (fun i hi => by
      rw [regionL_append_eq] at hi
      rcases hi with h | h
      · exact Or.inl (hown' i (Or.inl (regionL_left h)))
      · exact Or.inr (Or.inr (regionL_takenOuts h)))
  exact ⟨_, ht, fp, fps, σ, ks, rfl, hQ, hkT⟩

/-- **A function that is not a loop, complete, placed, returning its callees' layouts**:
its returned layout its frame runs `Lret`, the buffers
`Lb` it returns (its buffers are `Lk` and `Lb` in some order) and the entered callees'. -/
theorem completeAt_walkDemO {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = false) (κ : ℕ) (Lin : ℕ → Layout) (args : List E)
    (sizes : List ℕ) (Lret Lfr : ℕ → List ℕ → Layout)
    (hfw : ∀ fp fps, Within (Lret fp fps ++ Lfr fp fps) fp (fs f))
    (hfd : ∀ fp fps, DisjL (Lret fp fps ++ Lfr fp fps))
    (kids : ℕ → List KidO) (Bs : List ℕ) (NB : ℕ) (T : Reader → Tree → Prop)
    (hkc : ∀ fp, KidsDemO fs cert κ T (kids fp) Bs) (hkB : ∀ fp, kidsOBound fs (kids fp) Bs ≤ NB)
    (own : ℕ → List ℕ → List (List E × Layout) → List Layout → List (List E))
    (hown : ∀ fp fps outs dems, List.Forall₂ (fun c s => c.length ≤ s) (own fp fps outs dems) sizes)
    (Lk Lb : ℕ → List ℕ → List (List E × Layout) → List Layout → Layout)
    (hperm : ∀ fp fps outs dems,
      (bufL (fp + fs f) sizes (own fp fps outs dems)).Perm (Lk fp fps outs dems ++ Lb fp fps outs dems))
    (rets : ℕ → List ℕ → List (List E × Layout) → List Layout → List E)
    (Dem : ℕ → List ℕ → List (List E × Layout) → List Layout → Layout)
    (Res : ℕ → List E → Layout → Layout → Prop)
    (Q : ℕ → List ℕ → Reader → Val → Prop)
    (hσ : ∀ fp (fps : List ℕ) (outs : List (List E × Layout)) (dems : List Layout),
      fps.length = (kids fp).length → outs.length = (kids fp).length → dems.length = (kids fp).length →
      (∀ p ∈ fps, fp + fs f + sizes.sum ≤ p) → OutsOk (atAllO [] [] [] (kids fp) fps outs dems) outs →
      SkipNil (kids fp) outs dems →
      Res fp (rets fp fps outs dems)
        (Lret fp fps ++ Lb fp fps outs dems ++ takenOuts (atAllO [] [] [] (kids fp) fps outs dems) outs)
        (Dem fp fps outs dems) ∧
      ∀ rd, LowDef κ rd → MemL rd (Lret fp fps ++ Lfr fp fps) →
      MemL rd (bufL (fp + fs f) sizes (own fp fps outs dems)) → MemL rd (Lin fp) →
      MemL rd (Dem fp fps outs dems) → MemL rd (takenOuts (atAllO [] [] [] (kids fp) fps outs dems) outs) →
      MemL rd (Kid.lins (atAllO [] [] [] (kids fp) fps outs dems)) ∧
      RegionsOk (fun i => RegionL (Lin fp) i ∨ RegionL (Dem fp fps outs dems) i ∨
          RegionL (Lret fp fps ++ Lfr fp fps) i ∨ RegionL (bufL (fp + fs f) sizes (own fp fps outs dems)) i)
        (fun _ => False) (atAllO [] [] [] (kids fp) fps outs dems) outs ∧
      ∃ (σ : Val) (C : CallRel), fn.params.map σ = args ∧
        Stmt.HoldsList C rd σ fn.body False (fun r => r = rets fp fps outs dems) ∧
        (∀ es vs, walk σ fn.body = .ret es vs →
          allocs σ es = sizes ∧
          (allocDsts es).map σ = (bases (fp + fs f) sizes).map (fun b => ofK (addressOfIndex b)) ∧
          (∀ q ∈ addrs es, σ q.1 = ofK (addressOfIndex (fp + cert f q.2))) ∧
          (∀ i, RegionL (Lret fp fps ++ Lfr fp fps) i →
            ∃ q ∈ runs es, fp + cert f q.1 ≤ i ∧ i < fp + cert f q.1 + q.2) ∧
          CallsMatch σ (calls es) (atAllO [] [] [] (kids fp) fps outs dems) outs ∧
          ∀ A ∈ loadAddrs σ es, ∃ i, A = addressOfIndex i ∧
            (RegionL (Lin fp) i ∨ RegionL (Dem fp fps outs dems) i ∨ RegionL (Lret fp fps ++ Lfr fp fps) i ∨
              RegionL (bufL (fp + fs f) sizes (own fp fps outs dems)) i ∨
              outRegion (atAllO [] [] [] (kids fp) fps outs dems) outs i)) ∧
        Q fp fps rd σ) :
    CompleteAtDem fs cert κ f Lin args Res
      (fun rd t ↦ ∃ fp fps, Budget.NodeHonest coreProgram f (Q fp fps rd) (fun σ ↦ calls (retEvs fn σ))
        (fun _ ↦ sizes) ((kids fp).map fun _ => T rd) t)
      (fs f + sizes.sum + NB) := by
  intro fp
  obtain ⟨N, Lw, outs, fps, dems, hNB, hlen, holen, hdlen, hge, ho, hsk, hW, hD, hK⟩ :=
    kidsFromInT_of_kidsDemO (fs := fs) (cert := cert) κ T [] [] [] (kids fp) Bs (hkc fp) (fp + fs f + sizes.sum)
  set TO := takenOuts (atAllO [] [] [] (kids fp) fps outs dems) outs with hTO
  have hp := hperm fp fps outs dems
  obtain ⟨hres, hσ⟩ := hσ fp fps outs dems hlen holen hdlen hge ho hsk
  have hbw := bufL_within (fp + fs f) sizes _ (hown fp fps outs dems)
  have hwBL : Within (bufL (fp + fs f) sizes (own fp fps outs dems) ++ (TO ++ Lw)) (fp + fs f)
      (sizes.sum + N) :=
    within_append.mpr ⟨hbw.mono le_rfl (by omega), hW.mono (by omega) (by omega)⟩
  have hdj := disj_append (hfd fp fps)
    (disj_append (bufL_disj _ _ _ (hown fp fps outs dems)) hD hbw hW le_rfl) (hfw fp fps) hwBL le_rfl
  have hpm : ∀ q, q ∈ bufL (fp + fs f) sizes (own fp fps outs dems) ↔
      q ∈ Lk fp fps outs dems ∨ q ∈ Lb fp fps outs dems := fun q => by rw [hp.mem_iff, List.mem_append]
  refine ⟨fs f + sizes.sum + N, Lfr fp fps ++ (Lk fp fps outs dems ++ Lw),
    rets fp fps outs dems, Lret fp fps ++ Lb fp fps outs dems ++ TO, Dem fp fps outs dems,
    by have := hkB fp; omega, hres, ?_, hdj.perm ?_, fun rd hlow hm => ?_⟩
  · refine Within.of_mem (L := Lret fp fps ++ Lfr fp fps ++ (bufL (fp + fs f) sizes
      (own fp fps outs dems) ++ (TO ++ Lw))) ?_ fun q hq => by
        simp only [List.mem_append] at hq ⊢; have := hpm q; tauto
    rw [within_append]
    exact ⟨(hfw fp fps).mono le_rfl (by omega), hwBL.mono (by omega) (by omega)⟩
  · classical
    exact List.perm_iff_count.mpr fun a => by
      have := hp.count_eq a
      simp only [List.count_append] at this ⊢; omega
  have hm' : ∀ L, (∀ q ∈ L, q ∈ Lret fp fps ++ Lb fp fps outs dems ++ TO ++ (Lfr fp fps ++
      (Lk fp fps outs dems ++ Lw)) ++ Lin fp ++ Dem fp fps outs dems) →
      MemL rd L := fun L h => memL_sub hm h
  have hLk : MemL rd (TO ++ Lw) := hm' _ fun q hq => by simp only [List.mem_append] at hq ⊢; tauto
  have hto : MemL rd TO := hm' _ fun q hq => by simp only [List.mem_append] at hq ⊢; tauto
  obtain ⟨hlins, hreg, σ, C, hpar, hh, hwk, hQ⟩ :=
    hσ rd hlow (hm' _ fun q hq => by simp only [List.mem_append] at hq ⊢; tauto)
      (hm' _ fun q hq => by simp only [List.mem_append] at hq ⊢; have := hpm q; tauto)
      (hm' _ fun q hq => by simp only [List.mem_append] at hq ⊢; tauto)
      (hm' _ fun q hq => by simp only [List.mem_append] at hq ⊢; tauto) hto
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
      (fun i => False ∨ outRegion (atAllO [] [] [] (kids fp) fps outs dems) outs i) :=
    kidsFromInT_mono (fun i h => by
      rcases h with h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr (hown' i (Or.inl h))
      · exact Or.inr (hown' i (Or.inr h))) (hK rd σ _ _ _ hcm hlow hLk hlins hreg)
  rw [← hal] at hk hbuf
  obtain ⟨t, ht, ks, rfl, hkT⟩ := relAtInWT_of_walk (P := coreProgram)
    (R := fun i => RegionL (Lin fp) i ∨ RegionL (Dem fp fps outs dems) i)
    (D := RegionL (Lret fp fps ++ Lb fp fps outs dems ++ TO))
    (Dk := fun i => False ∨ outRegion (atAllO [] [] [] (kids fp) fps outs dems) outs i) coreProgram_wf hf
    (Or.inl hl) hpar hw hsat.2 (fun e he => (hsat.1 e he).1) hbuf haddr _ hk
    (fun A hA => by
      obtain ⟨i, hi, h | h | h | h | h⟩ := hld A hA
      · exact ⟨i, hi, Or.inr (Or.inl (Or.inl h))⟩
      · exact ⟨i, hi, Or.inr (Or.inl (Or.inr h))⟩
      · exact ⟨i, hi, Or.inl (hown' i (Or.inl h))⟩
      · exact ⟨i, hi, Or.inl (hown' i (Or.inr h))⟩
      · exact ⟨i, hi, Or.inr (Or.inr (Or.inr h))⟩)
    (fun i hi => by
      rw [regionL_append_eq, regionL_append_eq] at hi
      rcases hi with (h | ⟨q, hq, hqi⟩) | h
      · exact Or.inl (hown' i (Or.inl (regionL_left h)))
      · exact Or.inl (hown' i (Or.inr ⟨q, (hpm q).mpr (Or.inr hq), hqi⟩))
      · exact Or.inr (Or.inr (regionL_takenOuts h)))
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
    rw [retEvs_of_walk hw, callsMatch_length hcm, length_atAllO [] [] [] _ _ _ _ hlen holen hdlen,
      List.length_map]
  · beta_reduce
    rw [retEvs_of_walk hw]
    exact hkT

/-! ## Loops -/

/-- **One iteration on the rest of the loop, returning its callees' layouts** (`loop_stepDemK` with
`KidO` callees): its returned layout its frame runs `Lret`, the entered callees' and the rest's;
its tree the node at the valuation, its callees and the rest on every walk of its body satisfying
`T` (`KidsT`). -/
theorem loop_stepDemOK {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = true) (κ : ℕ) (Lin : ℕ → Layout) (args : List E)
    {pre : List Stmt} {c0 : V} {args' : List V} {vs : List V}
    (hb : fn.body = pre ++ [.callIf c0 f args', .ret vs])
    (hst : pre.all Stmt.flat = true) (hnl : pre.all noLoadIte = true)
    (Lret Lfr : ℕ → List ℕ → Layout)
    (hfw : ∀ fp fps, Within (Lret fp fps ++ Lfr fp fps) fp (fs f))
    (hfd : ∀ fp fps, DisjL (Lret fp fps ++ Lfr fp fps))
    (kids : ℕ → List KidO) (Bs : List ℕ) (NB : ℕ) (T : Reader → Tree → Prop)
    (hkc : ∀ fp, KidsDemO fs cert κ T (kids fp) Bs) (hkB : ∀ fp, kidsOBound fs (kids fp) Bs ≤ NB)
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
      fps.length = (kids fp).length → outs.length = (kids fp).length → dems.length = (kids fp).length →
      OutsOk (atAllO [] [] [] (kids fp) fps outs dems) outs → SkipNil (kids fp) outs dems →
      (tk = true → ∃ r, OutT (fp + fs f) r rest.1 rest.2) →
      Res fp (rets fp fps outs dems rest)
        (Lret fp fps ++ takenOuts (atAllO [] [] [] (kids fp) fps outs dems) outs ++ (if tk then rest.1 else []))
        (Dem fp fps outs dems rest) ∧
      ∀ rd, LowDef κ rd → MemL rd (Lret fp fps ++ Lfr fp fps) → MemL rd (Lin fp) →
      MemL rd (Dem fp fps outs dems rest) →
      MemL rd (takenOuts (atAllO [] [] [] (kids fp) fps outs dems) outs) →
      (tk = true → MemL rd rest.1) →
      MemL rd (Kid.lins (atAllO [] [] [] (kids fp) fps outs dems)) ∧
      (tk = true → MemL rd (LinT fp fps outs dems (fp + fs f) ++ rest.2)) ∧
      RegionsOk (fun i => RegionL (Lin fp) i ∨ RegionL (Dem fp fps outs dems rest) i ∨
          RegionL (Lret fp fps ++ Lfr fp fps) i)
        (fun _ => False) (atAllO [] [] [] (kids fp) fps outs dems) outs ∧
      (tk = true → ∀ i, RegionL (LinT fp fps outs dems (fp + fs f) ++ rest.2) i →
        RegionL (Lin fp) i ∨ RegionL (Dem fp fps outs dems rest) i ∨ RegionL (Lret fp fps ++ Lfr fp fps) i ∨
          outRegion (atAllO [] [] [] (kids fp) fps outs dems) outs i) ∧
      ∃ σ : Val, fn.params.map σ = args ∧ (∀ s ∈ pre, DispOk σ s) ∧
        Stmt.HoldsList (fun _ _ _ => True) rd σ fn.body False (fun r => r = rets fp fps outs dems rest) ∧
        (pre.filterMap Main.Stmt.allocSz) = [] ∧
        (∀ q ∈ pre.filterMap Main.Stmt.addrS, σ q.1 = ofK (addressOfIndex (fp + cert f q.2))) ∧
        (∀ i, RegionL (Lret fp fps ++ Lfr fp fps) i →
          ∃ q ∈ runs (pre.flatMap (flEvs σ)), fp + cert f q.1 ≤ i ∧ i < fp + cert f q.1 + q.2) ∧
        CallsMatch σ (flatCalls pre σ) (atAllO [] [] [] (kids fp) fps outs dems) outs ∧
        (σ c0 ≠ 0 ↔ tk = true) ∧ args'.map σ = argsT fp fps outs dems ∧
        (∀ q ∈ pre.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
          (RegionL (Lin fp) i ∨ RegionL (Dem fp fps outs dems rest) i ∨ RegionL (Lret fp fps ++ Lfr fp fps) i ∨
            outRegion (atAllO [] [] [] (kids fp) fps outs dems) outs i)) ∧
        Q fp fps rd σ) :
    CompleteAtLRDem fs cert κ f Lin args Res
      (fun rd t ↦ ∃ fp fps σ ks, Q fp fps rd σ ∧ t = .node f σ [] ks ∧ ∀ es vs', walk σ fn.body = .ret es vs' →
        KidsT (calls es) ((kids fp).map (fun _ => T rd) ++ [T rd]) ks ∧
          (calls es).length ≤ ((kids fp).map (fun _ => T rd) ++ [T rd]).length)
      (fs f + if tk then Bt else fs (tailKey f)) Bd := by
  obtain ⟨Bt', hBt'⟩ : ∃ x, x = if tk then Bt else fs (tailKey f) := ⟨_, rfl⟩
  rw [← hBt']
  intro fp c hc
  obtain ⟨N, Lw, outs, fps, dems, hNB, hlen, holen, hdlen, -, ho, hsk, hW, hD, hK⟩ :=
    kidsFromInT_of_kidsDemO (fs := fs) (cert := cert) κ T [] [] [] (kids fp) Bs (hkc fp) c
  set TO := takenOuts (atAllO [] [] [] (kids fp) fps outs dems) outs with hTO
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
  obtain ⟨hres, hσ⟩ := hσ fp fps outs dems rest hlen holen hdlen ho hsk (fun h => (hOt h).1)
  have hBt0 : tk = false → Bt' = fs (tailKey f) := fun h => by rw [hBt', h]; rfl
  have hsep : ∀ q ∈ Lret fp fps ++ Lfr fp fps, ∀ q' ∈ rest.1 ++ Lt,
      q.1 + q.2.length ≤ q'.1 ∨ q'.1 + q'.2.length ≤ q.1 := fun q hq q' hq' => by
    have := hfw fp fps q hq
    rcases hWt q' hq' with h | h <;> omega
  have hsepL : ∀ q ∈ TO ++ Lw, ∀ q' ∈ rest.1 ++ Lt, q.1 + q.2.length ≤ q'.1 ∨ q'.1 + q'.2.length ≤ q.1 :=
    fun q hq q' hq' => by
      have := hW q hq
      rcases hWt q' hq' with h | h <;> omega
  have hsepF : ∀ q ∈ Lret fp fps ++ Lfr fp fps, ∀ q' ∈ (TO ++ Lw) ++ (rest.1 ++ Lt),
      q.1 + q.2.length ≤ q'.1 ∨ q'.1 + q'.2.length ≤ q.1 := fun q hq q' hq' => by
    rcases List.mem_append.mp hq' with h | h
    · have := hfw fp fps q hq; have := hW q' h; omega
    · exact hsep q hq q' h
  have hdj : DisjL (Lret fp fps ++ Lfr fp fps ++ ((TO ++ Lw) ++ (rest.1 ++ Lt))) :=
    List.pairwise_append.mpr ⟨hfd fp fps, List.pairwise_append.mpr ⟨hD, hDt, hsepL⟩, hsepF⟩
  refine ⟨N + m, Lfr fp fps ++ Lw ++ Lt, rets fp fps outs dems rest,
    Lret fp fps ++ TO ++ (if tk then rest.1 else []), Dem fp fps outs dems rest, ?_, hres, ?_, ?_,
    fun rd hlow hm => ?_⟩
  · have := hBd (Bt' + m) (fun h => (hOt h).2) (fun h => by simp [(hnt h).1, hBt0 h]) N
      (hNB.trans (hkB fp))
    rwa [show fs f + N + (Bt' + m) = fs f + Bt' + (N + m) by omega] at this
  · rw [hif]
    intro q hq
    simp only [List.mem_append] at hq
    rcases hq with ((h | h) | h) | (h | h) | h
    · have := hfw fp fps q (List.mem_append_left _ h); exact Or.inl ⟨by omega, by omega⟩
    · have := hW q (List.mem_append_left _ h); exact Or.inr ⟨by omega, by omega⟩
    · rcases hWt q (List.mem_append_left _ h) with h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
    · have := hfw fp fps q (List.mem_append_right _ h); exact Or.inl ⟨by omega, by omega⟩
    · have := hW q (List.mem_append_right _ h); exact Or.inr ⟨by omega, by omega⟩
    · rcases hWt q (List.mem_append_right _ h) with h | h
      · exact Or.inl ⟨by omega, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
  · rw [hif]
    refine hdj.perm ?_
    classical
    exact List.perm_iff_count.mpr fun a => by simp only [List.count_append]; omega
  -- the memory
  rw [hif] at hm
  obtain ⟨hm0, hDem⟩ := Main.memL_append.mp hm
  obtain ⟨hm1, hLin⟩ := Main.memL_append.mp hm0
  obtain ⟨hOut, hOwn⟩ := Main.memL_append.mp hm1
  obtain ⟨hRT, hR1⟩ := Main.memL_append.mp hOut
  obtain ⟨hRet, hto⟩ := Main.memL_append.mp hRT
  obtain ⟨hFL, hLt⟩ := Main.memL_append.mp hOwn
  obtain ⟨hFr, hLw⟩ := Main.memL_append.mp hFL
  have hL : MemL rd (TO ++ Lw) := Main.memL_append.mpr ⟨hto, hLw⟩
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
    (D := RegionL (Lret fp fps ++ TO ++ (if tk then rest.1 else [])))
    (Dk := fun i => False ∨ outRegion (atAllO [] [] [] (kids fp) fps outs dems) outs i)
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
    (by rw [List.length_map, callsMatch_length hcm, length_atAllO [] [] [] _ _ _ _ hlen holen hdlen])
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
      rw [hif, regionL_append_eq, regionL_append_eq] at hi
      rw [hal]
      rcases hi with (⟨q, hq, h⟩ | h) | h
      · exact Or.inl (hown i ⟨q, List.mem_append_left _ hq, h⟩)
      · exact Or.inr (Or.inl (Or.inr (regionL_takenOuts h)))
      · exact Or.inr (Or.inr ⟨hR1t i h, h⟩))
  rw [hal, List.sum_nil, Nat.zero_add] at h
  obtain ⟨t, ht, ks, rfl, hk⟩ := h
  refine ⟨_, ht, fp, fps, σ, ks, hQ, rfl, fun es' vs' hw' => ?_⟩
  rw [hw] at hw'
  injection hw' with he
  subst he
  refine ⟨hk, ?_⟩
  rw [hcalls, List.length_append, List.length_append, List.length_map, callsMatch_length hcm,
    length_atAllO [] [] [] _ _ _ _ hlen holen hdlen]
  exact le_rfl

/-- **One iteration on the rest of the loop, returning its callees' layouts** (`loop_stepDemOK`),
its tree the node at the valuation. -/
theorem loop_stepDemO {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = true) (κ : ℕ) (Lin : ℕ → Layout) (args : List E)
    {pre : List Stmt} {c0 : V} {args' : List V} {vs : List V}
    (hb : fn.body = pre ++ [.callIf c0 f args', .ret vs])
    (hst : pre.all Stmt.flat = true) (hnl : pre.all noLoadIte = true)
    (Lret Lfr : ℕ → List ℕ → Layout)
    (hfw : ∀ fp fps, Within (Lret fp fps ++ Lfr fp fps) fp (fs f))
    (hfd : ∀ fp fps, DisjL (Lret fp fps ++ Lfr fp fps))
    (kids : ℕ → List KidO) (Bs : List ℕ) (NB : ℕ) (T : Reader → Tree → Prop)
    (hkc : ∀ fp, KidsDemO fs cert κ T (kids fp) Bs) (hkB : ∀ fp, kidsOBound fs (kids fp) Bs ≤ NB)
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
      fps.length = (kids fp).length → outs.length = (kids fp).length → dems.length = (kids fp).length →
      OutsOk (atAllO [] [] [] (kids fp) fps outs dems) outs → SkipNil (kids fp) outs dems →
      (tk = true → ∃ r, OutT (fp + fs f) r rest.1 rest.2) →
      Res fp (rets fp fps outs dems rest)
        (Lret fp fps ++ takenOuts (atAllO [] [] [] (kids fp) fps outs dems) outs ++ (if tk then rest.1 else []))
        (Dem fp fps outs dems rest) ∧
      ∀ rd, LowDef κ rd → MemL rd (Lret fp fps ++ Lfr fp fps) → MemL rd (Lin fp) →
      MemL rd (Dem fp fps outs dems rest) →
      MemL rd (takenOuts (atAllO [] [] [] (kids fp) fps outs dems) outs) →
      (tk = true → MemL rd rest.1) →
      MemL rd (Kid.lins (atAllO [] [] [] (kids fp) fps outs dems)) ∧
      (tk = true → MemL rd (LinT fp fps outs dems (fp + fs f) ++ rest.2)) ∧
      RegionsOk (fun i => RegionL (Lin fp) i ∨ RegionL (Dem fp fps outs dems rest) i ∨
          RegionL (Lret fp fps ++ Lfr fp fps) i)
        (fun _ => False) (atAllO [] [] [] (kids fp) fps outs dems) outs ∧
      (tk = true → ∀ i, RegionL (LinT fp fps outs dems (fp + fs f) ++ rest.2) i →
        RegionL (Lin fp) i ∨ RegionL (Dem fp fps outs dems rest) i ∨ RegionL (Lret fp fps ++ Lfr fp fps) i ∨
          outRegion (atAllO [] [] [] (kids fp) fps outs dems) outs i) ∧
      ∃ σ : Val, fn.params.map σ = args ∧ (∀ s ∈ pre, DispOk σ s) ∧
        Stmt.HoldsList (fun _ _ _ => True) rd σ fn.body False (fun r => r = rets fp fps outs dems rest) ∧
        (pre.filterMap Main.Stmt.allocSz) = [] ∧
        (∀ q ∈ pre.filterMap Main.Stmt.addrS, σ q.1 = ofK (addressOfIndex (fp + cert f q.2))) ∧
        (∀ i, RegionL (Lret fp fps ++ Lfr fp fps) i →
          ∃ q ∈ runs (pre.flatMap (flEvs σ)), fp + cert f q.1 ≤ i ∧ i < fp + cert f q.1 + q.2) ∧
        CallsMatch σ (flatCalls pre σ) (atAllO [] [] [] (kids fp) fps outs dems) outs ∧
        (σ c0 ≠ 0 ↔ tk = true) ∧ args'.map σ = argsT fp fps outs dems ∧
        (∀ q ∈ pre.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 = addressOfIndex i ∧
          (RegionL (Lin fp) i ∨ RegionL (Dem fp fps outs dems rest) i ∨ RegionL (Lret fp fps ++ Lfr fp fps) i ∨
            outRegion (atAllO [] [] [] (kids fp) fps outs dems) outs i)) ∧
        Q fp fps rd σ) :
    CompleteAtLRDem fs cert κ f Lin args Res
      (fun rd t ↦ ∃ fp fps σ ks, Q fp fps rd σ ∧ t = .node f σ [] ks)
      (fs f + if tk then Bt else fs (tailKey f)) Bd :=
  (loop_stepDemOK hf hl κ Lin args hb hst hnl Lret Lfr hfw hfd kids Bs NB T hkc hkB tk argsT LinT OutT hOutT Bt BdT
    htail Bd hBd rets Dem Res Q hσ).monoV fun _ _ _ _ ⟨fp, fps, σ, ks, hQ, ht, _⟩ => ⟨fp, fps, σ, ks, hQ, ht⟩

end
end LeanVM.Guest.B1
