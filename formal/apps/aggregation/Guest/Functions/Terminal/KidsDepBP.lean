/-
  Guest.Functions.Terminal.KidsDepBP

  `KidsDepBT`'s lift with the callees' own tree predicates: a flat function with dependent
  callees, each complete within its bound by a tree satisfying its predicate, is complete within
  its bound by a node whose `j`-th entered callee is a call of its `j`-th name within its `j`-th
  bound satisfying its `j`-th predicate.
-/

module

import Guest.Functions.Terminal.KidsDepBT
import Guest.StmtsAppend
public import Guest.CompletenessBounds.FlatShape
public import Guest.Functions.Terminal.KidsDep
public import Guest.CompletenessBounds.Bounded
public import Guest.Functions.Tables.FlatAtT

/-!
# Dependent callees within their bounds, by index, with predicates

`KidsDepBP fs cert κ ks Bs Ps`: `KidsDepB` with callee `j`, entered, `CompleteAtDTB` by trees of
`Ps[j]`. `namedP fs names Bs Ps`: callee `j`'s tree a call of `names[j]` within `Bs[j]` words
satisfying `Ps[j]`. `kidsFromInT_of_depBPR`, `completeAt_flatDepRBPR`: the
callees composed, and a flat function with them within `fs f + sizes.sum + Bs.sum`, by a node whose callees' trees
satisfy those predicates, of the memory too.

The same with predicates of the memory (`CompleteAtDTBR`, `Budget/Bounded`; `KidsDepBPR`, `kidsFromInT_of_depBPR`), a tree's pops being read through it: `completeAt_flatDepRBPR` also gives the node's valuation a property `Qn` the obligations prove of it on each memory (the honest valuation, its own buffers held). `completeAt_flatDepRBPRA`: the same with `frameAddr` runs in the frame (`Lfr`, each `frameAddr` the address of its run, `relAtInT_flatA`), which the callees and the loads may read; `completeAt_flatDepRBPR` is its case without runs.
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory Common.Parameters
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **The dependent callees within their bounds by trees of their predicates**: callee `j`, on
every result before it, entered within `Bs[j]` words by a tree of `Ps[j]` (`CompleteAtDTB`),
skipped with its tail frame at most `Bs[j]`. -/
def KidsDepBP (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) :
    List KidD → List ℕ → List (Tree → Prop) → Prop
  | k :: ks, b :: Bs, P :: Ps => (∀ pv, ((k pv).taken = true →
        CompleteAtDTB fs cert κ (k pv).f (k pv).Lin (k pv).args (k pv).Out P b) ∧
      ((k pv).taken = false → fs (tailKey (k pv).f) ≤ b)) ∧ KidsDepBP fs cert κ ks Bs Ps
  | [], [], [] => True
  | _, _, _ => False

/-- **The dependent callees within their bounds by trees of their predicates of the memory.** -/
def KidsDepBPR (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) :
    List KidD → List ℕ → List (Reader → Tree → Prop) → Prop
  | k :: ks, b :: Bs, P :: Ps => (∀ pv, ((k pv).taken = true →
        CompleteAtDTBR fs cert κ (k pv).f (k pv).Lin (k pv).args (k pv).Out P b) ∧
      ((k pv).taken = false → fs (tailKey (k pv).f) ≤ b)) ∧ KidsDepBPR fs cert κ ks Bs Ps
  | [], [], [] => True
  | _, _, _ => False

theorem KidsDepBPR.length {κ : ℕ} : ∀ {ks : List KidD} {Bs : List ℕ} {Ps : List (Reader → Tree → Prop)},
    KidsDepBPR fs cert κ ks Bs Ps → ks.length = Bs.length ∧ ks.length = Ps.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, _ :: _, ⟨_, hs⟩ => ⟨by simp [hs.length.1], by simp [hs.length.2]⟩
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [KidsDepBPR] at h

/-- `KidsDepBP` is `KidsDepBPR` with predicates constant in the memory. -/
theorem KidsDepBP.toR {κ : ℕ} : ∀ {ks : List KidD} {Bs : List ℕ} {Ps : List (Tree → Prop)},
    KidsDepBP fs cert κ ks Bs Ps → KidsDepBPR fs cert κ ks Bs (Ps.map fun P _ ↦ P)
  | [], [], [], _ => trivial
  | _ :: _, _ :: _, _ :: _, ⟨h, hs⟩ => ⟨h, hs.toR⟩
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [KidsDepBP] at h

/-- **Callee `j` a call of `names[j]` within `Bs[j]` words satisfying `Ps[j]`.** -/
def namedP (fs : FnId → ℕ) : List FnId → List ℕ → List (Tree → Prop) → List (Tree → Prop)
  | n :: ns, b :: Bs, P :: Ps => (fun t => Budget.NamedWithin fs n b t ∧ P t) :: namedP fs ns Bs Ps
  | _, _, _ => []

theorem namedP_length : ∀ {ns : List FnId} {Bs : List ℕ} {Ps : List (Tree → Prop)} {m : ℕ},
    m = ns.length → m = Bs.length → m = Ps.length → (namedP fs ns Bs Ps).length = m
  | [], Bs, Ps, m, h, _, _ => by cases Bs <;> cases Ps <;> simp_all [namedP]
  | _ :: _, [], _, _, h1, h2, _ => by simp at h1 h2; omega
  | _ :: _, _ :: _, [], _, h1, _, h3 => by simp at h1 h3; omega
  | _ :: ns, _ :: Bs, _ :: Ps, m, h1, h2, h3 => by
    simp only [namedP, List.length_cons] at h1 h2 h3 ⊢
    rw [namedP_length (m := m - 1) (by omega) (by omega) (by omega)]
    omega

theorem KidsDepBP.length {κ : ℕ} : ∀ {ks : List KidD} {Bs : List ℕ} {Ps : List (Tree → Prop)},
    KidsDepBP fs cert κ ks Bs Ps → ks.length = Bs.length ∧ ks.length = Ps.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, _ :: _, ⟨_, hs⟩ => ⟨by simp [hs.length.1], by simp [hs.length.2]⟩
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [KidsDepBP] at h

/-- A run within `B` words by a tree of `P`, by a call of `f`. -/
theorem relAtInT_named {rd : Reader} {R D : ℕ → Prop} {fp n : ℕ} {f : FnId} {args rets : List E}
    {B : ℕ} {P : Tree → Prop} (h : RelAtInT coreProgram fs cert rd R D fp n f args rets P)
    (hB : n ≤ B) :
    RelAtInT coreProgram fs cert rd R D fp n f args rets
      (fun t => Budget.NamedWithin fs f B t ∧ P t) :=
  let ⟨t, ht, hP⟩ := h
  ⟨t, ht, ⟨ht.1, by rw [ht.2.2.2.2.1]; exact hB⟩, hP⟩

theorem kidsFromInT_of_depBPR (κ : ℕ) : ∀ (ks : List KidD) (names : List FnId) (Bs : List ℕ)
    (Ps : List (Reader → Tree → Prop))
    (prev : List (List E × Layout)), List.Forall₂ (fun k n ↦ ∀ pv, (k pv).f = n) ks names →
    KidsDepBPR fs cert κ ks Bs Ps → ∀ b : ℕ,
    ∃ (N : ℕ) (L : Layout) (outs : List (List E × Layout)), N ≤ Bs.sum ∧
      outs.length = ks.length ∧
      OutsOk (kidsAt ks prev outs) outs ∧ Within L b N ∧ DisjL L ∧
      OutsIn (kidsAt ks prev outs) outs L ∧
      (∃ Lw : Layout, L.Perm (outsL (kidsAt ks prev outs) outs ++ Lw)) ∧
      ∀ (rd : Reader) (σ : Val) (cs : List Call) (R Dacc : ℕ → Prop),
        CallsMatch σ cs (kidsAt ks prev outs) outs → LowDef κ rd → MemL rd L →
        MemL rd (Kid.lins (kidsAt ks prev outs)) → RegionsOk R Dacc (kidsAt ks prev outs) outs →
        KidsFromInT coreProgram fs cert rd σ R Dacc cs (namedP fs names Bs (Ps.map (· rd)))
          b N (fun i => Dacc i ∨ outRegion (kidsAt ks prev outs) outs i)
  | [], [], [], [], _, _, _, b => ⟨0, [], [], le_rfl, rfl, trivial, fun _ h => by simp at h, disj_nil,
      trivial, ⟨[], by simp [kidsAt, outsL]⟩, fun rd σ cs R Dacc hc _ _ _ _ => by
      match cs, hc with
      | [], _ => exact ⟨rfl, fun i hi => hi.elim id fun h => h.elim⟩⟩
  | [], [], _ :: _, _, _, _, h, _ => by simp [KidsDepBPR] at h
  | [], [], [], _ :: _, _, _, h, _ => by simp [KidsDepBPR] at h
  | _ :: _, _ :: _, [], _, _, _, h, _ => by simp [KidsDepBPR] at h
  | _ :: _, _ :: _, _ :: _, [], _, _, h, _ => by simp [KidsDepBPR] at h
  | [], _ :: _, _, _, _, hn, _, _ => by simp at hn
  | _ :: _, [], _, _, _, hn, _, _ => by simp at hn
  | kf :: ks, nm :: names, bk :: Bs, P :: Ps, prev, hn, ⟨hok, hoks⟩, b => by
    obtain ⟨hnm, hns⟩ := List.forall₂_cons.mp hn
    by_cases ht : (kf prev).taken = true
    · obtain ⟨n, Lown, rets, Lout, hnb, hout, hw, hd, hrel⟩ := (hok prev).1 ht b
      obtain ⟨N, L, outs, hNb, hlen, ho, hW, hD, hI, ⟨Lw, hP⟩, hK⟩ :=
        kidsFromInT_of_depBPR κ ks names Bs Ps (prev ++ [(rets, Lout)]) hns hoks (b + n)
      refine ⟨n + N, Lout ++ Lown ++ L, (rets, Lout) :: outs, by simp only [List.sum_cons]; omega,
        by simp [hlen], ⟨fun _ => hout, ho⟩, ?_, disj_append hd hD hw hW le_rfl,
        ⟨fun _ q hq => by simp [hq], hI.mono fun q hq => by simp [hq]⟩, ⟨Lw ++ Lown, ?_⟩, ?_⟩
      · rw [within_append]
        exact ⟨hw.mono le_rfl (by omega), hW.mono (by omega) (by omega)⟩
      · simp only [kidsAt, outsL, ht, ↓reduceIte, List.append_assoc]
        refine List.Perm.append_left Lout ?_
        refine ((hP.append_left Lown).trans List.perm_append_comm).trans ?_
        simp only [List.append_assoc]
        exact List.Perm.refl _
      · intro rd σ cs R Dacc hc hlow hL hLin hRg
        match cs, hc with
        | c :: cs, ⟨hf, hct, hcar, hc⟩ =>
          obtain ⟨hL1, hL2⟩ := Main.memL_append.mp hL
          simp only [kidsAt, Kid.lins, List.flatMap_cons] at hLin
          obtain ⟨hLk, hLs⟩ := Main.memL_append.mp hLin
          obtain ⟨hR1, hR2⟩ := hRg
          obtain ⟨ha, hr⟩ := hcar ht
          refine ⟨n, N, RegionL (kf prev).Lin, RegionL Lout, rfl, hR1 ht, ?_, ?_⟩
          · rw [hct]
            simp only [ht, ↓reduceIte]
            rw [hf, ha, hr]
            have h := relAtInT_named (B := bk) (hrel rd hlow (Main.memL_append.mpr ⟨hL1, hLk⟩)) hnb
            rw [hnm prev] at h ⊢
            exact h
          · refine kidsFromInT_dend cs _ _ _ _ ?_ (hK rd σ cs R _ hc hlow hL2 hLs ?_)
            · intro i hi
              rcases hi with hi | ⟨_, hi⟩ | hi
              · exact Or.inl (Or.inl hi)
              · exact Or.inl (Or.inr ⟨by rw [hct]; exact ht, hi⟩)
              · exact Or.inr hi
            · simpa [hct] using hR2
    · have ht' : (kf prev).taken = false := by simpa using ht
      have hfb := (hok prev).2 ht'
      obtain ⟨N, L, outs, hNb, hlen, ho, hW, hD, hI, ⟨Lw, hP⟩, hK⟩ :=
        kidsFromInT_of_depBPR κ ks names Bs Ps (prev ++ [([], [])]) hns hoks (b + fs (tailKey (kf prev).f))
      refine ⟨fs (tailKey (kf prev).f) + N, L, ([], []) :: outs, by simp only [List.sum_cons]; omega,
        by simp [hlen], ⟨fun h => absurd h ht, ho⟩,
        hW.mono (by omega) (by omega), hD, ⟨fun h => absurd h ht, hI⟩, ⟨Lw, ?_⟩, ?_⟩
      · simpa [kidsAt, outsL, ht'] using hP
      intro rd σ cs R Dacc hc hlow hL hLin hRg
      match cs, hc with
      | c :: cs, ⟨hf, hct, _, hc⟩ =>
        simp only [kidsAt, Kid.lins, List.flatMap_cons] at hLin
        refine ⟨fs (tailKey (kf prev).f), N, fun _ => False, fun _ => False, rfl, fun _ h => h.elim, ?_, ?_⟩
        · rw [hct, ht']
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hf]
        · refine kidsFromInT_dend cs _ _ _ _ ?_
            (hK rd σ cs R _ hc hlow hL (Main.memL_append.mp hLin).2 ?_)
          · intro i hi
            rcases hi with hi | ⟨h, _⟩ | hi
            · exact Or.inl (Or.inl hi)
            · exact absurd h ht
            · exact Or.inr hi
          · have := hRg.2
            simp only [hct, ht, Bool.false_eq_true, false_and, or_false] at this ⊢
            exact this

/-- **A flat function with dependent callees and frame runs, by index, with the callees' own predicates of the
memory**: `completeAt_flatDepRBPR` where the body keeps runs `Lfr fp` in its frame, each `frameAddr` the address of
its run (`haddr`, every cell of `Lfr fp` in a run of the body's events), the callees and the loads reading them as
they read the own buffers. -/
theorem completeAt_flatDepRBPRA {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = false) (κ : ℕ) (Lin : Layout) (args rets : List E)
    {pre : List Stmt} {vs : List V} (hb : fn.body = pre ⧺ [.ret vs])
    (hst : pre.all Stmt.flat = true) (hni : pre.all notIteB = true)
    (sizes : List ℕ) (own : ℕ → List (List E))
    (hown : ∀ fp, List.Forall₂ (fun c s => c.length ≤ s) (own fp) sizes)
    (Lfr : ℕ → Layout) (hfw : ∀ fp, Within (Lfr fp) fp (fs f)) (hfd : ∀ fp, DisjL (Lfr fp))
    (kids : ℕ → List KidD)
    (names : List FnId) (Bs : List ℕ) (Ps : List (Reader → Tree → Prop)) (Qn : Reader → Val → Prop)
    (hn : ∀ fp, List.Forall₂ (fun k n ↦ ∀ pv, (k pv).f = n) (kids fp) names)
    (hkc : ∀ fp, KidsDepBPR fs cert κ (kids fp) Bs Ps)
    (hkr : ∀ fp outs, OutsOk (kidsAt (kids fp) [] outs) outs →
      RegionsOk (fun i => RegionL Lin i ∨ RegionL (Lfr fp ++ bufL (fp + fs f) sizes (own fp)) i) (fun _ => False)
        (kidsAt (kids fp) [] outs) outs)
    (hkm : ∀ fp outs, OutsOk (kidsAt (kids fp) [] outs) outs → ∀ rd, LowDef κ rd →
      MemL rd (Lfr fp ++ bufL (fp + fs f) sizes (own fp)) → MemL rd Lin →
      MemL rd (outsL (kidsAt (kids fp) [] outs) outs) → MemL rd (Kid.lins (kidsAt (kids fp) [] outs)))
    (hσ : ∀ fp (outs : List (List E × Layout)), outs.length = (kids fp).length →
      OutsOk (kidsAt (kids fp) [] outs) outs → ∀ rd,
      LowDef κ rd → MemL rd (Lfr fp ++ bufL (fp + fs f) sizes (own fp)) → MemL rd Lin →
      MemL rd (outsL (kidsAt (kids fp) [] outs) outs) →
      ∃ σ : Val, Qn rd σ ∧ fn.params.map σ = args ∧ (∀ s ∈ pre, DispOk σ s) ∧
        Stmt.HoldsList (fun _ _ _ => True) rd σ fn.body False (fun r => r = rets) ∧
        (pre.filterMap Main.Stmt.allocSz).map (fun x => x.2.elim id fun s => logG (σ s)) = sizes ∧
        ((pre.filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
          (bases (fp + fs f) sizes).map (fun b => ofK (addressOfIndex b)) ∧
        (∀ q ∈ pre.filterMap Main.Stmt.addrS, σ q.1 = ofK (addressOfIndex (fp + cert f q.2))) ∧
        (∀ i, RegionL (Lfr fp) i →
          ∃ q ∈ runs (pre.flatMap (flEvs σ)), fp + cert f q.1 ≤ i ∧ i < fp + cert f q.1 + q.2) ∧
        CallsMatch σ ((pre.filterMap (Stmt.callSF σ)).map (Main.mkCall σ))
          (kidsAt (kids fp) [] outs) outs ∧
        ∀ q ∈ pre.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 =
            addressOfIndex i ∧
          (RegionL Lin i ∨ RegionL (Lfr fp ++ bufL (fp + fs f) sizes (own fp)) i ∨
            outRegion (kidsAt (kids fp) [] outs) outs i)) :
    CompleteAtDTBR fs cert κ f Lin args (Returns rets)
      (fun rd t => Budget.FlatShape coreProgram f (namedP fs names Bs (Ps.map (· rd))) t ∧
        ∃ σ bufs ks, t = .node f σ bufs ks ∧ Qn rd σ)
      (fs f + sizes.sum + Bs.sum) := by
  intro fp
  obtain ⟨N, L, outs, hNb, hlen, ho, hW, hD, hI, -, hK⟩ := kidsFromInT_of_depBPR (fs := fs) (cert := cert) κ
    (kids fp) names Bs Ps [] (hn fp) (hkc fp) (fp + fs f + sizes.sum)
  have hbw := bufL_within (fp + fs f) sizes (own fp) (hown fp)
  have hwBL : Within (bufL (fp + fs f) sizes (own fp) ++ L) (fp + fs f) (sizes.sum + N) :=
    within_append.mpr ⟨hbw.mono le_rfl (by omega), hW.mono (by omega) (by omega)⟩
  have hdj := disj_append (hfd fp) (disj_append (bufL_disj _ _ _ (hown fp)) hD hbw hW le_rfl) (hfw fp) hwBL le_rfl
  refine ⟨fs f + sizes.sum + N, Lfr fp ++ bufL (fp + fs f) sizes (own fp) ++ L, rets, [], by omega, ⟨rfl, rfl⟩,
    ?_, by simpa only [List.nil_append, List.append_assoc] using hdj, fun rd hlow hL => ?_⟩
  · rw [List.nil_append, List.append_assoc, within_append]
    exact ⟨(hfw fp).mono le_rfl (by omega), hwBL.mono (by omega) (by omega)⟩
  rw [List.nil_append] at hL
  obtain ⟨hLm, hLin⟩ := Main.memL_append.mp hL
  obtain ⟨hB, hLk⟩ := Main.memL_append.mp hLm
  have hLo := memL_outsL hI hLk
  obtain ⟨σ, hQ, hp, hdo, hh, hsz, hbuf, haddr, hruns, hcm, hld⟩ := hσ fp outs hlen ho rd hlow hB hLin hLo
  have hown' : ∀ i, RegionL (Lfr fp ++ bufL (fp + fs f) sizes (own fp)) i →
      ownData cert fp (fp + fs f) f sizes (pre.flatMap (flEvs σ)) i := by
    rintro i ⟨q, hq, hi⟩
    rcases List.mem_append.mp hq with hq | hq
    · exact Or.inr (hruns i ⟨q, hq, hi⟩)
    · exact Or.inl (bufL_region _ _ _ (hown fp) i ⟨q, hq, hi⟩)
  obtain ⟨t, ht, ks, rfl, hkT⟩ := relAtInT_flatA (R := RegionL Lin) (D := RegionL []) hf hl hb hst hp hdo hh
    hsz hbuf haddr _
    (kidsFromInT_mono (fun i h => h.imp_right (hown' i))
      (hK rd σ _ _ _ hcm hlow hLk (hkm fp outs ho rd hlow hB hLin hLo) (hkr fp outs ho)))
    (fun q hq => (hld q (filterMap_of_loadsEv hni hq)).imp fun _ h =>
      ⟨h.1, h.2.imp_right (Or.imp (hown' _) Or.inr)⟩)
    (fun i hi => by obtain ⟨q, hq, _⟩ := hi; simp at hq)
  refine ⟨_, ht, ⟨σ, _, ks, rfl, fun fn' es' vs' hf' hw' ↦ ?_⟩, σ, _, ks, rfl, hQ⟩
  rw [calls_of_walk_flat hf hb hst hdo fn' es' vs' hf' hw']
  refine ⟨?_, hkT⟩
  refine (callsMatch_length hcm).trans_le ?_
  rw [kidsAt_length _ _ _ hlen,
    namedP_length (hn fp).length_eq (hkc fp).length.1 (by rw [List.length_map]; exact (hkc fp).length.2)]

/-- **A flat function with dependent callees, by index, with the callees' own predicates of the memory**: within
`fs f + sizes.sum + Bs.sum`, by a node of `f` whose `j`-th entered callee is a call of `names[j]` within `Bs[j]`
words satisfying `Ps[j]` on the memory, its valuation satisfying `Qn` there (`completeAt_flatDepRBPRA` without
frame runs). -/
theorem completeAt_flatDepRBPR {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = false) (κ : ℕ) (Lin : Layout) (args rets : List E)
    {pre : List Stmt} {vs : List V} (hb : fn.body = pre ⧺ [.ret vs])
    (hst : pre.all Stmt.flat = true) (haddrs : pre.filterMap Main.Stmt.addrS = [])
    (hni : pre.all notIteB = true)
    (sizes : List ℕ) (own : ℕ → List (List E))
    (hown : ∀ fp, List.Forall₂ (fun c s => c.length ≤ s) (own fp) sizes) (kids : ℕ → List KidD)
    (names : List FnId) (Bs : List ℕ) (Ps : List (Reader → Tree → Prop)) (Qn : Reader → Val → Prop)
    (hn : ∀ fp, List.Forall₂ (fun k n ↦ ∀ pv, (k pv).f = n) (kids fp) names)
    (hkc : ∀ fp, KidsDepBPR fs cert κ (kids fp) Bs Ps)
    (hkr : ∀ fp outs, OutsOk (kidsAt (kids fp) [] outs) outs →
      RegionsOk (fun i => RegionL Lin i ∨ RegionL (bufL (fp + fs f) sizes (own fp)) i) (fun _ => False)
        (kidsAt (kids fp) [] outs) outs)
    (hkm : ∀ fp outs, OutsOk (kidsAt (kids fp) [] outs) outs → ∀ rd, LowDef κ rd →
      MemL rd (bufL (fp + fs f) sizes (own fp)) → MemL rd Lin →
      MemL rd (outsL (kidsAt (kids fp) [] outs) outs) → MemL rd (Kid.lins (kidsAt (kids fp) [] outs)))
    (hσ : ∀ fp (outs : List (List E × Layout)), outs.length = (kids fp).length →
      OutsOk (kidsAt (kids fp) [] outs) outs → ∀ rd,
      LowDef κ rd → MemL rd (bufL (fp + fs f) sizes (own fp)) → MemL rd Lin →
      MemL rd (outsL (kidsAt (kids fp) [] outs) outs) →
      ∃ σ : Val, Qn rd σ ∧ fn.params.map σ = args ∧ (∀ s ∈ pre, DispOk σ s) ∧
        Stmt.HoldsList (fun _ _ _ => True) rd σ fn.body False (fun r => r = rets) ∧
        (pre.filterMap Main.Stmt.allocSz).map (fun x => x.2.elim id fun s => logG (σ s)) = sizes ∧
        ((pre.filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
          (bases (fp + fs f) sizes).map (fun b => ofK (addressOfIndex b)) ∧
        CallsMatch σ ((pre.filterMap (Stmt.callSF σ)).map (Main.mkCall σ))
          (kidsAt (kids fp) [] outs) outs ∧
        ∀ q ∈ pre.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 =
            addressOfIndex i ∧
          (RegionL Lin i ∨ RegionL (bufL (fp + fs f) sizes (own fp)) i ∨
            outRegion (kidsAt (kids fp) [] outs) outs i)) :
    CompleteAtDTBR fs cert κ f Lin args (Returns rets)
      (fun rd t => Budget.FlatShape coreProgram f (namedP fs names Bs (Ps.map (· rd))) t ∧
        ∃ σ bufs ks, t = .node f σ bufs ks ∧ Qn rd σ)
      (fs f + sizes.sum + Bs.sum) :=
  completeAt_flatDepRBPRA hf hl κ Lin args rets hb hst hni sizes own hown (fun _ => [])
    (fun _ _ h => by simp at h) (fun _ => disj_nil) kids names Bs Ps Qn hn hkc hkr hkm
    fun fp outs hlen ho rd hlow hB hLin hLo =>
      let ⟨σ, hQ, hp, hdo, hh, hsz, hbuf, hcm, hld⟩ := hσ fp outs hlen ho rd hlow hB hLin hLo
      ⟨σ, hQ, hp, hdo, hh, hsz, hbuf, fun q hq => by simp [haddrs] at hq,
        fun i hi => by obtain ⟨q, hq, _⟩ := hi; simp at hq, hcm, hld⟩

end
end LeanVM.Guest.Functions
