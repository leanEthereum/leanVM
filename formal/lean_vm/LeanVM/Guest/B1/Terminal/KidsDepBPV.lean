/-
  LeanVM.Guest.B1.Terminal.KidsDepBPV

  `KidsDepBPR` with predicates of the results before each callee: a flat function with dependent callees, each
  complete within its bound by a tree of its predicate at the results before it, is complete by a node whose callees'
  trees satisfy those predicates at the results the callees returned, each holding its returned buffers as data.
-/

module

import LeanVM.Guest.B1.Terminal.KidsDepBT
import LeanVM.Guest.StmtsAppend
public import LeanVM.Guest.B1.Terminal.KidsDepBP
public import LeanVM.Guest.Memory.RetokPlain
import LeanVM.Guest.B1.Tables.FlatAtT

/-!
# Dependent callees with predicates of the results before them

`KidsDepBPRV fs cert κ ks Bs Ps`: `KidsDepBPR` with callee `j`'s predicate `Ps[j] pv` depending on the results `pv`
before it, as its words do. `predsAt rd Ps [] outs`: those predicates at the results `outs` the callees returned,
each tree also holding the buffers it returned as data cells (`Tree.DataAddrs`). `kidsFromInT_of_depBPRV`: the
callees composed. `completeAt_flatDepRBPRV`: a flat function with them within `fs f + sizes.sum + Bs.sum`, by a node
satisfying any `T` that follows, at the frame pointer, from the node's valuation's property `Qn`, the callees'
results, the node's placement and its callees' predicates at those results.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- A callee's predicate of the results before it and the memory. -/
abbrev KidPredV := List (List E × Layout) → Reader → Tree → Prop

/-- **The dependent callees within their bounds by trees of their predicates at the results before them.** -/
def KidsDepBPRV (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) : List KidD → List ℕ → List KidPredV → Prop
  | k :: ks, b :: Bs, P :: Ps => (∀ pv, ((k pv).taken = true →
        CompleteAtDTBR fs cert κ (k pv).f (k pv).Lin (k pv).args (k pv).Out (P pv) b) ∧
      ((k pv).taken = false → fs (tailKey (k pv).f) ≤ b)) ∧ KidsDepBPRV fs cert κ ks Bs Ps
  | [], [], [] => True
  | _, _, _ => False

theorem KidsDepBPRV.length {κ : ℕ} : ∀ {ks : List KidD} {Bs : List ℕ} {Ps : List KidPredV},
    KidsDepBPRV fs cert κ ks Bs Ps → ks.length = Bs.length ∧ ks.length = Ps.length
  | [], [], [], _ => ⟨rfl, rfl⟩
  | _ :: _, _ :: _, _ :: _, ⟨_, hs⟩ => ⟨by simp [hs.length.1], by simp [hs.length.2]⟩
  | [], _ :: _, _, h | [], [], _ :: _, h | _ :: _, [], _, h | _ :: _, _ :: _, [], h => by
    simp [KidsDepBPRV] at h

/-- **`KidsDepBPRV` by index.** -/
theorem kidsDepBPRV_of {κ : ℕ} : ∀ (ks : List KidD) (Bs : List ℕ) (Ps : List KidPredV),
    ks.length = Bs.length → ks.length = Ps.length →
    (∀ j < ks.length, ∀ pv, ((ks.getD j noKid pv).taken = true →
        CompleteAtDTBR fs cert κ (ks.getD j noKid pv).f (ks.getD j noKid pv).Lin
          (ks.getD j noKid pv).args (ks.getD j noKid pv).Out ((Ps.getD j fun _ _ _ ↦ True) pv) (Bs.getD j 0)) ∧
      ((ks.getD j noKid pv).taken = false → fs (tailKey (ks.getD j noKid pv).f) ≤ Bs.getD j 0)) →
    KidsDepBPRV fs cert κ ks Bs Ps
  | [], [], [], _, _, _ => trivial
  | [], _ :: _, _, h, _, _ => by simp at h
  | [], [], _ :: _, _, h, _ => by simp at h
  | _ :: _, [], _, h, _, _ => by simp at h
  | _ :: _, _ :: _, [], _, h, _ => by simp at h
  | _ :: ks, _ :: Bs, _ :: Ps, hl, hl', h =>
    ⟨h 0 (by simp), kidsDepBPRV_of ks Bs Ps (by simpa using hl) (by simpa using hl')
      fun j hj ↦ h (j + 1) (by simp; omega)⟩

/-- **The callees' predicates at the results `outs` they returned**, the results `prev` before them, each tree also
holding the buffers it returned as data cells. -/
def predsAt (rd : Reader) : List KidPredV → List (List E × Layout) → List (List E × Layout) → List (Tree → Prop)
  | P :: Ps, prev, o :: os =>
    (fun t => P prev rd t ∧ ∀ i, RegionL o.2 i → t.DataAddrs coreProgram (addressOfIndex i)) ::
      predsAt rd Ps (prev ++ [o]) os
  | _, _, _ => []

theorem predsAt_length (rd : Reader) : ∀ (Ps : List KidPredV) (prev outs : List (List E × Layout)),
    (predsAt rd Ps prev outs).length = min Ps.length outs.length
  | [], _, _ => by simp [predsAt]
  | _ :: _, _, [] => by simp [predsAt]
  | _ :: Ps, prev, o :: os => by simp [predsAt, predsAt_length rd Ps (prev ++ [o]) os, Nat.succ_min_succ]

/-- **Callee `j`'s predicate at the results**: its own at the results before it, and its returned buffers. -/
theorem predsAt_getD (rd : Reader) : ∀ (Ps : List KidPredV) (prev outs : List (List E × Layout)) (j : ℕ),
    j < Ps.length → j < outs.length → ∀ t, (predsAt rd Ps prev outs).getD j (fun _ => True) t →
      (Ps.getD j fun _ _ _ => True) (prev ++ outs.take j) rd t ∧
        ∀ i, RegionL (outs.getD j ([], [])).2 i → t.DataAddrs coreProgram (addressOfIndex i)
  | [], _, _, _, h, _, _, _ => by simp at h
  | _ :: _, _, [], _, _, h, _, _ => by simp at h
  | P :: Ps, prev, o :: os, 0, _, _, t, h => by simpa [predsAt] using h
  | P :: Ps, prev, o :: os, j + 1, h1, h2, t, h => by
    have := predsAt_getD rd Ps (prev ++ [o]) os j (by simpa using h1) (by simpa using h2) t (by simpa [predsAt] using h)
    simpa [List.take_succ_cons] using this

/-- **The predicates at the results imply predicates of the memory alone** that each implies. -/
theorem predsAt_imp (rd : Reader) {Qs : List (Reader → Tree → Prop)} :
    ∀ (Ps : List KidPredV) (prev outs : List (List E × Layout)), Ps.length = Qs.length → Ps.length = outs.length →
      (∀ j < Ps.length, ∀ pv t, (Ps.getD j fun _ _ _ => True) pv rd t → (Qs.getD j fun _ _ => True) rd t) →
      List.Forall₂ (fun T T' => ∀ t, T t → T' t) (predsAt rd Ps prev outs) (Qs.map (· rd))
  | [], _, [], h, _, _ => by cases Qs with | nil => exact .nil | cons _ _ => simp at h
  | [], _, _ :: _, _, h, _ => by simp at h
  | _ :: _, _, [], _, h, _ => by simp at h
  | P :: Ps, prev, o :: os, h1, h2, h => by
    match Qs, h1 with
    | Q :: Qs, h1 =>
      exact .cons (fun t ht => by simpa using h 0 (by simp) prev t ht.1)
        (predsAt_imp (Qs := Qs) rd Ps (prev ++ [o]) os (by simpa using h1) (by simpa using h2)
          fun j hj pv t ht => by simpa using h (j + 1) (by simp; omega) pv t ht)

/-- **A run whose data holds `D` by a tree holding `D` as data cells.** -/
theorem relAtInT_dataAddrs {rd : Reader} {R D : ℕ → Prop} {fp n : ℕ} {f : FnId} {args rets : List E}
    {T : Tree → Prop} (h : RelAtInT coreProgram fs cert rd R D fp n f args rets T) :
    RelAtInT coreProgram fs cert rd R D fp n f args rets
      (fun t => T t ∧ ∀ i, D i → t.DataAddrs coreProgram (addressOfIndex i)) :=
  let ⟨t, ht, hT⟩ := h
  ⟨t, ht, hT, fun i hi => dataAddrs_of_data t _ ht.2.2.2.1 i (ht.2.2.2.2.2.2 i hi)⟩

theorem kidsFromInT_of_depBPRV (κ : ℕ) : ∀ (ks : List KidD) (names : List FnId) (Bs : List ℕ)
    (Ps : List KidPredV)
    (prev : List (List E × Layout)), List.Forall₂ (fun k n ↦ ∀ pv, (k pv).f = n) ks names →
    KidsDepBPRV fs cert κ ks Bs Ps → ∀ b : ℕ,
    ∃ (N : ℕ) (L : Layout) (outs : List (List E × Layout)), N ≤ Bs.sum ∧
      outs.length = ks.length ∧
      OutsOk (kidsAt ks prev outs) outs ∧ Within L b N ∧ DisjL L ∧
      OutsIn (kidsAt ks prev outs) outs L ∧
      (∃ Lw : Layout, L.Perm (outsL (kidsAt ks prev outs) outs ++ Lw)) ∧
      ∀ (rd : Reader) (σ : Val) (cs : List Call) (R Dacc : ℕ → Prop),
        CallsMatch σ cs (kidsAt ks prev outs) outs → LowDef κ rd → MemL rd L →
        MemL rd (Kid.lins (kidsAt ks prev outs)) → RegionsOk R Dacc (kidsAt ks prev outs) outs →
        KidsFromInT coreProgram fs cert rd σ R Dacc cs (namedP fs names Bs (predsAt rd Ps prev outs))
          b N (fun i => Dacc i ∨ outRegion (kidsAt ks prev outs) outs i)
  | [], [], [], [], _, _, _, b => ⟨0, [], [], le_rfl, rfl, trivial, fun _ h => by simp at h, disj_nil,
      trivial, ⟨[], by simp [kidsAt, outsL]⟩, fun rd σ cs R Dacc hc _ _ _ _ => by
      match cs, hc with
      | [], _ => exact ⟨rfl, fun i hi => hi.elim id fun h => h.elim⟩⟩
  | [], [], _ :: _, _, _, _, h, _ => by simp [KidsDepBPRV] at h
  | [], [], [], _ :: _, _, _, h, _ => by simp [KidsDepBPRV] at h
  | _ :: _, _ :: _, [], _, _, _, h, _ => by simp [KidsDepBPRV] at h
  | _ :: _, _ :: _, _ :: _, [], _, _, h, _ => by simp [KidsDepBPRV] at h
  | [], _ :: _, _, _, _, hn, _, _ => by simp at hn
  | _ :: _, [], _, _, _, hn, _, _ => by simp at hn
  | kf :: ks, nm :: names, bk :: Bs, P :: Ps, prev, hn, ⟨hok, hoks⟩, b => by
    obtain ⟨hnm, hns⟩ := List.forall₂_cons.mp hn
    by_cases ht : (kf prev).taken = true
    · obtain ⟨n, Lown, rets, Lout, hnb, hout, hw, hd, hrel⟩ := (hok prev).1 ht b
      obtain ⟨N, L, outs, hNb, hlen, ho, hW, hD, hI, ⟨Lw, hP⟩, hK⟩ :=
        kidsFromInT_of_depBPRV κ ks names Bs Ps (prev ++ [(rets, Lout)]) hns hoks (b + n)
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
            have h := relAtInT_named (B := bk)
              (relAtInT_dataAddrs (hrel rd hlow (Main.memL_append.mpr ⟨hL1, hLk⟩))) hnb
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
        kidsFromInT_of_depBPRV κ ks names Bs Ps (prev ++ [([], [])]) hns hoks (b + fs (tailKey (kf prev).f))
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

/-- **A flat function with dependent callees whose predicates read the results before them**: within
`fs f + sizes.sum + Bs.sum`, by a node satisfying `T`, given that `T` holds of the node `f σ sizes ks` placed at the
frame pointer `fp`, its valuation `σ` satisfying `Qn fp outs` on the memory for the callees' results `outs`, its
callees' trees satisfying their predicates `Ps fp` at `outs` (`predsAt`). -/
theorem completeAt_flatDepRBPRV {f : FnId} {fn : Fn} (hf : coreProgram.find? f = some fn)
    (hl : coreProgram.loop f = false) (κ : ℕ) (Lin : Layout) (args rets : List E)
    {pre : List Stmt} {vs : List V} (hb : fn.body = pre ⧺ [.ret vs])
    (hst : pre.all Stmt.flat = true) (haddrs : pre.filterMap Main.Stmt.addrS = [])
    (hni : pre.all notIteB = true)
    (sizes : List ℕ) (own : ℕ → List (List E))
    (hown : ∀ fp, List.Forall₂ (fun c s => c.length ≤ s) (own fp) sizes) (kids : ℕ → List KidD)
    (names : List FnId) (Bs : List ℕ) (Ps : ℕ → List KidPredV)
    (Qn : ℕ → List (List E × Layout) → Reader → Val → Prop)
    (hn : ∀ fp, List.Forall₂ (fun k n ↦ ∀ pv, (k pv).f = n) (kids fp) names)
    (hkc : ∀ fp, KidsDepBPRV fs cert κ (kids fp) Bs (Ps fp))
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
      ∃ σ : Val, Qn fp outs rd σ ∧ fn.params.map σ = args ∧ (∀ s ∈ pre, DispOk σ s) ∧
        Stmt.HoldsList (fun _ _ _ => True) rd σ fn.body False (fun r => r = rets) ∧
        (pre.filterMap Main.Stmt.allocSz).map (fun x => x.2.elim id fun s => logG (σ s)) = sizes ∧
        ((pre.filterMap Main.Stmt.allocSz).map Prod.fst).map σ =
          (bases (fp + fs f) sizes).map (fun b => ofK (addressOfIndex b)) ∧
        CallsMatch σ ((pre.filterMap (Stmt.callSF σ)).map (Main.mkCall σ))
          (kidsAt (kids fp) [] outs) outs ∧
        ∀ q ∈ pre.filterMap Stmt.loadS, ∃ i, (σ q.1).limb 0 * addressOfIndex q.2 =
            addressOfIndex i ∧
          (RegionL Lin i ∨ RegionL (bufL (fp + fs f) sizes (own fp)) i ∨
            outRegion (kidsAt (kids fp) [] outs) outs i))
    {T : Reader → Tree → Prop}
    (hT : ∀ fp (outs : List (List E × Layout)) rd σ ks, outs.length = (kids fp).length →
      OutsOk (kidsAt (kids fp) [] outs) outs → Qn fp outs rd σ → LowDef κ rd →
      CallsMatch σ ((pre.filterMap (Stmt.callSF σ)).map (Main.mkCall σ)) (kidsAt (kids fp) [] outs) outs →
      (Tree.node f σ sizes ks).Valid coreProgram rd args rets → (Tree.node f σ sizes ks).BufsOk coreProgram →
      (Tree.node f σ sizes ks).Placed coreProgram fs cert
        (fp, fp + (Tree.node f σ sizes ks).block fs coreProgram.loop) →
      (Tree.node f σ sizes ks).total fs ≤ fs f + sizes.sum + Bs.sum →
      (Tree.node f σ sizes ks).LoadsIn coreProgram fs cert (RegionL Lin)
        (fp, fp + (Tree.node f σ sizes ks).block fs coreProgram.loop) →
      Budget.FlatShape coreProgram f (namedP fs names Bs (predsAt rd (Ps fp) [] outs)) (Tree.node f σ sizes ks) →
      T rd (Tree.node f σ sizes ks)) :
    CompleteAtDTBR fs cert κ f Lin args (Returns rets) T (fs f + sizes.sum + Bs.sum) := by
  intro fp
  obtain ⟨N, L, outs, hNb, hlen, ho, hW, hD, hI, -, hK⟩ := kidsFromInT_of_depBPRV (fs := fs) (cert := cert) κ
    (kids fp) names Bs (Ps fp) [] (hn fp) (hkc fp) (fp + fs f + sizes.sum)
  refine ⟨fs f + sizes.sum + N, bufL (fp + fs f) sizes (own fp) ++ L, rets, [], by omega, ⟨rfl, rfl⟩,
    ?_, by simpa using disj_append (bufL_disj _ _ _ (hown fp)) hD (bufL_within _ _ _ (hown fp)) hW le_rfl,
    fun rd hlow hL => ?_⟩
  · simp only [List.nil_append, within_append]
    exact ⟨(bufL_within _ _ _ (hown fp)).mono (by omega) (by omega), hW.mono (by omega) (by omega)⟩
  simp only [List.nil_append] at hL
  obtain ⟨hLm, hLin⟩ := Main.memL_append.mp hL
  obtain ⟨hB, hLk⟩ := Main.memL_append.mp hLm
  have hLo := memL_outsL hI hLk
  obtain ⟨σ, hQ, hp, hdo, hh, hsz, hbuf, hcm, hld⟩ := hσ fp outs hlen ho rd hlow hB hLin hLo
  obtain ⟨t, ht, ks, rfl, hkT⟩ := relAtInT_flat (R := RegionL Lin) (D := RegionL []) hf hl hb hst haddrs
    (hown fp) hp hdo hh hsz hbuf _
    (hK rd σ _ _ _ hcm hlow hLk (hkm fp outs ho rd hlow hB hLin hLo) (hkr fp outs ho))
    (fun q hq => (hld q (filterMap_of_loadsEv hni hq)).imp fun _ h =>
      ⟨h.1, h.2.imp_right (Or.imp_right Or.inr)⟩)
    (fun i hi => by obtain ⟨q, hq, _⟩ := hi; simp at hq)
  refine ⟨_, ht, hT fp outs rd σ ks hlen ho hQ hlow hcm ht.2.1 ht.2.2.1 ht.2.2.2.1
    (by rw [ht.2.2.2.2.1]; omega) ht.2.2.2.2.2.1 ⟨σ, _, ks, rfl, fun fn' es' vs' hf' hw' ↦ ?_⟩⟩
  rw [calls_of_walk_flat hf hb hst hdo fn' es' vs' hf' hw']
  refine ⟨?_, hkT⟩
  refine (callsMatch_length hcm).trans_le ?_
  rw [kidsAt_length _ _ _ hlen, namedP_length (hn fp).length_eq (hkc fp).length.1
    (by rw [predsAt_length, ← (hkc fp).length.2, hlen, Nat.min_self])]

end
end LeanVM.Guest.B1
