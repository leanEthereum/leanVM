/-
  Guest.Functions.Place.KidsDemT

  Callees with demands, each by a tree of its own predicate.
-/

module

public import Guest.Functions.Common.Demands

/-!
# Callees with demands, each by its own predicate

`KidsDemT`, `kidsFromInT_of_kidsDemT`: `KidsDem` and its composition (`kidsFromInT_of_kidsDem`), each callee by a tree
of its own predicate (`Ts`, in order).
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open Common.Parameters

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- **The entered calls complete with demands within their bounds `Bs`**, each by a tree satisfying its own
predicate of `Ts` (in order), at every prefix of frame pointers. -/
def KidsDemT (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) :
    List KidDem → List (Reader → Tree → Prop) → List ℕ → Prop
  | k :: ks, Ts, Bs => (k.taken = true → ∀ ps, CompleteAtDem fs cert κ k.f (fun p => k.Lin (ps ++ [p]))
      (k.args ps) (fun p => k.Out (ps ++ [p])) (Ts.headD fun _ _ => True) (Bs.headD 0)) ∧
      KidsDemT fs cert κ ks Ts.tail Bs.tail
  | [], _, _ => True

theorem map_headD_app (Ts : List (Reader → Tree → Prop)) (rd : Reader) :
    (Ts.map (· rd)).headD (fun _ => True) = Ts.headD (fun _ _ => True) rd := by
  cases Ts <;> rfl

/-- **The callees with demands composed within their bounds**, each by a tree of its own predicate
(`kidsFromInT_of_kidsDem`). -/
theorem kidsFromInT_of_kidsDemT (κ : ℕ) : ∀ (pre : List ℕ) (ks : List KidDem) (Ts : List (Reader → Tree → Prop))
    (Bs : List ℕ), KidsDemT fs cert κ ks Ts Bs →
    ∀ b : ℕ, ∃ (N : ℕ) (L : Layout) (outs : List (List E × Layout)) (fps : List ℕ) (dems : List Layout),
      N ≤ kidsDBound fs ks Bs ∧ fps.length = ks.length ∧ dems.length = ks.length ∧ (∀ p ∈ fps, b ≤ p) ∧
      OutsOk (atAllD pre ks fps dems) outs ∧ Within L b N ∧ DisjL L ∧
      OutsIn (atAllD pre ks fps dems) outs L ∧
      ∀ (rd : Reader) (σ : Val) (cs : List Call) (R Dacc : ℕ → Prop),
        CallsMatch σ cs (atAllD pre ks fps dems) outs → LowDef κ rd → MemL rd L →
        MemL rd (Kid.lins (atAllD pre ks fps dems)) → RegionsOk R Dacc (atAllD pre ks fps dems) outs →
        KidsFromInT coreProgram fs cert rd σ R Dacc cs (Ts.map (· rd)) b N
          (fun i => Dacc i ∨ outRegion (atAllD pre ks fps dems) outs i)
  | _, [], _, _, _, b => ⟨0, [], [], [], [], le_rfl, rfl, rfl, fun _ h => by simp at h, trivial,
      fun _ h => by simp at h, disj_nil, trivial, fun rd σ cs R Dacc hc _ _ _ _ => by
      match cs, hc with
      | [], _ => exact ⟨rfl, fun i hi => hi.elim id fun h => h.elim⟩⟩
  | pre, k :: ks, Ts, Bs, hok, b => by
    by_cases ht : k.taken = true
    · obtain ⟨n, Lown, rets, Lout, Ldem, hnB, hout, hw, hd, hrel⟩ := hok.1 ht pre b
      obtain ⟨N, L, outs, fps, dems, hNB, hlen, hdlen, hge, ho, hW, hD, hI, hK⟩ :=
        kidsFromInT_of_kidsDemT κ (pre ++ [b]) ks Ts.tail Bs.tail hok.2 (b + n)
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
            simp only [KidDem.at, ht, ↓reduceIte]
            rw [hf, ha, hr, regionL_append_eq, map_headD_app]
            exact hrel rd hlow (by simpa only [List.append_assoc] using Main.memL_append.mpr ⟨hL1, hLk⟩)
          · rw [← List.map_tail]
            refine kidsFromInT_dend cs _ _ _ _ ?_ (hK rd σ cs R _ hc hlow hL2 hLs ?_)
            · intro i hi
              rcases hi with hi | ⟨_, hi⟩ | hi
              · exact Or.inl (Or.inl hi)
              · exact Or.inl (Or.inr ⟨by rw [hct]; exact ht, hi⟩)
              · exact Or.inr hi
            · simpa [hct, atAllD, KidDem.at, ht] using hR2
    · obtain ⟨N, L, outs, fps, dems, hNB, hlen, hdlen, hge, ho, hW, hD, hI, hK⟩ :=
        kidsFromInT_of_kidsDemT κ (pre ++ [b]) ks Ts.tail Bs.tail hok.2 (b + fs (tailKey k.f))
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
        · rw [← List.map_tail]
          refine kidsFromInT_dend cs _ _ _ _ ?_ (hK rd σ cs R _ hc hlow hL (Main.memL_append.mp hLin).2 ?_)
          · intro i hi
            rcases hi with hi | ⟨h, _⟩ | hi
            · exact Or.inl (Or.inl hi)
            · exact absurd h ht
            · exact Or.inr hi
          · have := hRg.2
            simp only [hct, KidDem.at, ht, Bool.false_eq_true, false_and, or_false] at this ⊢
            exact this

end
end LeanVM.Guest.Functions
