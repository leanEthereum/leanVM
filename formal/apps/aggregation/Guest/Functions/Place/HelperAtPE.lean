/-
  Guest.Functions.Place.HelperAtPE

  Placed completeness by a tree of exactly given words popping given entries, every node satisfying a predicate, and
  such callees placed in sequence.
-/

module

public import Guest.Functions.Place.HelperAtP
public import Guest.Functions.Main.RelAtInE
import Guest.Functions.Main.CompleteP

/-!
# Exact trees with their pops, every node satisfying `Q`

* `CompleteAtEPE … n ps Q`: `CompleteAtEP … n ps` by a tree satisfying `Tree.Every Q` too; `CompleteAtOPE`
  likewise for `CompleteAtOP`;
* `CompleteAtEP.withEvery`: a callee every valid tree of which satisfies `Every Q` on the memories it serves;
* `kidsFromInPE_of_kidsEPE`: callees each `CompleteAtEPE` at `ns k` words, placed in sequence (`KidsFromInPE`).
-/

namespace LeanVM.Guest.Functions

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.Functions.Main (Layout MemL RegionL)
open Common.Parameters

@[expose] public section

/-- **`CompleteAtEP … n ps` by a tree satisfying `Every Q`.** -/
def CompleteAtEPE (fs : FnId → ℕ) (cert : FnId → V → ℕ) (k : ℕ) (f : FnId) (Lin : Layout)
    (args : List E) (Out : List E → Layout → Prop) (n : ℕ) (ps : Reader → List Pop)
    (Q : FnId → Val → Prop) : Prop :=
  ∀ fp, ∃ (Lown : Layout) (rets : List E) (Lout : Layout), Out rets Lout ∧
    Within (Lout ++ Lown) fp n ∧ DisjL (Lout ++ Lown) ∧ ∀ rd, LowDef k rd →
      MemL rd (Lout ++ Lown ++ Lin) →
      RelAtInPE coreProgram fs cert rd Q (RegionL Lin) (RegionL Lout) fp n f args rets (ps rd)

/-- **`CompleteAtOP … Bd ps` by a tree satisfying `Every Q`.** -/
def CompleteAtOPE (fs : FnId → ℕ) (cert : FnId → V → ℕ) (k : ℕ) (f : FnId) (Lin : Layout)
    (args : List E) (Out : List E → Layout → Prop) (Bd : Option ℕ) (ps : Reader → List Pop)
    (Q : FnId → Val → Prop) : Prop :=
  ∀ fp, ∃ (n : ℕ) (Lown : Layout) (rets : List E) (Lout : Layout), Out rets Lout ∧
    Within (Lout ++ Lown) fp n ∧ DisjL (Lout ++ Lown) ∧ (∀ B ∈ Bd, n ≤ B) ∧ ∀ rd, LowDef k rd →
      MemL rd (Lout ++ Lown ++ Lin) →
      RelAtInPE coreProgram fs cert rd Q (RegionL Lin) (RegionL Lout) fp n f args rets (ps rd)

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ} {k : ℕ} {f : FnId} {Lin : Layout} {args : List E}
  {Out : List E → Layout → Prop} {n : ℕ} {ps : Reader → List Pop} {Q : FnId → Val → Prop}

theorem CompleteAtEPE.toEP (h : CompleteAtEPE fs cert k f Lin args Out n ps Q) :
    CompleteAtEP fs cert k f Lin args Out n ps := fun fp =>
  let ⟨Lown, rets, Lout, ho, hw, hd, hr⟩ := h fp
  ⟨Lown, rets, Lout, ho, hw, hd, fun rd hl hm => (hr rd hl hm).toP⟩

theorem CompleteAtOPE.toOP {Bd : Option ℕ} (h : CompleteAtOPE fs cert k f Lin args Out Bd ps Q) :
    CompleteAtOP fs cert k f Lin args Out Bd ps := fun fp =>
  let ⟨n, Lown, rets, Lout, ho, hw, hd, hn, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, ho, hw, hd, hn, fun rd hl hm => (hr rd hl hm).toP⟩

theorem CompleteAtEPE.toOPE {Bd : Option ℕ} (h : CompleteAtEPE fs cert k f Lin args Out n ps Q)
    (hn : ∀ B ∈ Bd, n ≤ B) : CompleteAtOPE fs cert k f Lin args Out Bd ps Q := fun fp =>
  let ⟨Lown, rets, Lout, ho, hw, hd, hr⟩ := h fp
  ⟨n, Lown, rets, Lout, ho, hw, hd, hn, hr⟩

/-- `CompleteAtEPE` from a tree whose size is shown equal to `B`. -/
theorem CompleteAtEPE.of_eq {B : ℕ}
    (h : ∀ fp, ∃ (n : ℕ) (Lown : Layout) (rets : List E) (Lout : Layout), Out rets Lout ∧
      Within (Lout ++ Lown) fp n ∧ DisjL (Lout ++ Lown) ∧ n = B ∧ ∀ rd, LowDef k rd →
        MemL rd (Lout ++ Lown ++ Lin) →
        RelAtInPE coreProgram fs cert rd Q (RegionL Lin) (RegionL Lout) fp n f args rets (ps rd)) :
    CompleteAtEPE fs cert k f Lin args Out B ps Q := fun fp =>
  let ⟨_, Lown, rets, Lout, ho, hw, hd, hn, hr⟩ := h fp
  hn ▸ ⟨Lown, rets, Lout, ho, hw, hd, hr⟩

theorem RelAtInPE.dmono {rd : Reader} {R D D' : ℕ → Prop} {fp n : ℕ} {rets : List E} {ps : List Pop}
    (h : RelAtInPE coreProgram fs cert rd Q R D fp n f args rets ps) (hD : ∀ i, D' i → D i) :
    RelAtInPE coreProgram fs cert rd Q R D' fp n f args rets ps :=
  let ⟨t, ⟨hn, hv, hb, hp, ht, hl, hd⟩, hT⟩ := h
  ⟨t, ⟨hn, hv, hb, hp, ht, hl, fun i hi => hd i (hD i hi)⟩, hT⟩

/-- **A callee every valid tree of which satisfies `Every Q`**, on the memories holding its caller's words. -/
theorem CompleteAtEP.withEvery (h : CompleteAtEP fs cert k f Lin args Out n ps)
    (hQ : ∀ rd, LowDef k rd → MemL rd Lin → ∀ (t : Tree) rets Lout, Out rets Lout → t.name = f →
      t.Valid coreProgram rd args rets → t.Every Q) :
    CompleteAtEPE fs cert k f Lin args Out n ps Q := fun fp =>
  let ⟨Lown, rets, Lout, ho, hw, hd, hr⟩ := h fp
  ⟨Lown, rets, Lout, ho, hw, hd, fun rd hl hm =>
    (hr rd hl hm).withEvery fun t hn hv => hQ rd hl (Main.memL_append.mp hm).2 t rets Lout ho hn hv⟩

/-- The entered callees are `CompleteAtEPE` at `ns k` words and their entries, a skipped one's are `[]`. -/
def KidsEPE (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (ns : Kid → ℕ) (Q : FnId → Val → Prop) :
    List Kid → List (Reader → List Pop) → Prop
  | k :: ks, p :: pss => (k.taken = true → CompleteAtEPE fs cert κ k.f k.Lin k.args k.Out (ns k) p Q) ∧
      (k.taken = false → ∀ rd, p rd = []) ∧ KidsEPE fs cert κ ns Q ks pss
  | [], [] => True
  | _, _ => False

theorem kidsFromInPE_dend {rd : Reader} {σ : Val} {R : ℕ → Prop} :
    ∀ (cs : List Call) (pss : List (List Pop)) (Dacc : ℕ → Prop) (b n : ℕ) {D D' : ℕ → Prop},
      (∀ i, D' i → D i) → KidsFromInPE coreProgram fs cert rd σ Q R Dacc cs pss b n D →
      KidsFromInPE coreProgram fs cert rd σ Q R Dacc cs pss b n D'
  | [], [], _, _, _, _, _, hD, ⟨hn, h⟩ => ⟨hn, fun i hi => h i (hD i hi)⟩
  | _ :: cs, _ :: pss, _, _, _, _, _, hD, ⟨m, n', Rk, Dk, hn, hR, hc, hk⟩ =>
      ⟨m, n', Rk, Dk, hn, hR, hc, kidsFromInPE_dend cs pss _ _ _ hD hk⟩
  | [], _ :: _, _, _, _, _, _, _, h | _ :: _, [], _, _, _, _, _, _, h => h.elim

/-- **Callees by trees of exactly `ns k` words with their entries, every node satisfying `Q`, placed in sequence
from `b`.** -/
theorem kidsFromInPE_of_kidsEPE (κ : ℕ) (ns : Kid → ℕ) : ∀ (ks : List Kid) (pss : List (Reader → List Pop)),
    KidsEPE fs cert κ ns Q ks pss → ∀ b : ℕ,
    ∃ (L : Layout) (outs : List (List E × Layout)), OutsOk ks outs ∧ Within L b (kidsN fs ns ks) ∧ DisjL L ∧
      OutsIn ks outs L ∧
      ∀ (rd : Reader) (σ : Val) (cs : List Call) (R Dacc : ℕ → Prop), CallsMatch σ cs ks outs →
        LowDef κ rd → MemL rd L → MemL rd (Kid.lins ks) → RegionsOk R Dacc ks outs →
        KidsFromInPE coreProgram fs cert rd σ Q R Dacc cs (pss.map (· rd)) b (kidsN fs ns ks)
          (fun i => Dacc i ∨ outRegion ks outs i)
  | [], [], _, b => ⟨[], [], trivial, fun _ h => by simp at h, disj_nil, trivial,
      fun rd σ cs R Dacc hc _ _ _ _ => by
      match cs, hc with
      | [], _ => exact ⟨rfl, fun i hi => hi.elim id fun h => h.elim⟩⟩
  | k :: ks, p :: pss, hok, b => by
    have hN : kidsN fs ns (k :: ks) = (if k.taken then ns k else fs (tailKey k.f)) + kidsN fs ns ks := by
      simp [kidsN]
    by_cases ht : k.taken = true
    · obtain ⟨Lown, rets, Lout, hout, hw, hd, hrel⟩ := hok.1 ht b
      obtain ⟨L, outs, ho, hW, hD, hI, hK⟩ := kidsFromInPE_of_kidsEPE κ ns ks pss hok.2.2 (b + ns k)
      rw [hN]
      simp only [ht, ↓reduceIte]
      refine ⟨Lout ++ Lown ++ L, (rets, Lout) :: outs, ⟨fun _ => hout, ho⟩, ?_,
        disj_append hd hD hw hW le_rfl,
        ⟨fun _ q hq => by simp [hq], hI.mono fun q hq => by simp [hq]⟩, ?_⟩
      · rw [within_append]
        exact ⟨hw.mono le_rfl (by omega), hW.mono (by omega) (by omega)⟩
      · intro rd σ cs R Dacc hc hlow hL hLin hRg
        match cs, hc with
        | c :: cs, ⟨hf, hct, hcar, hc⟩ =>
          obtain ⟨hL1, hL2⟩ := Main.memL_append.mp hL
          simp only [Kid.lins, List.flatMap_cons] at hLin
          obtain ⟨hLk, hLs⟩ := Main.memL_append.mp hLin
          obtain ⟨hR1, hR2⟩ := hRg
          obtain ⟨ha, hr⟩ := hcar ht
          refine ⟨ns k, kidsN fs ns ks, RegionL k.Lin, RegionL Lout, rfl, hR1 ht, ?_, ?_⟩
          · rw [hct]
            simp only [ht, ↓reduceIte]
            rw [hf, ha, hr]
            exact hrel rd hlow (Main.memL_append.mpr ⟨hL1, hLk⟩)
          · refine kidsFromInPE_dend cs _ _ _ _ ?_ (hK rd σ cs R _ hc hlow hL2 hLs ?_)
            · intro i hi
              rcases hi with hi | ⟨_, hi⟩ | hi
              · exact Or.inl (Or.inl hi)
              · exact Or.inl (Or.inr ⟨by rw [hct]; exact ht, hi⟩)
              · exact Or.inr hi
            · simpa [hct] using hR2
    · obtain ⟨L, outs, ho, hW, hD, hI, hK⟩ :=
        kidsFromInPE_of_kidsEPE κ ns ks pss hok.2.2 (b + fs (tailKey k.f))
      rw [hN]
      simp only [ht, Bool.false_eq_true, ↓reduceIte]
      refine ⟨L, ([], []) :: outs, ⟨fun h => absurd h ht, ho⟩,
        hW.mono (by omega) (by omega), hD, ⟨fun h => absurd h ht, hI⟩, ?_⟩
      intro rd σ cs R Dacc hc hlow hL hLin hRg
      have ht' : k.taken = false := by simpa using ht
      match cs, hc with
      | c :: cs, ⟨hf, hct, _, hc⟩ =>
        simp only [Kid.lins, List.flatMap_cons] at hLin
        refine ⟨fs (tailKey k.f), kidsN fs ns ks, fun _ => False, fun _ => False, rfl, fun _ h => h.elim, ?_, ?_⟩
        · rw [hct, ht']
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨by rw [hf], hok.2.1 ht' rd⟩
        · refine kidsFromInPE_dend cs _ _ _ _ ?_
            (hK rd σ cs R _ hc hlow hL (Main.memL_append.mp hLin).2 ?_)
          · intro i hi
            rcases hi with hi | ⟨h, _⟩ | hi
            · exact Or.inl (Or.inl hi)
            · exact absurd h ht
            · exact Or.inr hi
          · have := hRg.2
            simp only [hct, ht, Bool.false_eq_true, false_and, or_false] at this ⊢
            exact this
  | [], _ :: _, h, _ | _ :: _, [], h, _ => h.elim

end
end LeanVM.Guest.Functions
