/-
  LeanVM.Guest.B1.Place.OsKidsB

  `OsKids` within bounds: the callees in sequence, each entered one's tree within its name's bound
  `Bk`, so that the total is bounded before the memory. Ported from mumbai's
  `B1/Whir/OsKidsBd.lean`, the bounds by name.
-/

module

public import LeanVM.Guest.B1.Place.OsKids

/-!
# Callees in sequence within bounds

* `os_kids_blockB`: `os_kids_block` with the callees `CompleteAtB … (Bk c.f)`; the total is at most
  the calls' `max (fs (tailKey c.f)) (Bk c.f)` (a skipped call costs its tail frame).
* `OsCompleteAtPB`: `OsCompleteAtP` within `B`; `os_kidsFromIn_onePB` places one.
-/

namespace LeanVM.Guest.B1

open LeanVM.Parameters LeanVM.Semantics LeanVM.Guest.Core LeanVM.Guest.Memory
open LeanVM.Guest.B1.Main (Layout MemL RegionL)

@[expose] public section

variable {fs : FnId → ℕ} {cert : FnId → V → ℕ}

/-- The callees' bound is at most the calls' larger of frame and bound. -/
theorem os_kidsBound_le (σ : Val) (Lk : Layout) (Bk : FnId → ℕ) (cs : List Call) :
    kidsBound fs (fun k => Bk k.f) (osKidsOf σ Lk cs) ≤ (cs.map fun c => max (fs (tailKey c.f)) (Bk c.f)).sum := by
  induction cs with
  | nil => simp [kidsBound, osKidsOf]
  | cons c cs ih =>
    simp only [kidsBound, osKidsOf, List.map_cons, List.sum_cons] at ih ⊢
    refine Nat.add_le_add ?_ ih
    split
    · exact le_max_right _ _
    · exact le_max_left _ _

/-- **Calls complete on fixed words within their bounds**, placed from `b`. -/
theorem os_kids_blockB (κ : ℕ) (Lk : Layout) (σ : Val) (cs : List Call) (Bk : FnId → ℕ)
    (hc : ∀ c ∈ cs, c.taken = true →
      CompleteAtB fs cert κ c.f Lk (c.args.map σ) (Returns (c.rets.map σ)) (Bk c.f))
    (b : ℕ) :
    ∃ (N : ℕ) (L : Layout), Within L b N ∧ DisjL L ∧ N ≤ (cs.map fun c => max (fs (tailKey c.f)) (Bk c.f)).sum ∧
      ∀ (rd : Reader) (R Dacc : ℕ → Prop), LowDef κ rd →
      MemL rd L → MemL rd Lk → (∀ i, RegionL Lk i → R i ∨ Dacc i) →
      KidsFromIn coreProgram fs cert rd σ R Dacc cs b N (fun _ => False) := by
  obtain ⟨N, L, outs, ho, hW, hD, hN, -, hK⟩ := kidsFromIn_of_kidsB (fs := fs) (cert := cert) κ
    (fun k => Bk k.f) (osKidsOf σ Lk cs)
    (fun k hk ht => by
      obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hk
      exact hc c hc' ht) b
  refine ⟨N, L, hW, hD, le_trans hN (os_kidsBound_le σ Lk Bk cs), fun rd R Dacc hlow hL hLk hR =>
    kidsFromIn_dend _ _ _ _ (fun _ h => h.elim) (hK rd σ cs R Dacc (os_callsMatch_map σ Lk cs outs ho) hlow hL ?_ ?_)⟩
  · intro q hq
    obtain ⟨k, hk, hq⟩ := List.mem_flatMap.mp hq
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hk
    exact hLk q hq
  · refine regionsOk_of fun k hk _ i hi => ?_
    obtain ⟨c, -, rfl⟩ := List.mem_map.mp hk
    exact hR i hi

/-- **`OsCompleteAtP` within `B` words.** -/
def OsCompleteAtPB (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (f : FnId) (Lin : ℕ → Layout)
    (args rets : List E) (Lout : ℕ → Layout) (B : ℕ) : Prop :=
  ∀ fp, ∃ (n : ℕ) (Lown : Layout), Within (Lout fp ++ Lown) fp n ∧ DisjL (Lout fp ++ Lown) ∧ n ≤ B ∧
    ∀ rd, LowDef κ rd → MemL rd (Lout fp ++ Lown ++ Lin fp) →
      RelAtIn coreProgram fs cert rd (RegionL (Lin fp)) (RegionL (Lout fp)) fp n f args rets

/-- **One such callee within `B`**, placed at `b`, claiming its buffers. -/
theorem os_kidsFromIn_onePB {κ : ℕ} {f : FnId} {Lin : ℕ → Layout} {args rets : List E}
    {Lout : ℕ → Layout} {B : ℕ}
    (h : OsCompleteAtPB fs cert κ f Lin args rets Lout B) (σ : Val) (c : Call) (hf : c.f = f) (ht : c.taken = true)
    (ha : c.args.map σ = args) (hr : c.rets.map σ = rets) (b : ℕ) :
    ∃ (n : ℕ) (Lown : Layout), Within (Lout b ++ Lown) b n ∧ DisjL (Lout b ++ Lown) ∧ n ≤ B ∧
      ∀ (rd : Reader) (R Dacc : ℕ → Prop), LowDef κ rd → MemL rd (Lout b ++ Lown) → MemL rd (Lin b) →
        (∀ i, RegionL (Lin b) i → R i ∨ Dacc i) →
        KidsFromIn coreProgram fs cert rd σ R Dacc [c] b n (RegionL (Lout b)) := by
  obtain ⟨n, Lown, hW, hD, hn, hrel⟩ := h b
  refine ⟨n, Lown, hW, hD, hn, fun rd R Dacc hlow hL hLin hR =>
    ⟨n, 0, RegionL (Lin b), RegionL (Lout b), by omega, hR, ?_, ⟨rfl, fun i hi => Or.inr ⟨ht, hi⟩⟩⟩⟩
  simp only [ht, ↓reduceIte]
  rw [hf, ha, hr]
  exact hrel rd hlow (Main.memL_append.mpr ⟨hL, hLin⟩)

/-- `OsLvKOk` within the bounds `Bk` by name. -/
structure OsLvKOkB (fs : FnId → ℕ) (cert : FnId → V → ℕ) (κ : ℕ) (σ : Val) (Lk : Layout)
    (W S : ℕ → Layout) (Bk : FnId → ℕ) (k : OsLvK) : Prop where
  A : ∀ c ∈ k.A, c.taken = true →
    CompleteAtB fs cert κ c.f Lk (c.args.map σ) (Returns (c.rets.map σ)) (Bk c.f)
  taken : k.sq.taken = true
  sq : OsCompleteAtPB fs cert κ k.sq.f (fun p => Lk ++ W p) (k.sq.args.map σ) (k.sq.rets.map σ) S
    (Bk k.sq.f)
  B : ∀ p, ∀ c ∈ k.B, c.taken = true →
    CompleteAtB fs cert κ c.f (Lk ++ W p ++ S p) (c.args.map σ) (Returns (c.rets.map σ)) (Bk c.f)

end
end LeanVM.Guest.B1
