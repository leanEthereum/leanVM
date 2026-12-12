module

public import LeanSphincs.Proof.SmallBudget.Linear.FreshAnswer

@[expose] public section

/-! The invariant of the linear potential, and the contact weights through an exposure
(`D = digestBits`, 144). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.PotentialA

variable [Params]

open Concrete HiddenGraph HiddenDebt HiddenBridge EncodingCode

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable

namespace Ctx

variable (K : Ctx)

/-! ### The invariant -/

/-- Coordinates known from the start: the chain values at and above the prepared word of a retained key. -/
def Anchor (c : Coordinate) : Prop := AboveWord K.R c

/-- The invariant: the prepared cache is kept, the anchors hold their values, and every fresh parsed input
whose incoming coordinate is still unexposed carries its guess record. -/
structure Inv (s : St) : Prop where
  prepared : Prepared K.initial s
  anchored : ∀ c, K.Anchor c → s.known c = some (K.F c)
  guessed : ∀ x u q, K.Fr s x u → HiddenGraph.parse K.p (candidateActive) x = some q →
    s.known q.1.inputCoordinate = none → (q.1.inputCoordinate, q.2) ∈ s.guesses

variable {K} in
theorem Inv.expose {s : St} (h : K.Inv s) (c : Coordinate) (v : Digest) (hc : s.known c = none) :
    K.Inv (s.expose c v) where
  prepared := h.prepared
  anchored c' hc' := by
    have hne : c' ≠ c := by
      rintro rfl
      rw [h.anchored c' hc'] at hc
      cases hc
    have hk : (s.expose c v).known c' = s.known c' := by simp [DebtState.expose, hne]
    rw [hk]
    exact h.anchored c' hc'
  guessed x u q hfr hp hk := by
    refine h.guessed x u q hfr hp ?_
    by_cases hne : q.1.inputCoordinate = c
    · rw [hne]
      exact hc
    · have hk' : (s.expose c v).known q.1.inputCoordinate = s.known q.1.inputCoordinate := by
        simp [DebtState.expose, hne]
      rw [← hk']
      exact hk

variable {K} in
theorem Inv.record {s : St} (h : K.Inv s) (g : Coordinate × Digest) : K.Inv (s.record g) where
  prepared := h.prepared
  anchored := h.anchored
  guessed x u q hfr hp hk := List.mem_cons_of_mem _ (h.guessed x u q hfr hp hk)

variable {K} in
theorem Inv.store {s : St} (h : K.Inv s) (x : HashInput) (u : HashOutput) (hx : s.cache x = none)
    (hguess : ∀ q, HiddenGraph.parse K.p (candidateActive) x = some q →
      s.known q.1.inputCoordinate = none → (q.1.inputCoordinate, q.2) ∈ s.guesses) :
    K.Inv (s.store x u) where
  prepared := prepared_store K.initial s h.prepared x u hx
  anchored := h.anchored
  guessed y w q hfr hp hk := by
    have hi := initial_none_of_fresh K.initial s h.prepared x hx
    rcases (K.fr_store u hx hi).1 hfr with hfr | ⟨rfl, -⟩
    · exact h.guessed y w q hfr hp hk
    · exact hguess q hp hk

/-! ### Exposures -/

theorem sum_nu_digest : ∑ _v : Digest, ν = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_digest_ennreal, mul_comm, ν_mul_space]

theorem sum_nu_ite (t : Digest) : ∑ v : Digest, ν * (if t = v then (1 : ℝ≥0∞) else 0) = ν := by
  simp only [mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq Finset.univ t, ite_eq_left (Finset.mem_univ _)]

theorem cw_congr1 {s s' : St} (f : FIn) (hfr : ∀ u, K.Fr s' (f.input K.p) u ↔ K.Fr s (f.input K.p) u)
    (hk : s'.known f.outC = s.known f.outC) : K.cw s' f = K.cw s f := by
  have hFC : K.FC s' f ↔ K.FC s f := by simp only [FC, hfr, hk]
  have hLat : K.Lat s' f ↔ K.Lat s f := by simp only [Lat, FE, hfr, hk]
  simp only [cw, hFC, hLat]

theorem cw_expose_ne (s : St) (c : Coordinate) (v : Digest) (f : FIn) (hf : f.outC ≠ c) :
    K.cw (s.expose c v) f = K.cw s f :=
  K.cw_congr1 f (fun _ => Iff.rfl) (by simp [DebtState.expose, hf])

theorem mean_cw (s : St) (c : Coordinate) (hc : s.known c = none) (f : FIn) :
    ∑ v : Digest, ν * K.cw (s.expose c v) f = K.cw s f := by
  by_cases hf : f.outC = c
  · have hFC : ¬K.FC s f := fun ⟨_, w, _, hw, _⟩ => by rw [hf, hc] at hw; cases hw
    have hkv : ∀ v, (s.expose c v).known f.outC = some v := fun v => by
      rw [hf]
      simp [DebtState.expose]
    have hLat' : ∀ v, ¬K.Lat (s.expose c v) f := fun v hl => by
      have h3 := hl.2
      rw [hkv v] at h3
      cases h3
    by_cases hfe : K.FE s f
    · obtain ⟨u, hu⟩ := hfe
      have hLat : K.Lat s f := ⟨⟨u, hu⟩, by rw [hf, hc]⟩
      have hcw : K.cw s f = ν := by simp only [cw, hFC, hLat, ite_false, ite_true]
      have hcw' : ∀ v, K.cw (s.expose c v) f = if truncateHash u = v then 1 else 0 := fun v => by
        have hFC' : K.FC (s.expose c v) f ↔ truncateHash u = v := by
          constructor
          · rintro ⟨u', w, hu', hw, ht⟩
            have hfr : K.Fr s (f.input K.p) u' := hu'
            have heq : u' = u := by
              have h1 := hfr.1
              have h2 := hu.1
              rw [h1] at h2
              exact Option.some.inj h2
            rw [hkv v] at hw
            cases hw
            rw [← heq]
            exact ht
          · intro ht
            exact ⟨u, v, hu, hkv v, ht⟩
        by_cases ht : truncateHash u = v
        · simp only [cw, hFC'.2 ht, ite_true, ht]
        · simp only [cw, (not_congr hFC').2 ht, hLat' v, ite_false, ht]
      rw [hcw]
      simp only [hcw']
      exact sum_nu_ite _
    · have h0 : K.cw s f = 0 := by
        have h2 : ¬K.Lat s f := fun hl => hfe hl.1
        simp only [cw, hFC, h2, ite_false]
      have h0' : ∀ v, K.cw (s.expose c v) f = 0 := fun v => by
        have h1 : ¬K.FC (s.expose c v) f := fun ⟨u, w, hu, _⟩ => hfe ⟨u, hu⟩
        simp only [cw, h1, hLat' v, ite_false]
      simp only [h0, h0', mul_zero, Finset.sum_const_zero]
  · simp only [K.cw_expose_ne s c _ f hf]
    rw [← Finset.sum_mul, sum_nu_digest, one_mul]

end Ctx

end leanSphincs.Security.PotentialA
