module

public import LeanSphincs.Proof.SmallBudget.Linear.Potential

@[expose] public section

/-! Helpers for a fresh answer against the linear potential: the contact weight of a new query
(`cwNew`) and its mean, and the counts of the marked digests (`D = digestBits`, 144). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.PotentialA

variable [Params]

open Concrete HiddenGraph HiddenDebt HiddenBridge EncodingCode

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable

namespace Ctx

variable (K : Ctx)

/-- The contact weight of a new query with truncated answer `t`. -/
noncomputable def cwNew (s : St) (f : FIn) (t : Digest) : ℝ≥0∞ :=
  if s.known f.outC = none then ν else if s.known f.outC = some t then 1 else 0

theorem meanD_cwNew (s : St) (f : FIn) (C : ℝ≥0∞) : meanD (fun t => cwNew s f t * C) = ν * C := by
  unfold cwNew
  cases hk : s.known f.outC with
  | none => simp only [ite_true, meanD_const]
  | some w =>
      simp only [reduceCtorEq, ite_false, Option.some.injEq, ite_mul, one_mul, zero_mul]
      rw [meanD_ite_eq w (fun t => w = t) (fun t => eq_comm)]

theorem cw_of_not_fe {s : St} {f : FIn} (h : ¬K.FE s f) : K.cw s f = 0 := by
  have h1 : ¬K.FC s f := fun ⟨u, w, hu, _⟩ => h ⟨u, hu⟩
  have h2 : ¬K.Lat s f := fun hl => h hl.1
  simp only [cw, h1, h2, ite_false]

theorem leafCount_le_of {s s' : St} {l : OtsKey} (hc : ∀ i, K.ContactB s' l i = K.ContactB s l i)
    (hb : K.BadLeaf s l → K.BadLeaf s' l) : K.leafCount s' l ≤ K.leafCount s l := by
  unfold leafCount
  by_cases h' : K.BadLeaf s' l
  · rw [ite_eq_left h']
    exact bot_le
  · rw [ite_eq_right h', ite_eq_right (fun h => h' (hb h))]
    simp only [hc, le_refl]

theorem armedAt_of_le {s s' : St} {l : OtsKey} (hc : ∀ i, K.ContactB s' l i = K.ContactB s l i)
    (hm : ∀ i, K.Marker s' l i ↔ K.Marker s l i) (hb : K.BadLeaf s l → K.BadLeaf s' l)
    (h : K.ArmedAt s' l) : K.ArmedAt s l := by
  obtain ⟨hn, hr⟩ := h
  refine ⟨fun h => hn (hb h), ?_⟩
  simpa only [hc, hm] using hr

theorem meanD_sum {ι : Type} (S : Finset ι) (f : ι → Digest → ℝ≥0∞) :
    meanD (fun t => ∑ j ∈ S, f j t) = ∑ j ∈ S, meanD (f j) := by
  simp only [meanD]
  rw [Finset.sum_comm, Finset.mul_sum]

theorem markSet_card_le (l : OtsKey) (i : ChainIndex) : ((K.markSet l i).card : ℝ≥0∞) ≤ unitNeighborBound := by
  have h1 := decodingDigests_card_le (unitNeighbors (K.w l) i)
  have h2 := unitNeighbors_card_le (K.w l) i
  exact_mod_cast h1.trans h2

theorem markAll_card_le (l : OtsKey) : ((K.markAll l).card : ℝ≥0∞) ≤ neighborBound := by
  have h1 := decodingDigests_card_le (allUnitNeighbors (K.w l))
  have h2 := allUnitNeighbors_card_le (K.w l)
  exact_mod_cast h1.trans h2

theorem markSet_subset (l : OtsKey) (i : ChainIndex) {t : Digest} (h : t ∈ K.markSet l i) : t ∈ K.markAll l := by
  obtain ⟨word, hw, hd⟩ := mem_decodingDigests.1 h
  exact mem_decodingDigests.2 ⟨word, mem_allUnitNeighbors.2 ⟨i, mem_unitNeighbors.1 hw⟩, hd⟩

end Ctx

end leanSphincs.Security.PotentialA
