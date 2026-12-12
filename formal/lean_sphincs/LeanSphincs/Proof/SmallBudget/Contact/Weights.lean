module

public import LeanSphincs.Proof.SmallBudget.Contact.RunFacts

@[expose] public section

/-! Recorded contact weights with coefficients: the sum `Σ_f [recorded] g(f) cw(f)` over FORS leaf queries. A
fresh query changes the contact weight of the FORS leaf it is the input of and of no other (`cw_store_new`,
`cw_store_other`). -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.PotentialA

variable [Params]

open Concrete HiddenGraph HiddenDebt HiddenBridge

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
attribute [local instance] Classical.propDecidable

namespace Ctx

variable (K : Ctx)

/-- The recorded contact weights with coefficients `g`. -/
noncomputable def wsum (g : FIn → ℝ≥0∞) (s : St) : ℝ≥0∞ := ∑ f, if Recd s f then g f * K.cw s f else 0

theorem cw_store_new {s : St} {x : HashInput} (u : HashOutput) (hx : s.cache x = none) (hi : K.initial x = none)
    {f : FIn} (hxf : x = f.input K.p) : K.cw (s.store x u) f = cwNew s f (truncateHash u) := by
  have hnfe : ¬K.FE s f := fun ⟨w, hw⟩ => by
    have h1 := hw.1
    rw [← hxf, hx] at h1
    cases h1
  have hnfc : ¬K.FC s f := fun ⟨w, _, hw, _⟩ => hnfe ⟨w, hw⟩
  have hnlat : ¬K.Lat s f := fun hl => hnfe hl.1
  have hFC : K.FC (s.store x u) f ↔ ∃ w, s.known f.outC = some w ∧ truncateHash u = w := by
    rw [K.fc_store u hx hi f]
    simp only [hnfc, false_or]
    exact ⟨fun h => h.2, fun h => ⟨hxf, h⟩⟩
  have hLat : K.Lat (s.store x u) f ↔ s.known f.outC = none := by
    rw [K.lat_store u hx hi f]
    simp only [hnlat, false_or]
    exact ⟨fun h => h.2, fun h => ⟨hxf, h⟩⟩
  unfold cw cwNew
  cases hk : s.known f.outC with
  | none =>
      have h1 : ¬K.FC (s.store x u) f := fun h => by
        obtain ⟨w, hw, _⟩ := hFC.1 h
        rw [hk] at hw
        cases hw
      rw [ite_eq_right h1, ite_eq_left (hLat.2 hk), ite_eq_left rfl]
  | some w =>
      have h2 : ¬K.Lat (s.store x u) f := fun h => by
        have := hLat.1 h
        rw [hk] at this
        cases this
      simp only [reduceCtorEq, ite_false, Option.some.injEq]
      by_cases ht : w = truncateHash u
      · rw [ite_eq_left (hFC.2 ⟨w, hk, ht.symm⟩), ite_eq_left ht]
      · rw [ite_eq_right (fun h => by
          obtain ⟨w', hw', ht'⟩ := hFC.1 h
          rw [hk] at hw'
          cases hw'
          exact ht ht'.symm), ite_eq_right h2, ite_eq_right ht]

theorem cw_store_other {s : St} {x : HashInput} (u : HashOutput) (hx : s.cache x = none) (hi : K.initial x = none)
    {f : FIn} (hxf : x ≠ f.input K.p) : K.cw (s.store x u) f = K.cw s f := by
  refine K.cw_congr1 f (fun w => ?_) rfl
  rw [K.fr_store u hx hi]
  constructor
  · rintro (h | ⟨h, _⟩)
    · exact h
    · exact absurd h.symm hxf
  · exact Or.inl

section Model

variable (M : HiddenRows.Model HashInput HashOutput Address Coordinate)
  (hMp : M.parse = HiddenGraph.parse K.p (candidateActive))
  (hMi : M.incoming = Address.inputCoordinate)

include hMp hMi in
theorem input_of_guess {x : HashInput} {a : Address} {v : Digest} (hp : M.parse x = some (a, v)) {f : FIn}
    (hf : (M.incoming a, v) = (f.inC, f.v)) : x = f.input K.p := by
  rw [hMp] at hp
  obtain ⟨hx, -⟩ := (parse_some_iff _ _ x (a, v)).1 hp
  rw [hMi] at hf
  cases a with
  | chain lay tree leaf chainIdx step =>
      simp only [Address.inputCoordinate, FIn.inC, Prod.mk.injEq] at hf
      cases hf.1
  | fleaf index κ leaf =>
      rw [fin_eq_of_inC hf, hx]
      rfl

end Model

end Ctx

end leanSphincs.Security.PotentialA
