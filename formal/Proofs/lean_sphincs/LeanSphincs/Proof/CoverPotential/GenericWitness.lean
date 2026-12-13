module

public import LeanSphincs.Proof.CoverPotential.OneCoin

@[expose] public section

/-! The one-coin FORS potential of the scan signer with a generic monotone witness `W` of a target view and a
multiset of disclosed views. It is the potential of `Proof/CoverPotential/OneCoin.lean` with `W` in place of
the cover witness, a monotone gate in place of the decided-hit test, and no cap term. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.ForsPotential

variable [Params]

open leanSphincs.Base
open Concrete HiddenGraph HiddenCost HiddenDebt GraphView Domination ForsPrice ForsSigner leanSphincs.Base.Domination

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.constructorNameAsVariable false
attribute [local instance] Classical.propDecidable

/-! ### Witnesses and their prices -/

def WitnessProps (W : View → Multiset View → ℝ≥0∞) : Prop := ∀ v, MonoFin (W v)

/-- The fresh-digest price of a witness. -/
noncomputable def priceW (W : View → Multiset View → ℝ≥0∞) (D : Multiset View) : ℝ≥0∞ :=
  landing * freshAvg Finset.univ fun v => W v D

noncomputable def excessW (W : View → Multiset View → ℝ≥0∞) (b0 : ℝ≥0∞) (D : Multiset View) : ℝ≥0∞ :=
  priceW W D - b0

theorem priceW_props {W : View → Multiset View → ℝ≥0∞} (hW : WitnessProps W) : MonoFin (priceW W) := by
  refine ⟨fun a b hab => ?_, fun D => ?_⟩
  · unfold priceW
    exact mul_le_mul_right (freshAvg_mono _ fun v _ => (hW v).1 a b hab) _
  · unfold priceW
    refine ENNReal.mul_ne_top (ne_top_of_le_ne_top ENNReal.one_ne_top landing_le_one) ?_
    exact freshAvg_ne_top Finset.univ_nonempty fun v => (hW v).2 D

theorem excessW_props {W : View → Multiset View → ℝ≥0∞} (hW : WitnessProps W) {b0 : ℝ≥0∞} (_hb0 : b0 ≠ ⊤) :
    MonoFin (excessW W b0) := by
  refine ⟨fun a b hab => tsub_le_tsub_right ((priceW_props hW).1 a b hab) b0, fun D => ?_⟩
  unfold excessW
  exact ne_top_of_le_ne_top ((priceW_props hW).2 D) tsub_le_self

/-! ### The potential -/

section DefsG

variable (parameter : PublicParameter) (data : PublicData) (W : View → Multiset View → ℝ≥0∞)
  (wbar b0 : ℝ≥0∞) (Fail : Finset (Fin (2 ^ subtreeHeight)))

noncomputable def candValueG (s : State) (Ms : List Message) (L : QueryLog SigningSpec) (d : Multiset View)
    (n k : ℕ) (p : Pair) : ℝ≥0∞ :=
  termO parameter data wbar s Ms L (· = p) (W (pview parameter data s p)) d n k

noncomputable def hValueG (s : State) (Ms : List Message) (L : QueryLog SigningSpec) (d : Multiset View) (n k : ℕ) :
    ℝ≥0∞ :=
  termO parameter data wbar s Ms L (fun _ => False) (excessW W b0) d n k

/-- The value of a candidate: one at a failing index, its forecast otherwise; zero once signed. -/
noncomputable def candG (s : State) (Ms : List Message) (L : QueryLog SigningSpec) (d : Multiset View) (n k : ℕ)
    (p : Pair) : ℝ≥0∞ :=
  if Unsigned L p then
    (if (pview parameter data s p).1 ∈ Fail then 1 else candValueG parameter data W wbar s Ms L d n k p)
  else 0

noncomputable def coreG (s : State) (P : List Pair) (Ms : List Message) (L : QueryLog SigningSpec)
    (d : Multiset View) (n k : ℕ) : ℝ≥0∞ :=
  (P.map (candG parameter data W wbar Fail s Ms L d n k)).sum +
    k * (hValueG parameter data W wbar b0 s Ms L d n k + failMass Fail) + n * failMass Fail

variable (gate : State → Prop)

/-- The generic potential: zero once the gate is on or the signature limit is passed. -/
noncomputable def potG (s : State) (P : List Pair) (Ms : List Message) (L : QueryLog SigningSpec)
    (d : Multiset View) (k : ℕ) : ℝ≥0∞ :=
  if gate s ∨ signatureLimit < L.length then 0
  else coreG parameter data W wbar b0 Fail s P Ms L d (signatureLimit - L.length) k

end DefsG

end leanSphincs.Security.ForsPotential
