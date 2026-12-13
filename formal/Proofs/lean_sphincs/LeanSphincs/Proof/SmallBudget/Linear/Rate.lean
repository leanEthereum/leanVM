module

public import LeanSphincs.Proof.SmallBudget.Linear.Invariant

@[expose] public section

/-! Contact counts of the linear potential: the leaf count bounds the contacts of a retained key, a
contact arms the potential, and the inputs of the classes A and B are second-order inputs. -/

open OracleComp OracleSpec ENNReal

namespace leanSphincs.Security.PotentialA

variable [Params]

open Concrete HiddenGraph HiddenDebt HiddenBridge EncodingCode

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
attribute [local instance] Classical.propDecidable

namespace Ctx

variable (K : Ctx)

theorem leafCount_le_contactCount (s : St) {l : OtsKey} (hl : Retained l) :
    K.leafCount s l ≤ K.contactCount s := by
  unfold contactCount
  calc K.leafCount s l = if Retained l then K.leafCount s l else 0 := by rw [ite_eq_left hl]
    _ ≤ _ := Finset.single_le_sum (f := fun l => if Retained l then K.leafCount s l else 0)
        (fun _ _ => bot_le) (Finset.mem_univ l)

theorem encard_le_leafCount (s : St) {l : OtsKey} (hnb : ¬K.BadLeaf s l) (i : ChainIndex) :
    ((K.ContactB s l i).encard : ℝ≥0∞) ≤ K.leafCount s l := by
  unfold leafCount
  rw [ite_eq_right hnb]
  exact Finset.single_le_sum (f := fun i => ((K.ContactB s l i).encard : ℝ≥0∞)) (fun _ _ => bot_le)
    (Finset.mem_univ i)

theorem nonempty_le_leafCount (s : St) {l : OtsKey} (hnb : ¬K.BadLeaf s l) :
    ∑ i, (if (K.ContactB s l i).Nonempty then (1 : ℝ≥0∞) else 0) ≤ K.leafCount s l := by
  unfold leafCount
  rw [ite_eq_right hnb]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with hne
  · rw [← ENat.toENNReal_one, ENat.toENNReal_le]
    exact Set.one_le_encard_iff_nonempty.2 hne
  · exact bot_le

theorem armed_of_contact {s : St} {l : OtsKey} (hl : Retained l) (hnb : ¬K.BadLeaf s l) {i : ChainIndex}
    (hne : (K.ContactB s l i).Nonempty) : K.Armed s :=
  ⟨l, hl, hnb, Or.inr ⟨i, hne⟩⟩

/-! ### Second-order inputs -/

theorem secondOrder_of_isA {l : OtsKey} {i : ChainIndex} {x : HashInput} (h : K.IsA l i x) :
    SecondOrderInput K.p K.R x := by
  obtain ⟨st, pay, hst, rfl⟩ := h
  refine Or.inl ⟨l.1, l.2.1, l.2.2, i, st, pay, rfl, fun h' => ?_⟩
  have : (K.w l i).val ≤ st.val := h'.2
  omega

theorem secondOrder_of_isB {l : OtsKey} {i : ChainIndex} {v : Digest} {x : HashInput} (h : K.IsB l i v x) :
    SecondOrderInput K.p K.R x := by
  obtain ⟨st, hst, rfl⟩ := h
  refine Or.inl ⟨l.1, l.2.1, l.2.2, i, st, v, rfl, fun h' => ?_⟩
  have : (K.w l i).val ≤ st.val := h'.2
  omega

end Ctx

end leanSphincs.Security.PotentialA
