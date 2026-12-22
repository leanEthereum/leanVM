module

public import ProverAsm.Model.Table.Prove
public import ProverAsm.Model.Table.Chain
import Mathlib.Tactic.Ring

/-!
# The driver's pieces

Scripts in sequence (`Script.bind_assoc`, `sendList_append`), the round's messages table by table
(`messages_eq`), `shrink_eq_high` on the equality weights (`shrinkEqHigh_eqTable`), and
`round_polynomial`'s coefficients (`roundPolynomial_eq`).
-/

@[expose] public section

namespace ProverAsm.Model.Table

open LeanVM.Parameters LeanVM.Prover LeanVM.Protocol.Verifier

/-! ## Scripts -/

theorem Script.bind_assoc {α β γ : Type} (p : Script α) (f : α → Script β) (g : β → Script γ) :
    (p.bind f).bind g = p.bind fun a ↦ (f a).bind g := by
  induction p with
  | ret a => rfl
  | send x k ih => exact congrArg (Script.send x) ih
  | sample k ih => exact congrArg Script.sample (funext ih)
  | grind k ih => exact congrArg Script.grind ih
  | commit w k ih => exact congrArg (Script.commit w) ih
  | query k ih => exact congrArg Script.query (funext ih)

theorem sendList_append (a b : List E) :
    (Script.sendList a).bind (fun _ ↦ Script.sendList b) = Script.sendList (a ++ b) := by
  induction a with
  | nil => rfl
  | cons x a ih => exact congrArg (Script.send x) ih

/-! ## Sums over the six tables -/

theorem list_sum_getD {α : Type} [Inhabited α] (ts : List α) (g : α → E) :
    (ts.map g).sum = ∑ t ∈ Finset.range ts.length, g (ts.getD t default) := by
  induction ts with
  | nil => simp
  | cons a ts ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Finset.sum_range_succ']
    simp [add_comm]

/-! ## The messages -/

theorem message_waiting (t : Table) (eqr : Array E) (m : Nat) (zeta w : E) :
    t.message eqr m zeta w = ((t.message eqr m zeta 0).1, (t.message eqr m zeta 0).2.1,
      w + (t.message eqr m zeta 0).2.2) := by
  unfold Table.message
  split <;> simp

theorem messages_eq (eqr : Array E) (m : Nat) (zeta : E) :
    ∀ (ts : List Table) (w : E),
      messages eqr m zeta ts w =
        (((ts.map fun t ↦ if m < t.tau then t.weight * (t.message eqr m zeta 0).1.1 else 0).sum,
          (ts.map fun t ↦ if m < t.tau then t.weight * (t.message eqr m zeta 0).1.2 else 0).sum),
          ts.map (fun t ↦ if m < t.tau then (t.message eqr m zeta 0).2.1 else t),
          w + (ts.map fun t ↦ if m < t.tau then (t.message eqr m zeta 0).2.2 else 0).sum)
  | [], w => by simp [messages]
  | t :: ts, w => by
    unfold messages
    by_cases h : m < t.tau
    · rw [message_waiting t eqr m zeta w]
      simp only [h, ite_true, messages_eq eqr m zeta ts, List.map_cons, List.sum_cons]
      refine Prod.ext rfl (Prod.ext rfl ?_)
      simp only
      ring
    · simp only [h, ite_false, messages_eq eqr m zeta ts, List.map_cons, List.sum_cons, zero_add]

/-! ## The equality weights -/

theorem getD_ofFn {α : Type} {n : Nat} (f : Fin n → α) {i : Nat} (hi : i < n) (d : α) :
    (Array.ofFn f).getD i d = f ⟨i, hi⟩ := by
  simp [Array.getD_eq_getD_getElem?, hi]

theorem shrinkEqHigh_eqTable (p : List E) (r : E) : shrinkEqHigh (eqTable (p ++ [r])) = eqTable p := by
  have hs : (eqTable (p ++ [r])).size / 2 = 2 ^ p.length := by
    rw [size_eqTable, List.length_append, List.length_singleton, pow_succ]; simp
  refine array_ext_getD (by rw [size_eqTable, ← hs]; simp [shrinkEqHigh]) fun i hi ↦ ?_
  simp only [shrinkEqHigh, Array.size_ofFn] at hi
  rw [hs] at hi
  unfold shrinkEqHigh
  rw [getD_ofFn _ (by rw [hs]; exact hi)]
  simp only
  rw [hs, getD_eqTable_low _ _ hi, getD_eqTable_high _ _ hi]
  grind

/-! ## `round_polynomial` -/

/-- With the cofactor's endpoints `W₀` and `W₀ + W₁ + W₂` and the claim offset right, the round
polynomial's constant, quadratic and cubic coefficients are the specification's, and its linear
one is the claim's. -/
theorem roundPolynomial_eq (zeta claim u W0 W1 W2 : E)
    (hc : claim + u = (1 + zeta) * W0 + zeta * (W0 + W1 + W2)) :
    roundPolynomial (if zeta = 0 then W0 + W1 + W2 else W0, W2) zeta claim u =
      [(1 + zeta) * W0, claim + ((1 + zeta) * W2 + W1) + W2, (1 + zeta) * W2 + W1, W2] := by
  unfold roundPolynomial
  by_cases hz : zeta = 0
  · subst hz
    simp only [ite_true, add_zero, one_mul] at hc ⊢
    rw [hc]
    simp only [List.cons.injEq, and_true]
    grind
  · simp only [hz, ite_false]
    have hp1 : (claim + u + (1 + zeta) * W0) * zeta⁻¹ = W0 + W1 + W2 := by
      rw [hc]
      have : (1 + zeta) * W0 + zeta * (W0 + W1 + W2) + (1 + zeta) * W0 = zeta * (W0 + W1 + W2) := by
        grind
      rw [this, mul_comm, ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    rw [hp1]
    simp only [List.cons.injEq, and_true]
    refine ⟨trivial, ?_, ?_⟩ <;> grind

end ProverAsm.Model.Table

end
