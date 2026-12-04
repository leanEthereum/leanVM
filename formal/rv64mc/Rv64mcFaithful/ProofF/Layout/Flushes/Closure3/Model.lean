/-
  Rv64mcFaithful.ProofF.Layout.Flushes.Closure3.Model

  **The sum's arithmetic** where the limb's lanes differ: the three phases' sum is `layoutLimbRust`'s (`val_sum`),
  and the summands' calls with the three phases' charges (`charge3`) fit `closure3P` (`budget`).

  ## Main definitions

  * `charge3`

  ## Main results

  * `addRust_one`, `addRust_length_le`, `val_sum`, `budget`
-/

import Rv64mcFaithful.ProofF.Layout.Flushes.Closure3.Phase
import Rv64mcFaithful.ProofF.Layout.AddScaled.Model

namespace Rv64mc.ProofF.Layout.Closure3

open LeanVM.Protocol.Verifier Rv64mc.Model Rv64mc.ProofF.Shared.Contracts Rv64mc.Heap.Llff

/-- **The three phases' charge**: each phase's `stepD` at the sum and capacity the phases before it leave. -/
def charge3 (acc : Form) (cap : Nat) (os1 os2 os3 : Option Form) : Nat :=
  stepD acc cap os1 + stepD (stepF acc os1) (stepC acc cap os1) os2 +
    stepD (stepF (stepF acc os1) os2) (stepC (stepF acc os1) (stepC acc cap os1) os2) os3

/-- **A sum's length** is at most its operands'. -/
theorem addRust_length_le (f g : Form) : (addRust f g).terms.length ≤ f.terms.length + g.terms.length :=
  AddScaled.pre_all (f := f) (g := g) (w := 1) ▸ AddScaled.pre_length_le le_rfl

/-- **One term added to nothing** is one term. -/
theorem addRust_one (m : List Nat) (c : LeanVM.Parameters.E) : (addRust ⟨[]⟩ ⟨[(m, c)]⟩).terms.length = 1 := by
  simp [addRust, addScaledRust, addTermRust, partitionPointRust]

/-- **`grow_one`'s first chain**: from nothing to one element, one buffer of four. -/
theorem growsP_01 (sz : Nat) : growsP sz 0 1 = alignSize (sz * 4) := by
  rw [AddScaled.growsP_of_lt (by omega), AddScaled.growsP_of_le (by omega)]; rfl

theorem capTo_01 : capTo 0 1 = 4 := by
  rw [AddScaled.capTo_of_lt (by omega), AddScaled.capTo_of_le (by omega)]; rfl

/-- **The three phases' sum** where the lanes differ: `layoutLimbRust`'s `formSumRust`. -/
theorem val_sum {even odd missing : Option Nat} {flag : Nat}
    (hab : (even.or missing) ≠ (odd.or missing)) :
    stepF (stepF (stepF ⟨[]⟩ ((even.or missing).map (colRust · 0)))
      ((even.or missing).map (prodRust flag · 0))) ((odd.or missing).map (prodRust flag · 0)) =
      layoutLimbRust even odd flag missing := by
  unfold layoutLimbRust
  simp only [hab, ite_false]
  cases (even.or missing) <;> cases (odd.or missing) <;> rfl

/-- **The summands' calls and the three phases** fit `closure3P` where the lanes differ. -/
theorem budget {a b : Option Nat} {flag : Nat} (hab : a ≠ b) :
    (if a.isSome then colP + prodP else 0) + (if b.isSome then prodP else 0) +
      charge3 ⟨[]⟩ 0 (a.map (colRust · 0)) (a.map (prodRust flag · 0)) (b.map (prodRust flag · 0)) ≤
      closure3P a b := by
  unfold closure3P charge3
  simp only [hab, ite_false]
  cases a with
  | none =>
    cases b with
    | none => exact absurd rfl hab
    | some y =>
      simp [stepD, stepF, stepC, addScaledP, growsP_01, monoCost, prodRust]
      omega
  | some x =>
    have h1 := addRust_one [x] (gpowRust (BitVec.ofNat 64 0))
    have h2 := addRust_length_le (addRust ⟨[]⟩ (colRust x 0)) (prodRust flag x 0)
    simp only [colRust, prodRust, List.length] at h1 h2
    cases b with
    | none =>
      simp [stepD, stepF, stepC, addScaledP, growsP_01, monoCost, prodRust, colRust, h1, capTo_01,
        AddScaled.growsP_of_le (show 2 ≤ 4 by omega)]
      omega
    | some y =>
      simp [stepD, stepF, stepC, addScaledP, growsP_01, monoCost, prodRust, colRust, h1, capTo_01,
        AddScaled.growsP_of_le (show 2 ≤ 4 by omega)]
      rw [AddScaled.capTo_of_le (by omega), AddScaled.growsP_of_le (by omega)]
      omega

end Rv64mc.ProofF.Layout.Closure3

/--
info: 'Rv64mc.ProofF.Layout.Closure3.budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Rv64mc.ProofF.Layout.Closure3.budget
