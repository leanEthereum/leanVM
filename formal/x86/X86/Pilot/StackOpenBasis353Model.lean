module

public import X86.Pilot.StackOpenBasisModel

/-!
# A claim's pattern: the search's result in the model

`addPattern ps c pi` after the search: the first pattern `j` with `pi` gets `c` (`addPattern_hit`), or with none a new
pattern `⟨pi, [c]⟩` (`addPattern_none`).
-/

namespace X86.Pilot.StackOpenModel

open X86.Model X86.Model.Keccak X86.Pilot.ProverTr

@[expose] public section

theorem findIdx_hit {ps : List Pattern} {pi : List V} :
    ∀ {j : Nat}, j < ps.length → (∀ j' < j, (ps.getD j' ⟨[], []⟩).pi ≠ pi) →
      (ps.getD j ⟨[], []⟩).pi = pi →
      ps.findIdx? (·.pi = pi) = some j := by
  induction ps with
  | nil => intro j hj; exact absurd hj (Nat.not_lt_zero _)
  | cons p ps ih =>
    intro j hj hne hhit
    cases j with
    | zero =>
      simp only [List.getD_cons_zero] at hhit
      simp [List.findIdx?_cons, hhit]
    | succ j =>
      have h0 : p.pi ≠ pi := by have := hne 0 (Nat.succ_pos _); simpa using this
      have ih' := ih (j := j) (by simp at hj; omega) (fun j' hj' => by
        have := hne (j' + 1) (by omega); simpa using this) (by simpa using hhit)
      simp [List.findIdx?_cons, h0, ih']

theorem findIdx_none {ps : List Pattern} {pi : List V} (hne : ∀ j' < ps.length, (ps.getD j' ⟨[], []⟩).pi ≠ pi) :
    ps.findIdx? (·.pi = pi) = none := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have h0 : p.pi ≠ pi := by have := hne 0 (by simp); simpa using this
    have ih' := ih fun j' hj' => by have := hne (j' + 1) (by simp; omega); simpa using this
    simp [List.findIdx?_cons, h0, ih']

/-- **A match**: pattern `j`, the first with `pi`, gets `c`. -/
theorem addPattern_hit {ps : List Pattern} {c : Nat} {pi : List V} {j : Nat} (hj : j < ps.length)
    (hne : ∀ j' < j, (ps.getD j' ⟨[], []⟩).pi ≠ pi) (hhit : (ps.getD j ⟨[], []⟩).pi = pi) :
    addPattern ps c pi = ps.mapIdx fun i p => if i = j then { p with claims := p.claims ++ [c] } else p := by
  unfold addPattern
  rw [findIdx_hit hj hne hhit]

/-- **No match**: a new pattern. -/
theorem addPattern_none {ps : List Pattern} {c : Nat} {pi : List V}
    (hne : ∀ j' < ps.length, (ps.getD j' ⟨[], []⟩).pi ≠ pi) : addPattern ps c pi = ps ++ [⟨pi, [c]⟩] := by
  unfold addPattern
  rw [findIdx_none hne]

end

end X86.Pilot.StackOpenModel
