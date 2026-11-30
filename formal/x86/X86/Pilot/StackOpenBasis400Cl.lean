module

public import X86.Pilot.StackOpenBasis400Terms

/-!
# The patterns' claims in the model: at most `c` per pattern before claim `c`
-/

namespace X86.Pilot.StackOpenModel

open X86.Model X86.Pilot.StackOpenBasis

@[expose] public section

theorem addPattern_cl {ps : List Pattern} {c : Nat} {pi : List V} {n : Nat}
    (h : ∀ p < ps.length, (ps.getD p ⟨[], []⟩).claims.length ≤ n) :
    ∀ p < (addPattern ps c pi).length, ((addPattern ps c pi).getD p ⟨[], []⟩).claims.length ≤ n + 1 := by
  intro p hp
  cases hf : ps.findIdx? (·.pi = pi) with
  | some i =>
    simp only [addPattern, hf, List.length_mapIdx] at hp ⊢
    rw [getD_mapIdx_lt hp]
    have := h p hp
    split <;> (try simp only [List.length_append, List.length_cons, List.length_nil]) <;> omega
  | none =>
    simp only [addPattern, hf, List.length_append, List.length_cons, List.length_nil] at hp ⊢
    by_cases hp' : p < ps.length
    · have := h p hp'
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hp']
      simp only [List.getD_eq_getElem?_getD] at this
      omega
    · obtain rfl : p = ps.length := by omega
      simp

theorem patsTo_cl (cl : List Claim) (c : Nat) :
    ∀ p < (patsTo cl c).length, ((patsTo cl c).getD p ⟨[], []⟩).claims.length ≤ c := by
  induction c with
  | zero => intro p hp; simp [patsTo_zero] at hp
  | succ c ih => rw [patsTo_succ]; exact addPattern_cl ih

end

end X86.Pilot.StackOpenModel
