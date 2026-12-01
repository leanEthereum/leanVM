module

public import X86.Pilot.CovDStep197

/-!
# `coverage::sorted_firsts`: phase two's reads

`step210`: `order[c]` and the last kept `order[a - 1]` read, each below `n` and distinct (the kept ones come from
`order[..c]`, `getD_notin_take`); their claims' comparison starts (228), `order[a]` the slot a move writes.
-/

namespace X86.Pilot.CovPass

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.Cov X86.Pilot.CovFill X86.Pilot.CovDedup


@[expose] public section

/-- Phase two's new regions. -/
def σ210 : List (Nat × Sym) := [(47, .bin .add .W64 (claS 1) (.lit 0)), (48, .bin .add .W64 (claS 2) (.lit 0)),
  (55, ordAt (.var 54))]

theorem getD_notin_take {l : List Nat} (h : l.Nodup) {c : Nat} (hc : c < l.length) : l.getD c 0 ∉ l.take c := by
  intro hm
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some] at hm
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hm
  rw [List.getElem_take] at he
  rw [List.length_take] at hi
  exact absurd ((h.getElem_inj).mp he) (by omega)

/-- **Three new element regions** inside their heap ranges. -/
theorem hel_three {B : Cut2H} {g' : Nat → BitVec 64} {L : List (BitVec 64 × Nat)} {h1 h2 h3 : Nat}
    (hB : B.hregs = [(1, h1), (2, h2), (3, h3)]) {b1 b2 b3 : BitVec 64} {n1 n2 n3 : Nat}
    (hr1 : (B.regions g')[1]? = some (b1, n1)) (hr2 : (B.regions g')[2]? = some (b2, n2))
    (hr3 : (B.regions g')[3]? = some (b3, n3))
    (hw1 : ∃ x, L[h1]? = some x ∧ Within b1 n1 x.1 x.2) (hw2 : ∃ x, L[h2]? = some x ∧ Within b2 n2 x.1 x.2)
    (hw3 : ∃ x, L[h3]? = some x ∧ Within b3 n3 x.1 x.2) :
    ∀ q ∈ B.hregs, ∀ (b : BitVec 64) (n : Nat), (B.regions g')[q.1]? = some (b, n) →
      ∃ x, L[q.2]? = some x ∧ Within b n x.1 x.2 := by
  intro q hq b n hb
  rw [hB] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · rw [hr1, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; exact hw1
  · rw [hr2, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; exact hw2
  · rw [hr3, Option.some.injEq, Prod.mk.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb; exact hw3

/-- **Three new element regions apart**. -/
theorem pw_three {B : Cut2H} {g' : Nat → BitVec 64} (hlen : B.rs.length = 4) {b1 b2 b3 : BitVec 64} {n1 n2 n3 : Nat}
    (hr1 : (B.regions g')[1]? = some (b1, n1)) (hr2 : (B.regions g')[2]? = some (b2, n2))
    (hr3 : (B.regions g')[3]? = some (b3, n3)) (h12 : Apart b1 n1 b2 n2) (h13 : Apart b1 n1 b3 n3)
    (h23 : Apart b2 n2 b3 n3) :
    ∀ r1 r2 b1' b2' n1' n2', 1 ≤ r1 → 1 ≤ r2 → r1 ≠ r2 → (B.regions g')[r1]? = some (b1', n1') →
      (B.regions g')[r2]? = some (b2', n2') → Apart b1' n1' b2' n2' := by
  intro r1 r2 b1' b2' n1' n2' h1 h2 hne hb1 hb2
  have l1 := lt_of_region hb1
  have l2 := lt_of_region hb2
  rw [hlen] at l1 l2
  have get : ∀ r, 1 ≤ r → r < 4 → ∀ b n, (B.regions g')[r]? = some (b, n) →
      (r = 1 ∧ b = b1 ∧ n = n1) ∨ (r = 2 ∧ b = b2 ∧ n = n2) ∨ (r = 3 ∧ b = b3 ∧ n = n3) := by
    intro r h1 h2 b n hb
    have : r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases this with rfl | rfl | rfl
    · rw [hr1, Option.some.injEq, Prod.mk.injEq] at hb; exact .inl ⟨rfl, hb.1.symm, hb.2.symm⟩
    · rw [hr2, Option.some.injEq, Prod.mk.injEq] at hb; exact .inr (.inl ⟨rfl, hb.1.symm, hb.2.symm⟩)
    · rw [hr3, Option.some.injEq, Prod.mk.injEq] at hb; exact .inr (.inr ⟨rfl, hb.1.symm, hb.2.symm⟩)
  unfold Apart at h12 h13 h23 ⊢
  rcases get r1 h1 l1 _ _ hb1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  rcases get r2 h2 l2 _ _ hb2 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> omega

section
variable [XHostV] [AllocModel] {k : Nat} {m0 : MachineData} {g : Nat → BitVec 64} {st : MachineState}

end

end

end X86.Pilot.CovPass
