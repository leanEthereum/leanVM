module

public import X86.Pilot.ToBytesLModel

/-!
# `write_phase`'s levels: the dedup's scan

A list without two equal consecutive keys is its own dedup (`ldedup_norep`); with its first repeat at `j`, the dedup
of its first `j + 2` is its first `j + 1` (`ldedup_rep`). Level `l`'s nodes before the dedup have positions as keys
(`les_key_lt`).
-/

namespace X86.Pilot.ToBytes

open X86.Pilot.ToBytesSort

@[expose] public section

abbrev LN := Nat × List UInt8

theorem ldedup_norep : ∀ L : List LN,
    (∀ t, t + 1 < L.length → (L.getD (t + 1) (0, [])).1 ≠ (L.getD t (0, [])).1) → dedupByKey Prod.fst L = L
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: rest, h => by
    rw [dedup_cons, List.dropWhile_cons_of_neg (by simpa using h 0 (by simp)),
      ldedup_norep (b :: rest) fun t ht => h (t + 1) (by simp at ht ⊢; omega)]

theorem ldedup_rep : ∀ (j : Nat) (L : List LN), j + 1 < L.length →
    (∀ t < j, (L.getD (t + 1) (0, [])).1 ≠ (L.getD t (0, [])).1) →
    (L.getD (j + 1) (0, [])).1 = (L.getD j (0, [])).1 →
    dedupByKey Prod.fst (L.take (j + 2)) = L.take (j + 1)
  | _, [], h, _, _ => absurd h (by simp)
  | _, [_], h, _, _ => absurd h (by simp)
  | 0, a :: b :: rest, _, _, he => by
    simp only [List.take_succ_cons, List.take_zero]
    rw [dedup_cons, List.dropWhile_cons_of_pos (by simpa using he)]
    rfl
  | j + 1, a :: b :: rest, hl, hn, he => by
    have h0 := hn 0 (by omega)
    rw [show j + 1 + 2 = (j + 2) + 1 by omega, List.take_succ_cons, dedup_cons]
    rw [show j + 2 = (j + 1) + 1 by omega, List.take_succ_cons, List.dropWhile_cons_of_neg (by simpa using h0),
      ← List.take_succ_cons, ldedup_rep j (b :: rest) (by simp at hl ⊢; omega)
        (fun t ht => hn (t + 1) (by omega)) he]
    rfl

theorem lgetD_take {L : List LN} {n t : Nat} (ht : t < n) : (L.take n).getD t (0, []) = L.getD t (0, []) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
  simp only [ht, ↓reduceIte]

section
variable [X86.AllocModel]

/-- Level `l`'s keys before the dedup are positions. -/
theorem les_key_lt {m : MachineData} (hpre : Pre m) {p : Nat} (hp : p < phasesN m) (l t : Nat) :
    ((esOf m p l).getD t (0, [])).1 < 2 ^ 32 := by
  by_cases ht : t < (esOf m p l).length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
    simp only [esOf, List.getElem_map, Option.getD_some, nodeOf]
    have ht' : t < (dIdx m p).length := by simpa [esOf] using ht
    have hj : (dIdx m p)[t] < phN m p := (((ins_spec (key := pkey m p) (phN m p)).2 _).mp (List.getElem_mem ht')).1
    have := ((hpre.phase p hp).paths _ hj).idx
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) this
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    decide

end

end

end X86.Pilot.ToBytes
