module

public import X86.Pilot.ToBytesLModel

/-!
# `write_phase`'s levels: the bytes

A node's turn appends its sibling when no node has its neighbour's key (`lb430_succ`); the last turn ends the level
(`lb430_end`); the levels end the phase (`lb351_top`). Every cut's bytes are a prefix of the encoding (`lb430_le`), so
below `2 ^ 60`.
-/

namespace X86.Pilot.ToBytes

open X86.Pilot.ToBytesSort X86.Pilot.ToBytesSearch

@[expose] public section

/-- A key of level `l` is a node's. -/
theorem lmem_keys (m : MachineData) (p l x : Nat) :
    x ∈ (nodesOf m p l).map Prod.fst ↔ ∃ i < (nodesOf m p l).length, nAt m p l i = x := by
  rw [List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    refine ⟨i, hi, ?_⟩
    unfold nAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(nodesOf m p l)[i], List.getElem_mem hi, ?_⟩
    unfold nAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rfl

/-- **A node's turn.** -/
theorem lb430_succ {m : MachineData} {p l t : Nat} (ht : t < (nodesOf m p l).length) :
    b430 m p l (t + 1) = b430 m p l t ++
      (if ∃ i < (nodesOf m p l).length, nAt m p l i = nAt m p l t ^^^ 1 then []
        else ((nodesOf m p l).getD t (0, [])).2) := by
  unfold b430
  rw [List.take_add_one, List.getElem?_eq_getElem ht, List.filter_append, List.flatMap_append, List.append_assoc]
  congr 2
  have hg : (nodesOf m p l)[t] = (nodesOf m p l).getD t (0, []) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
    rfl
  have hk : ((nodesOf m p l).getD t (0, [])).1 = nAt m p l t := rfl
  rw [hg]
  simp only [Option.toList_some, List.filter_cons, List.filter_nil, hk, ← lmem_keys]
  by_cases h : nAt m p l t ^^^ 1 ∈ (nodesOf m p l).map Prod.fst
  · simp only [h, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte, List.flatMap_nil]
  · simp only [h, not_false_eq_true, decide_true, ↓reduceIte, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]

theorem lb430_pos (m : MachineData) (p l t : Nat) : 0 < (b430 m p l t).length := by
  unfold b430 b351 b314 b266 bs0 preBytes
  simp only [List.length_append]
  have : (ByteVecKit.le8 (sw m 16)).length = 8 := by simp [ByteVecKit.le8]
  omega

theorem lb351_succ (m : MachineData) (p l : Nat) : b351 m p (l + 1) = b351 m p l ++ levelB m p l := by
  unfold b351 levelBytes
  rw [List.range_succ, List.flatMap_append, List.append_assoc]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- **The level's end.** -/
theorem lb430_end (m : MachineData) (p l : Nat) : b430 m p l (nodesOf m p l).length = b351 m p (l + 1) := by
  rw [lb351_succ, b430, List.take_of_length_le (Nat.le_refl _)]
  rfl

theorem lflat_take {α β : Type} (L : List α) (P : α → Bool) (f : α → List β) (t : Nat) :
    (((L.take t).filter P).flatMap f).length ≤ ((L.filter P).flatMap f).length := by
  conv => rhs; rw [← List.take_append_drop t L]
  rw [List.filter_append, List.flatMap_append, List.length_append]
  exact Nat.le_add_right _ _

theorem lflat_take' {α β : Type} (L : List α) (f : α → List β) (t : Nat) :
    ((L.take t).flatMap f).length ≤ (L.flatMap f).length := by
  conv => rhs; rw [← List.take_append_drop t L]
  rw [List.flatMap_append, List.length_append]
  exact Nat.le_add_right _ _

theorem lb430_split (m : MachineData) (p l t : Nat) : (b430 m p l t).length ≤ (b351 m p (l + 1)).length := by
  rw [← lb430_end]
  unfold b430
  rw [List.take_of_length_le (Nat.le_refl (nodesOf m p l).length)]
  simp only [List.length_append]
  exact Nat.add_le_add_left (lflat_take _ _ _ t) _

theorem lb351_mono (m : MachineData) (p : Nat) {l h : Nat} (hl : l ≤ h) :
    (b351 m p l).length ≤ (b351 m p h).length := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [← Nat.add_assoc, lb351_succ, List.length_append]
    have := ih (Nat.le_add_right _ _)
    omega

/-- **The levels end the phase.** -/
theorem lb351_top {m : MachineData} {p : Nat} (hn : 0 < phN m p) :
    b351 m p (heightOf m p) = bs0 m p ++ phaseBytes (phaseOf m p) := by
  rw [phaseBytes_eq m p hn]
  unfold b351 b314 b266
  rw [show (dIdx m p).take (dN m p) = dIdx m p from List.take_of_length_le (Nat.le_refl _)]
  simp only [List.append_assoc]

/-- The phase's bytes are a prefix of the encoding. -/
theorem lphase_le {m : MachineData} {p : Nat} (hp : p < phasesN m) :
    (bs0 m p ++ phaseBytes (phaseOf m p)).length ≤ (enc m).length := by
  rw [bs0, List.append_assoc, ← donePh_succ hp, enc_eq]
  simp only [List.length_append]
  exact Nat.add_le_add_left (lflat_take' _ _ _) _

section
variable [X86.AllocModel]

/-- **A level's bytes** below `2 ^ 60`. -/
theorem lb430_le {m : MachineData} (hpre : Pre m) {p l : Nat} (hp : p < phasesN m) (hl : l < heightOf m p) (t : Nat) :
    (b430 m p l t).length ≤ 2 ^ 60 := by
  have h1 := lb430_split m p l t
  have h2 := lb351_mono m p (l := l + 1) (h := heightOf m p) hl
  rw [lb351_top (hpre.phase p hp).pos] at h2
  have h3 := lphase_le hp
  have h4 := hpre.lenOk
  omega

end

end

end X86.Pilot.ToBytes
