module

public import X86.Pilot.ToBytesLKit

/-!
# `write_phase`'s levels: the model's facts

Level `l`'s nodes are the nodes of `lD m p l`, the distinct paths deduplicated by shifted key (`lnodes_map`); their
keys strictly increase (`lstrict`, so `bs_spec` decides membership) and are positions below `2 ^ 32` (`lkey_lt`).
-/

namespace X86.Pilot.ToBytes

open X86.Pilot.ToBytesSort X86.Pilot.ToBytesSearch

@[expose] public section

theorem ldedup_sub {α β : Type} [DecidableEq β] (f : α → β) (l : List α) : (dedupByKey f l).Sublist l := by
  match l with
  | [] => exact List.Sublist.slnil
  | a :: rest =>
    rw [dedup_cons]
    exact ((ldedup_sub f _).trans (List.dropWhile_sublist _)).cons_cons a
termination_by l.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.dropWhile_sublist _).length_le

/-- Level `l`'s shifted key of path `j`. -/
def lK (m : MachineData) (p l j : Nat) : Nat := pkey m p j >>> l

/-- The distinct paths deduplicated by level `l`'s key. -/
def lD (m : MachineData) (p l : Nat) : List Nat := dedupByKey (lK m p l) (dIdx m p)

theorem lnodes_map (m : MachineData) (p l : Nat) : nodesOf m p l = (lD m p l).map (nodeOf m p l) := by
  rw [nodesOf_eq, esOf, dedup_map]
  rfl

theorem llen (m : MachineData) (p l : Nat) : (nodesOf m p l).length = (lD m p l).length := by
  rw [lnodes_map, List.length_map]

theorem lnAt {m : MachineData} {p l t : Nat} (ht : t < (lD m p l).length) :
    nAt m p l t = lK m p l ((lD m p l).getD t 0) := by
  unfold nAt
  rw [lnodes_map, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem ht]
  rfl

theorem lD_mem {m : MachineData} {p l j : Nat} (hj : j ∈ lD m p l) : j < phN m p :=
  (((ins_spec (key := pkey m p) (phN m p)).2 j).mp ((ldedup_sub _ _).subset hj)).1

theorem lK_le (m : MachineData) (p l j : Nat) : lK m p l j ≤ pkey m p j := by
  unfold lK
  rw [Nat.shiftRight_eq_div_pow]
  exact Nat.div_le_self _ _

theorem ldN_pos {m : MachineData} {p : Nat} (h : 0 < phN m p) : 0 < dN m p :=
  List.length_pos_of_mem
    (((ins_spec (key := pkey m p) (phN m p)).2 0).mpr ⟨h, fun _ hy => absurd hy (Nat.not_lt_zero _)⟩)

theorem ldN_le (m : MachineData) (p : Nat) : dN m p ≤ phN m p := by
  have hinc := (ins_spec (key := pkey m p) (phN m p)).1
  have hnd : (dIdx m p).Nodup := hinc.imp fun h e => by subst e; omega
  have hsub : dIdx m p ⊆ List.range (phN m p) := fun x hx =>
    List.mem_range.mpr (((ins_spec (key := pkey m p) (phN m p)).2 x).mp hx).1
  have := List.Nodup.length_le_of_subset hnd hsub
  rwa [List.length_range] at this

/-- **The keys strictly increase.** -/
theorem lstrict (m : MachineData) (p l : Nat) : StrictBelow (nAt m p l) (nodesOf m p l).length := by
  have hinc := (ins_spec (key := pkey m p) (phN m p)).1
  have hle : (dIdx m p).Pairwise fun a b => lK m p l a ≤ lK m p l b :=
    hinc.imp fun h => by
      unfold lK
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      exact Nat.div_le_div_right (Nat.le_of_lt h)
  have hD := (dedup_sorted (key := lK m p l) _ (dIdx m p) (Nat.le_refl _) hle).1
  intro a b hab hb
  rw [llen] at hb
  rw [lnAt (Nat.lt_trans hab hb), lnAt hb, getD_get (Nat.lt_trans hab hb), getD_get hb]
  exact List.pairwise_iff_getElem.mp hD a b (Nat.lt_trans hab hb) hb hab

section
variable [AllocModel]

/-- **The keys are positions** below `2 ^ 32`. -/
theorem lkey_lt {m : MachineData} (hpre : Pre m) {p : Nat} (hp : p < phasesN m) (l t : Nat) :
    nAt m p l t < 2 ^ 32 := by
  by_cases ht : t < (lD m p l).length
  · rw [lnAt ht]
    have hj := lD_mem (getD_mem ht)
    exact Nat.lt_of_le_of_lt (lK_le _ _ _ _) ((hpre.phase p hp).paths _ hj).idx
  · unfold nAt
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [llen]; omega)]
    decide

end

end

end X86.Pilot.ToBytes
