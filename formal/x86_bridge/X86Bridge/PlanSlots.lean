module

public import X86Bridge.PlanFirsts
public import LeanVM.Guest.B1.Main.Plan

/-!
# `Region::plan`'s slots: the x86 model's are `formal/`'s `takeSlots`

Over the claims `all` (bytes) and their first occurrences `F = firsts all` (the declared claims `D = F.map (cl all)`),
claim `i` takes slot `tgt i`: its index in `F` if it is a first occurrence, else the next duplicate slot
(`F.length` plus the earlier non-first claims). The x86 model's two loops compute exactly that (`slots1_eq`,
`dupsL_eq`), and so does `formal/`'s `takeSlots D` from the empty state (`takeSlots_eq`, one claim at a time:
`takeSlot_step`); the duplicates are the non-first claims in order on both sides.
-/

@[expose] public section

namespace X86Bridge.Plan

open X86.Pilot.PBModel (firsts cl slotsF dupsL slots1 umax)
open LeanVM.Guest.Coverage (takeSlot takeSlots)

section
variable (all : List (List UInt8))

/-- The claims before `i` that are not first occurrences. -/
def nonF (i : ℕ) : List ℕ := (List.range i).filter fun j => decide (j ∉ firsts all)

/-- **Claim `i`'s slot**: its index among the first occurrences, else the next duplicate slot. -/
def tgt (i : ℕ) : ℕ := if i ∈ firsts all then (firsts all).idxOf i else (firsts all).length + (nonF all i).length

/-- The declared slots taken after the claims before `i`. -/
def bitsAt (i : ℕ) : List Bool := (firsts all).map fun x => decide (x < i)

/-- The duplicates after the claims before `i`. -/
def dupsAt (i : ℕ) : List (List UInt8) := (nonF all i).map (cl all)

theorem nonF_succ (i : ℕ) :
    nonF all (i + 1) = nonF all i ++ if i ∈ firsts all then [] else [i] := by
  unfold nonF
  rw [List.range_succ, List.filter_append]
  by_cases h : i ∈ firsts all <;> simp [h]

theorem first_min {x y : ℕ} (hx : x ∈ firsts all) (hy : y < all.length) (he : cl all y = cl all x) : x ≤ y :=
  ((mem_firsts all x).mp hx).2 y hy he

theorem first_inj {x y : ℕ} (hx : x ∈ firsts all) (hy : y ∈ firsts all) (he : cl all x = cl all y) : x = y := by
  have h1 := first_min all hx ((mem_firsts all y).mp hy).1 he.symm
  have h2 := first_min all hy ((mem_firsts all x).mp hx).1 he
  omega

/-! ## `formal/`'s `takeSlots` -/

/-- **One claim**: claim `i` takes `tgt i`. -/
theorem takeSlot_step {i : ℕ} (hi : i < all.length) :
    takeSlot ((firsts all).map (cl all)) (bitsAt all i, dupsAt all i) (cl all i) =
      (tgt all i, (bitsAt all (i + 1), dupsAt all (i + 1))) := by
  have hnd := firsts_nodup all
  -- The search's predicate at a declared index.
  have hp : ∀ j (hj : j < (firsts all).length),
      (((firsts all).map (cl all))[j]? == some (cl all i) && !((bitsAt all i).getD j true)) =
        (cl all (firsts all)[j] == cl all i && !decide ((firsts all)[j] < i)) := by
    intro j hj
    simp [bitsAt, List.getD_eq_getElem?_getD, hj]
  unfold takeSlot
  by_cases hF : i ∈ firsts all
  · have hk : (firsts all).idxOf i < (firsts all).length := List.idxOf_lt_length_iff.mpr hF
    have hfk : (firsts all)[(firsts all).idxOf i] = i := List.getElem_idxOf hk
    have hfind : (List.range ((firsts all).map (cl all)).length).find? (fun j =>
        ((firsts all).map (cl all))[j]? == some (cl all i) && !((bitsAt all i).getD j true)) =
          some ((firsts all).idxOf i) := by
      rw [List.find?_range_eq_some]
      refine ⟨by rw [hp _ hk, hfk]; simp, by simpa using hk, fun j hj => ?_⟩
      have hj' : j < (firsts all).length := by omega
      rw [hp j hj']
      by_cases he : cl all (firsts all)[j] = cl all i
      · have := first_inj all (List.getElem_mem hj') hF he
        rw [← hfk] at this
        have := (List.Nodup.getElem_inj_iff hnd).mp this
        omega
      · simp [he]
    rw [hfind]
    simp only [tgt, hF, ite_true, Prod.mk.injEq, true_and]
    refine ⟨?_, ?_⟩
    · apply List.ext_getElem (by simp [bitsAt])
      intro j h1 h2
      simp only [bitsAt, List.length_map] at h2
      rw [List.getElem_set]
      simp only [bitsAt, List.getElem_map]
      by_cases hj : (firsts all).idxOf i = j
      · subst hj
        rw [ite_eq_left rfl, hfk]
        simp
      · rw [ite_eq_right hj]
        have hne : (firsts all)[j] ≠ i := fun e => hj (by rw [← e]; exact hnd.idxOf_getElem j h2)
        simp only [decide_eq_decide]
        omega
    · simp [dupsAt, nonF_succ, hF]
  · have hfind : (List.range ((firsts all).map (cl all)).length).find? (fun j =>
        ((firsts all).map (cl all))[j]? == some (cl all i) && !((bitsAt all i).getD j true)) = none := by
      rw [List.find?_range_eq_none]
      intro j hj
      have hj' : j < (firsts all).length := by simpa using hj
      rw [hp j hj']
      by_cases he : cl all (firsts all)[j] = cl all i
      · have h1 := first_min all (List.getElem_mem hj') hi he.symm
        have h2 : (firsts all)[j] ≠ i := fun e => hF (e ▸ List.getElem_mem hj')
        simp [he]
        omega
      · simp [he]
    rw [hfind]
    simp only [tgt, hF, ite_false, List.length_map, dupsAt, Prod.mk.injEq, true_and]
    refine ⟨?_, ?_⟩
    · refine List.map_congr_left fun x hx => ?_
      have : x ≠ i := fun e => hF (e ▸ hx)
      simp only [decide_eq_decide]
      omega
    · simp [nonF_succ, hF]

theorem takeSlots_from : ∀ (m i : ℕ), i + m = all.length →
    takeSlots ((firsts all).map (cl all)) (bitsAt all i, dupsAt all i) (all.drop i) =
      ((List.range' i m).map (tgt all), (bitsAt all all.length, dupsAt all all.length))
  | 0, i, h => by
    rw [List.drop_eq_nil_of_le (by omega), show i = all.length by omega]
    rfl
  | m + 1, i, h => by
    have hi : i < all.length := by omega
    rw [List.drop_eq_getElem_cons hi, show all[i] = cl all i by simp [cl, List.getD_eq_getElem?_getD, hi],
      LeanVM.Guest.B1.Main.takeSlots_cons, takeSlot_step all hi, takeSlots_from m (i + 1) (by omega)]
    rfl

/-- **`formal/`'s `takeSlots`** of the claims against their first occurrences: the slots `tgt`, the duplicates the
non-first claims. -/
theorem takeSlots_eq :
    (takeSlots ((firsts all).map (cl all)) (LeanVM.Guest.B1.Main.st0 ((firsts all).map (cl all))) all).1 =
        (List.range all.length).map (tgt all) ∧
      (takeSlots ((firsts all).map (cl all)) (LeanVM.Guest.B1.Main.st0 ((firsts all).map (cl all))) all).2.2 =
        (nonF all all.length).map (cl all) := by
  have h0 : LeanVM.Guest.B1.Main.st0 ((firsts all).map (cl all)) = (bitsAt all 0, dupsAt all 0) := by
    simp [LeanVM.Guest.B1.Main.st0, bitsAt, dupsAt, nonF]
  have := takeSlots_from all all.length 0 (by omega)
  rw [List.drop_zero, ← h0] at this
  rw [this, List.range_eq_range']
  exact ⟨rfl, rfl⟩

/-! ## The x86 model's loops -/

/-- The slots after the first loop: each first occurrence's index, else `usize::MAX`. -/
theorem slots1_eq :
    slots1 all = (List.range all.length).map fun i => if i ∈ firsts all then (firsts all).idxOf i else umax := by
  have hnd := firsts_nodup all
  have key : ∀ m ≤ (firsts all).length, slotsF (firsts all) (List.replicate all.length umax) m =
      (List.range all.length).map fun i => if i ∈ (firsts all).take m then (firsts all).idxOf i else umax := by
    intro m
    induction m with
    | zero => intro _; simp [slotsF, List.map_const']
    | succ m ih =>
      intro hm
      have hlt : (firsts all).getD m 0 < all.length := X86.Pilot.PBModel.firsts_getD_lt all (by omega)
      have hg : (firsts all).getD m 0 = (firsts all)[m] := by simp [List.getD_eq_getElem?_getD, show m <
        (firsts all).length by omega]
      rw [show slotsF (firsts all) (List.replicate all.length umax) (m + 1) =
        (slotsF (firsts all) (List.replicate all.length umax) m).set ((firsts all).getD m 0) m from rfl,
        ih (by omega)]
      apply List.ext_getElem (by simp)
      intro j h1 h2
      simp only [List.length_map, List.length_range] at h2
      rw [List.getElem_set]
      simp only [List.getElem_map, List.getElem_range]
      rw [List.take_add_one, List.getElem?_eq_getElem (show m < (firsts all).length by omega)]
      simp only [Option.toList_some, List.mem_append, List.mem_singleton]
      by_cases hj : (firsts all).getD m 0 = j
      · rw [ite_eq_left hj, ite_eq_left (.inr (by rw [← hg, hj]))]
        rw [← hj, hg, hnd.idxOf_getElem]
      · rw [ite_eq_right hj]
        have : ¬j = (firsts all)[m] := fun e => hj (by rw [hg, e])
        simp [this]
  unfold slots1
  rw [key _ (Nat.le_refl _), List.take_length]

/-- **The second loop**: after `i` turns, the non-first claims before `i` hold their duplicate slots and are the
duplicates. -/
theorem dupsL_eq (hN : all.length < umax) : ∀ i ≤ all.length,
    dupsL (firsts all).length (slots1 all) i =
      ((List.range all.length).map fun j => if j ∈ firsts all then (firsts all).idxOf j else
        if j < i then (firsts all).length + (nonF all j).length else umax, nonF all i)
  | 0, _ => by
    rw [slots1_eq]
    simp only [Nat.not_lt_zero, ite_false]
    rfl
  | i + 1, hi => by
    have ih := dupsL_eq hN i (by omega)
    have hfl := X86.Pilot.PBModel.firsts_length all
    show (if (dupsL _ _ i).1.getD i 0 = umax then _ else _) = _
    rw [ih]
    have hget : ((List.range all.length).map fun j => if j ∈ firsts all then (firsts all).idxOf j else
        if j < i then (firsts all).length + (nonF all j).length else umax).getD i 0 =
          if i ∈ firsts all then (firsts all).idxOf i else umax := by
      simp [List.getD_eq_getElem?_getD, show i < all.length by omega]
    rw [hget]
    by_cases hF : i ∈ firsts all
    · have : (firsts all).idxOf i ≠ umax := by
        have := List.idxOf_lt_length_iff.mpr hF
        omega
      rw [ite_eq_left hF, ite_eq_right this, nonF_succ, ite_eq_left hF, List.append_nil]
      congr 1
      refine List.map_congr_left fun j hj => ?_
      by_cases hjF : j ∈ firsts all
      · simp [hjF]
      · have : j ≠ i := fun e => hjF (e ▸ hF)
        simp only [hjF, ite_false]
        by_cases hji : j < i
        · rw [ite_eq_left hji, ite_eq_left (by omega)]
        · rw [ite_eq_right hji, ite_eq_right (by omega)]
    · rw [ite_eq_right hF, ite_eq_left rfl, nonF_succ, ite_eq_right hF]
      congr 1
      apply List.ext_getElem (by simp)
      intro j h1 h2
      simp only [List.length_map, List.length_range] at h2
      rw [List.getElem_set]
      simp only [List.getElem_map, List.getElem_range]
      by_cases hj : i = j
      · subst hj
        simp [hF]
      · rw [ite_eq_right hj]
        by_cases hjF : j ∈ firsts all
        · simp [hjF]
        · simp only [hjF, ite_false]
          by_cases hji : j < i
          · rw [ite_eq_left hji, ite_eq_left (by omega)]
          · rw [ite_eq_right hji, ite_eq_right (by omega)]

/-- **The x86 model's slots and duplicates** after both loops. -/
theorem plan_loops (hN : all.length < umax) :
    (dupsL (firsts all).length (slots1 all) all.length).1 = (List.range all.length).map (tgt all) ∧
      (dupsL (firsts all).length (slots1 all) all.length).2 = nonF all all.length := by
  rw [dupsL_eq all hN all.length (Nat.le_refl _)]
  refine ⟨List.map_congr_left fun j hj => ?_, rfl⟩
  have := List.mem_range.mp hj
  simp only [tgt]
  split <;> simp

end

end X86Bridge.Plan

end
