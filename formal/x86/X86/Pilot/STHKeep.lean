module

public import X86.Pilot.STHHit4

/-!
# `Hints::push`'s postcondition: the hints through writes that miss them, `hPush`'s cases

`hints_keep`: the hints' header and blocks kept, the hints too. `hPush_hit`, `hPush_miss`: `hPush` as a push into
stream `i` (`hsI`), a miss as a push into an empty stream appended. `findIdx_eq`: `findIdx?` as a search of the
indices.
-/

namespace X86.Pilot.STHPush

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model

@[expose] public section

/-- `findIdx?` as a search of the indices. -/
theorem findIdx_eq {α : Type} (p : α → Bool) : ∀ (l : List α) (q : Nat → Bool),
    (∀ j (h : j < l.length), q j = p l[j]) → l.findIdx? p = (List.range l.length).find? q
  | [], _, _ => rfl
  | a :: l, q, h => by
    have h0 : p a = q 0 := (h 0 (by simp)).symm
    rw [List.findIdx?_cons, List.length_cons, List.range_succ_eq_map, List.find?_cons, List.find?_map,
      findIdx_eq p l (q ∘ Nat.succ) fun j hj => h (j + 1) (by simp; omega), h0]
    cases q 0 <;> rfl

theorem modify_last {α : Type} (l : List α) (b : α) (f : α → α) : (l ++ [b]).modify l.length f = l ++ [f b] := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show (a :: (l ++ [b])).modify (l.length + 1) f = a :: (l ++ [f b])
    rw [List.modify_succ_cons, ih]

theorem hPush_hit {hs : List Strm} {name : List UInt8} {x : List V} {i : Nat}
    (h : hs.findIdx? (·.1 == name) = some i) : hPush hs name x = hsI hs i x := by
  unfold hPush
  rw [h]
  rfl

theorem hPush_miss {hs : List Strm} {name : List UInt8} {x : List V} (h : hs.findIdx? (·.1 == name) = none) :
    hPush hs name x = hsI (hs ++ [(name, [])]) hs.length x := by
  unfold hPush hsI
  rw [h, modify_last]
  rfl

variable [AllocModel]

/-- **The hints through writes that keep their header and blocks.** -/
theorem hints_keep {d d1 : DataMem} {v : BitVec 64} {hs : List Strm} (h : HintsAt d v hs)
    (hsep : Sep (hBlksOf d v hs)) (hv : KB d d1 v 24) (hb : ∀ r ∈ hBlksOf d v hs, BK d d1 r) :
    HintsAt d1 v hs ∧ hBlksOf d1 v hs = hBlksOf d v hs := by
  obtain ⟨hV, hl, he⟩ := hintsAt_iff.mp h
  obtain ⟨cv, pv, lv⟩ := hdr_at (x := v) (x' := v) hv (Nat.le_refl _)
  have hle := hV.le
  have hH := hb _ mem_blk0
  have hE : ∀ j, hEnt d1 v j = hEnt d v j := fun j => by unfold hEnt; rw [pv]
  rw [hBlksOf_eq] at hsep
  have sH := (sep_cons.mp hsep).1
  have ent : ∀ j (hj : j < hs.length), EntAt d1 (hEnt d v j) hs[j] ∧
      eBlks d1 (hEnt d v j) (cnt hs j) = eBlks d (hEnt d v j) (cnt hs j) := by
    intro j hj
    have h0 : capAt d v ≠ 0 := by omega
    obtain ⟨-, m2, -⟩ := own_of hV (by rw [blk_of h0]; exact Nat.mul_ne_zero h0 (by decide))
    rw [blk_of h0] at m2 hH
    obtain ⟨k1, -⟩ := hH (Nat.mul_ne_zero h0 (by decide))
    unfold NoWrap at m2
    dsimp only at m2
    have e1 : (hEnt d v j).toNat = (ptrAt d v).toNat + 48 * j := toNat_add_ofNat _ _ (by omega)
    have mem : ∀ r ∈ eBlks d (hEnt d v j) hs[j].2.length,
        r ∈ (List.range hs.length).flatMap fun i => eBlks d (hEnt d v i) (cnt hs i) := fun r hr =>
      List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by rw [cnt_of hj]; exact hr⟩
    have mem' : ∀ r ∈ eBlks d (hEnt d v j) hs[j].2.length, r ∈ hBlksOf d v hs := fun r hr => by
      rw [hBlksOf_eq]
      exact List.mem_cons_of_mem _ (mem r hr)
    rw [cnt_of hj]
    refine ent_move (he j hj) (fun k hk => ?_) (fun r hr => hb r (mem' r hr)) (by unfold NoWrap; omega)
      fun r hr => ?_
    · unfold hEnt
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact k1 _ (by omega)
    · have := (sH r (mem r hr)).symm
      rw [blk_of h0] at this
      exact sr_sub this (by omega) (by omega)
  refine ⟨hintsAt_iff.mpr ⟨vec_keep hV (by decide) hv hH, by rw [lv, hl], fun j hj => ?_⟩, ?_⟩
  · rw [hE j]
    exact (ent j hj).1
  · rw [hBlksOf_eq, hBlksOf_eq, blkR_eq cv pv]
    congr 1
    exact flatMap_eq fun j hj => by
      rw [hE j]
      exact (ent j (List.mem_range.mp hj)).2

end

end X86.Pilot.STHPush
