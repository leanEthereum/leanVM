module

public import X86.Pilot.STEApp2

/-!
# `Hints::extend`: a turn's append, the entries

What survives the append (`hdrV`, `hdrO`: the headers; `vbyte`, `obyte`: the vectors' blocks outside the two stream
headers; `bkR`: every other block, apart from the old block); every other entry as it was (`entV`, `entO`); `self`'s
stream `i` holding `other`'s stream `t`'s entries after its own (`entI`), `other`'s stream `t` empty (`entT`).
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model
  X86.Pilot.STHPush

@[expose] public section

variable [AllocModel]

omit [AllocModel] in
theorem memRo {d : DataMem} {o : BitVec 64} {O : List Strm} {t : Nat} (ht : t < O.length) {r : BitVec 64 × Nat}
    (h : r ∈ Ro d o O t) : r ∈ hBlksOf d o O := by
  rw [decO ht]
  exact List.mem_cons_of_mem _ h

section
variable {d d' : DataMem} {v o : BitVec 64} {H O : List Strm} {i t : Nat} {Ex : List (BitVec 64 × Nat)}
  {X : BitVec 64 → Prop}

omit [AllocModel] in
theorem mQ {r : BitVec 64 × Nat} (h : r ∈ Rb d v H i ∨ r ∈ Ro d o O t) :
    r ∈ Rb d v H i ++ Ro d o O t ++ Ex := by
  rcases h with h | h
  · exact List.mem_append_left _ (List.mem_append_left _ h)
  · exact List.mem_append_left _ (List.mem_append_right _ h)

/-- `self`'s header kept. -/
theorem ACtx.hdrV (c : ACtx d d' v o H O i t Ex X) : KB d d' v 24 := by
  obtain ⟨s1, -, -, -, -⟩ := c.sr2
  have aS := srS c.hv c.hi (s1 _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have aZ := srS c.ho c.ht (s1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have nO := notIn_of_sr (c.sr.1 _ List.mem_cons_self).symm c.vN c.yN
  have hb := base_nw (self := ‹AllocModel›)
  intro u hu
  exact c.kept_of (c.vM u hu) (notIn_of_sr aS c.vN (fun _ => sN c.hv c.hi) u hu)
    (notIn_of_sr aZ c.vN (fun _ => sN c.ho c.ht) u hu) (nO u hu) (not_inRange_of_apart c.vG c.vN hb hu)
    (c.hX _ List.mem_cons_self u hu)

/-- `other`'s header kept. -/
theorem ACtx.hdrO (c : ACtx d d' v o H O i t Ex X) : KB d d' o 24 := by
  obtain ⟨s1, s2, -, -, -⟩ := c.sr2
  have aS := srS c.hv c.hi (s2 _ List.mem_cons_self)
  have aZ := srS c.ho c.ht (s2 _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have nO := notIn_of_sr (c.sr.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)).symm c.oN c.yN
  have hb := base_nw (self := ‹AllocModel›)
  intro u hu
  exact c.kept_of (c.oM u hu) (notIn_of_sr aS c.oN (fun _ => sN c.hv c.hi) u hu)
    (notIn_of_sr aZ c.oN (fun _ => sN c.ho c.ht) u hu) (nO u hu) (not_inRange_of_apart c.oG c.oN hb hu)
    (c.hX _ (List.mem_cons_of_mem _ List.mem_cons_self) u hu)

/-- `self`'s vector block kept outside stream `i`'s header. -/
theorem ACtx.vbyte (c : ACtx d d' v o H O i t Ex X) {u : Nat} (hu : u < capAt d v * 48)
    (hui : u < 48 * i + 24 ∨ 48 * i + 48 ≤ u) :
    d'.get? (ptrAt d v + BitVec.ofNat 64 u) = d.get? (ptrAt d v + BitVec.ofNat 64 u) := by
  obtain ⟨h0, hl, hle, hb, m1, m2, m3, hS⟩ := hgeo c.hv c.hi
  obtain ⟨-, -, s3, -, -⟩ := c.sr2
  have hY := c.sr.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have aZ := srS c.ho c.ht (s3 _ List.mem_cons_self)
  rw [hb] at hY aZ
  have nO := notIn_of_sr hY.symm (by unfold NoWrap; omega) c.yN
  have nZ := notIn_of_sr aZ (by unfold NoWrap; omega) (fun _ => sN c.ho c.ht)
  have hbn := base_nw (self := ‹AllocModel›)
  have hX := c.hX _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ mem_blk0)))
  rw [hb] at hX
  have hi := c.hi
  refine c.kept_of (m1 u hu) (fun h => ?_) (nZ u hu) (nO u hu)
    (not_inRange_of_apart m3 (by unfold NoWrap; omega) hbn hu) (hX u hu)
  rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
  omega

/-- `other`'s vector block kept outside stream `t`'s header. -/
theorem ACtx.obyte (c : ACtx d d' v o H O i t Ex X) {u : Nat} (hu : u < capAt d o * 48)
    (hut : u < 48 * t + 24 ∨ 48 * t + 48 ≤ u) :
    d'.get? (ptrAt d o + BitVec.ofNat 64 u) = d.get? (ptrAt d o + BitVec.ofNat 64 u) := by
  obtain ⟨h0, hl, hle, hb, m1, m2, m3, hS⟩ := hgeo c.ho c.ht
  obtain ⟨-, -, s3, -, -⟩ := c.sr2
  have hY := c.sr.1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have aS := srS c.hv c.hi (s3 _ List.mem_cons_self).symm
  rw [hb] at hY aS
  have nO := notIn_of_sr hY.symm (by unfold NoWrap; omega) c.yN
  have nS := notIn_of_sr aS (by unfold NoWrap; omega) (fun _ => sN c.hv c.hi)
  have hbn := base_nw (self := ‹AllocModel›)
  have hX := c.hX _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ mem_blk0)))
  rw [hb] at hX
  have ht := c.ht
  refine c.kept_of (m1 u hu) (nS u hu) (fun h => ?_) (nO u hu)
    (not_inRange_of_apart m3 (by unfold NoWrap; omega) hbn hu) (hX u hu)
  rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
  omega

/-- Every block but the vectors' and the old block: kept, apart from the old block. -/
theorem ACtx.bkR (c : ACtx d d' v o H O i t Ex X) {r : BitVec 64 × Nat} (h : r ∈ Rb d v H i ∨ r ∈ Ro d o O t) :
    BK d d' r ∧ SR r (blkR d (sA d v i) 24) := by
  obtain ⟨-, -, s3, s4, -⟩ := c.sr2
  have mq := mQ (Ex := Ex) h
  have hO : SR r (blkR d (sA d v i) 24) := (c.sr.1 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mq))))).symm
  have hm : r ∈ hBlksOf d v H ++ hBlksOf d o O := by
    rcases h with h | h
    · exact List.mem_append_left _ (memR c.hi h)
    · exact List.mem_append_right _ (memRo c.ht h)
  refine ⟨c.bk_of ?_ (c.hX r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))) ?_ ?_ hO, hO⟩
  · rcases h with h | h
    · exact blks_own c.hv r (memR c.hi h)
    · exact blks_own c.ho r (memRo c.ht h)
  · exact srS c.hv c.hi (s3 r (List.mem_cons_of_mem _ mq)).symm
  · exact srS c.ho c.ht (s4 r mq).symm

theorem ACtx.ptrV (c : ACtx d d' v o H O i t Ex X) : ptrAt d' v = ptrAt d v :=
  (hdr_at (x := v) (x' := v) c.hdrV (Nat.le_refl _)).2.1

theorem ACtx.ptrO (c : ACtx d d' v o H O i t Ex X) : ptrAt d' o = ptrAt d o :=
  (hdr_at (x := o) (x' := o) c.hdrO (Nat.le_refl _)).2.1

/-- **Every other entry of `self` as it was.** -/
theorem ACtx.entV (c : ACtx d d' v o H O i t Ex X) {j : Nat} (hj : j < H.length) (hne : j ≠ i) :
    EntAt d' (hEnt d v j) H[j] ∧ eBlks d' (hEnt d v j) (cnt H j) = eBlks d (hEnt d v j) (cnt H j) := by
  obtain ⟨h0, hl, hle, hb, m1, m2, m3, hS⟩ := hgeo c.hv c.hi
  obtain ⟨-, -, s3, -, -⟩ := c.sr2
  have hi := c.hi
  have mR : ∀ r ∈ eBlks d (hEnt d v j) (cnt H j), r ∈ Rb d v H i := fun r hr => by
    unfold Rb
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr h, hr⟩))
    · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_map.mpr ⟨j - (i + 1), ?_, by omega⟩, hr⟩)
      exact List.mem_range.mpr (by omega)
  have mR' : ∀ r ∈ eBlks d (hEnt d v j) (H[j]).2.length, r ∈ Rb d v H i := fun r hr =>
    mR r (by rw [cnt_of hj]; exact hr)
  have e1 := (hEnt_nat c.hv hj).1
  rw [cnt_of hj]
  refine ent_move ((hintsAt_iff.mp c.hv).2.2 j hj) (fun k hk => ?_) (fun r hr => (c.bkR (.inl (mR' r hr))).1)
    (hEnt_nat c.hv hj).2 fun r hr => ?_
  · have := c.vbyte (u := 48 * j + k) (by omega) (by omega)
    unfold hEnt
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add]
  · have h := s3 r (List.mem_cons_of_mem _ (mQ (Ex := Ex) (.inl (mR' r hr))))
    rw [hb] at h
    exact sr_sub h.symm (by omega) (by omega)

/-- **Every other entry of `other` as it was.** -/
theorem ACtx.entO (c : ACtx d d' v o H O i t Ex X) {j : Nat} (hj : j < O.length) (hne : j ≠ t) :
    EntAt d' (hEnt d o j) O[j] ∧ eBlks d' (hEnt d o j) (cnt O j) = eBlks d (hEnt d o j) (cnt O j) := by
  obtain ⟨h0, hl, hle, hb, m1, m2, m3, hS⟩ := hgeo c.ho c.ht
  obtain ⟨-, -, -, s4, -⟩ := c.sr2
  have ht := c.ht
  have mR : ∀ r ∈ eBlks d (hEnt d o j) (cnt O j), r ∈ Ro d o O t := fun r hr => by
    unfold Ro
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr h, hr⟩))
    · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_map.mpr ⟨j - (t + 1), ?_, by omega⟩, hr⟩)
      exact List.mem_range.mpr (by omega)
  have mR' : ∀ r ∈ eBlks d (hEnt d o j) (O[j]).2.length, r ∈ Ro d o O t := fun r hr =>
    mR r (by rw [cnt_of hj]; exact hr)
  have e1 := (hEnt_nat c.ho hj).1
  rw [cnt_of hj]
  refine ent_move ((hintsAt_iff.mp c.ho).2.2 j hj) (fun k hk => ?_) (fun r hr => (c.bkR (.inr (mR' r hr))).1)
    (hEnt_nat c.ho hj).2 fun r hr => ?_
  · have := c.obyte (u := 48 * j + k) (by omega) (by omega)
    unfold hEnt
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add]
  · have h := s4 r (mQ (Ex := Ex) (.inr (mR' r hr)))
    rw [hb] at h
    exact sr_sub h.symm (by omega) (by omega)

end

end

end X86.Pilot.STE
