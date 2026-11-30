module

public import X86.Pilot.STHHit

/-!
# `Hints::push`'s postcondition: a push into stream `i`, the blocks before

The hints' blocks split at stream `i` (`dec`): `Ab` before, its name's block, its old block, its entries' (`rI`),
`Bb` after; `Rb` all but the old block. `Ctx.sr`: the old block, the header, the entry's block, the hints' block and
`Rb` pairwise apart. `Ctx.hdr`: the hints' header kept; `Ctx.hbyte`: the hints' block kept outside stream `i`'s
header; `Ctx.bkR`: the entry's block and `Rb`'s kept, apart from the old block.
-/

namespace X86.Pilot.STHPush

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model

@[expose] public section

variable [AllocModel]

/-- Entry `j`'s blocks. -/
def fB (d : DataMem) (v : BitVec 64) (hs : List Strm) (j : Nat) : List (BitVec 64 × Nat) :=
  eBlks d (hEnt d v j) (cnt hs j)
/-- The entries' blocks before stream `i`. -/
def Ab (d : DataMem) (v : BitVec 64) (hs : List Strm) (i : Nat) : List (BitVec 64 × Nat) :=
  (List.range i).flatMap (fB d v hs)
/-- The entries' blocks after stream `i`. -/
def Bb (d : DataMem) (v : BitVec 64) (hs : List Strm) (i : Nat) : List (BitVec 64 × Nat) :=
  ((List.range (hs.length - (i + 1))).map (i + 1 + ·)).flatMap (fB d v hs)
/-- Stream `i`'s entries' blocks. -/
def rI (d : DataMem) (v : BitVec 64) (hs : List Strm) (i : Nat) : List (BitVec 64 × Nat) :=
  (List.range (cnt hs i)).map fun j => blkR d (sE d (sA d v i) j) 16
/-- The entries' blocks but stream `i`'s old block. -/
def Rb (d : DataMem) (v : BitVec 64) (hs : List Strm) (i : Nat) : List (BitVec 64 × Nat) :=
  Ab d v hs i ++ blkR d (hEnt d v i) 1 :: rI d v hs i ++ Bb d v hs i

omit [AllocModel] in
theorem dec {d : DataMem} {v : BitVec 64} {hs : List Strm} {i : Nat} (hi : i < hs.length) :
    hBlksOf d v hs = blkR d v 48 :: (Ab d v hs i ++ (blkR d (hEnt d v i) 1 :: blkR d (sA d v i) 24 :: rI d v hs i) ++
      Bb d v hs i) := by
  rw [hBlksOf_eq, flatMap_at _ hi]
  rfl

omit [AllocModel] in
theorem memR {d : DataMem} {v : BitVec 64} {hs : List Strm} {i : Nat} (hi : i < hs.length)
    {x : BitVec 64 × Nat} (h : x ∈ Rb d v hs i) : x ∈ hBlksOf d v hs := by
  rw [dec hi]
  unfold Rb at h
  simp only [List.mem_cons, List.mem_append] at h ⊢
  rcases h with (h | h | h) | h <;> simp [h]

omit [AllocModel] in
theorem perm_old {d : DataMem} {v e : BitVec 64} {hs : List Strm} {i : Nat} (hi : i < hs.length) :
    ((v, 24) :: blkR d e 16 :: hBlksOf d v hs).Perm
      (blkR d (sA d v i) 24 :: (v, 24) :: blkR d e 16 :: blkR d v 48 :: Rb d v hs i) := by
  rw [dec hi]
  have p := (perm_mid (Ab d v hs i) (Bb d v hs i) (rI d v hs i) (blkR d (hEnt d v i) 1) (blkR d (sA d v i) 24)
    (blkR d (sA d v i) 24) (blkR d (sA d v i) 24)).1
  exact (((p.cons _).cons _).cons _).trans
    (List.perm_middle (l₁ := [(v, 24), blkR d e 16, blkR d v 48]) (a := blkR d (sA d v i) 24) (l₂ := Rb d v hs i))

section
variable {d d' : DataMem} {v e : BitVec 64} {hs : List Strm} {i : Nat} {X : BitVec 64 → Prop}

/-- The separation, from the old block's point of view. -/
theorem Ctx.sr (c : Ctx d d' v e hs i X) :
    (∀ x ∈ (v, 24) :: blkR d e 16 :: blkR d v 48 :: Rb d v hs i, SR (blkR d (sA d v i) 24) x) ∧
      (∀ x ∈ blkR d e 16 :: blkR d v 48 :: Rb d v hs i, SR (v, 24) x) ∧
      (∀ x ∈ blkR d v 48 :: Rb d v hs i, SR (blkR d e 16) x) ∧ (∀ x ∈ Rb d v hs i, SR (blkR d v 48) x) ∧
      Sep (Rb d v hs i) := by
  obtain ⟨h1, h2⟩ := sep_cons.mp (sep_perm (perm_old c.hi) c.sep)
  obtain ⟨h3, h4⟩ := sep_cons.mp h2
  obtain ⟨h5, h6⟩ := sep_cons.mp h4
  obtain ⟨h7, h8⟩ := sep_cons.mp h6
  exact ⟨h1, h3, h5, h7, h8⟩

/-- The hints' block as numbers, stream `i`'s header inside it. -/
theorem Ctx.geo (c : Ctx d d' v e hs i X) : capAt d v ≠ 0 ∧ lenAt d v = hs.length ∧ hs.length ≤ capAt d v ∧
    blkR d v 48 = (ptrAt d v, capAt d v * 48) ∧ Mapped d (ptrAt d v) (capAt d v * 48) ∧
    (ptrAt d v).toNat + capAt d v * 48 ≤ 2 ^ 64 ∧ Apart (ptrAt d v) (capAt d v * 48) base size ∧
    (sA d v i).toNat = (ptrAt d v).toNat + 48 * i + 24 := by
  obtain ⟨hv, hl, -⟩ := hintsAt_iff.mp c.hints
  have hle := hv.le
  have hi := c.hi
  have h0 : capAt d v ≠ 0 := by omega
  have hb := blk_of (e := 48) h0
  obtain ⟨m1, m2, m3⟩ := own_of hv (by rw [hb]; exact Nat.mul_ne_zero h0 (by decide))
  rw [hb] at m1 m2 m3
  dsimp only at m1 m2 m3
  unfold NoWrap at m2
  refine ⟨h0, hl, by omega, hb, m1, m2, m3, ?_⟩
  unfold sA hEnt
  rw [toNat_add_ofNat _ _ (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]

/-- Stream `i`'s header lies in the hints' block. -/
theorem Ctx.srS (c : Ctx d d' v e hs i X) {r : BitVec 64 × Nat} (h : SR r (blkR d v 48)) : SR r (sA d v i, 24) := by
  obtain ⟨h0, hl, hle, hb, -, m2, -, hS⟩ := c.geo
  rw [hb] at h
  have hi := c.hi
  exact sr_sub h (by omega) (by omega)

theorem Ctx.sN (c : Ctx d d' v e hs i X) : NoWrap (sA d v i) 24 := by
  obtain ⟨h0, hl, hle, -, -, m2, -, hS⟩ := c.geo
  have hi := c.hi
  unfold NoWrap
  omega

/-- The hints' header kept. -/
theorem Ctx.hdr (c : Ctx d d' v e hs i X) : KB d d' v 24 := by
  obtain ⟨s1, s2, -, -, -⟩ := c.sr
  have aS := c.srS (s2 _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have nO := notIn_of_sr (s1 _ List.mem_cons_self).symm c.vN c.oN
  have hb := base_nw (self := ‹AllocModel›)
  intro t ht
  exact c.kept_of (c.vM t ht) (not_inRange_of_apart (aS (by dsimp only; omega) (by dsimp only; omega)) c.vN c.sN ht)
    (nO t ht) (not_inRange_of_apart c.vG c.vN hb ht) (c.hX _ List.mem_cons_self t ht)

/-- The hints' block kept outside stream `i`'s header. -/
theorem Ctx.hbyte (c : Ctx d d' v e hs i X) {t : Nat} (ht : t < capAt d v * 48)
    (hti : t < 48 * i + 24 ∨ 48 * i + 48 ≤ t) :
    d'.get? (ptrAt d v + BitVec.ofNat 64 t) = d.get? (ptrAt d v + BitVec.ofNat 64 t) := by
  obtain ⟨h0, hl, hle, hb, m1, m2, m3, hS⟩ := c.geo
  obtain ⟨s1, -, -, -, -⟩ := c.sr
  have hO := s1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  rw [hb] at hO
  have nO := notIn_of_sr hO.symm (by unfold NoWrap; omega) c.oN
  have hbn := base_nw (self := ‹AllocModel›)
  have hX := c.hX _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem_blk0))
  rw [hb] at hX
  have hi := c.hi
  refine c.kept_of (m1 t ht) (fun h => ?_) (nO t ht) (not_inRange_of_apart m3 (by unfold NoWrap; omega) hbn ht)
    (hX t ht)
  rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
  omega

/-- The entry's block and `Rb`'s: kept, apart from the old block. -/
theorem Ctx.bkR (c : Ctx d d' v e hs i X) :
    ∀ r ∈ blkR d e 16 :: Rb d v hs i, BK d d' r ∧ SR r (blkR d (sA d v i) 24) := by
  obtain ⟨s1, -, s3, s4, -⟩ := c.sr
  intro r hr
  have hO : SR r (blkR d (sA d v i) 24) := (s1 r (List.mem_cons_of_mem _ (by
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)))).symm
  refine ⟨c.bk_of ?_ ?_ (fun h0 => ?_) c.sN hO, hO⟩
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact own_of c.ev
    · exact blks_own c.hints r (memR c.hi hr)
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact c.hX _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · exact c.hX r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (memR c.hi hr)))
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact c.srS (s3 _ List.mem_cons_self) h0 (by dsimp only; omega)
    · exact c.srS (s4 r hr).symm h0 (by dsimp only; omega)

end

end

end X86.Pilot.STHPush
