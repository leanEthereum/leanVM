module

public import X86.Pilot.STHMiss3

/-!
# `Hints::push`'s postcondition: a miss, the blocks after `Hints::stream`'s push

`MCtx.eK`: the entry's header and block kept; `MCtx.sep1`: the header, the entry's block and the hints' blocks
pairwise apart; `MCtx.new1`: each byte of the hints' blocks in an old block or not data memory at `m1`.
-/

namespace X86.Pilot.STHPush

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model

@[expose] public section

variable [AllocModel]

section
variable {m1 mS : MachineData} {hs : List Strm} {e q : BitVec 64}

/-- The entry's header and block kept. -/
theorem MCtx.eK (c : MCtx m1 mS hs e q) : KB m1.dmem mS.dmem e 24 ∧ BK m1.dmem mS.dmem (blkR m1.dmem e 16) := by
  obtain ⟨s1, s2, s3, -⟩ := c.sr
  have hb := base_nw (self := ‹AllocModel›)
  have hv := (s1 _ List.mem_cons_self).symm
  have hO := s2 _ (List.mem_cons_of_mem _ mem_blk0)
  refine ⟨fun t ht => c.kept_of (c.eM t ht) (notIn_of_sr hv c.eN (fun _ => c.vN) t ht)
    (notIn_of_sr hO c.eN c.oN t ht) (not_inRange_of_apart c.eG c.eN hb ht)
    (c.win _ (List.mem_cons_of_mem _ List.mem_cons_self) t ht), c.bk_of (own_of c.ev)
    (s1 _ (List.mem_cons_of_mem _ List.mem_cons_self)).symm (s3 _ mem_blk0)
    (c.win _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))⟩

/-- The ranges other than the new ones: data memory at `m1`, apart from the old block. -/
theorem MCtx.oth (c : MCtx m1 mS hs e q) : ∀ y ∈ (STStream.vOf m1, 24) :: blkR m1.dmem e 16 ::
    ((List.range hs.length).flatMap fun j => eBlks m1.dmem (hEnt m1.dmem (STStream.vOf m1) j) (cnt hs j)),
    (y.2 ≠ 0 → Mapped m1.dmem y.1 y.2 ∧ NoWrap y.1 y.2) ∧ SR y (blkR m1.dmem (STStream.vOf m1) 48) := by
  obtain ⟨s1, -, s3, s4⟩ := c.sr
  rw [hBlksOf_eq] at s4
  obtain ⟨sH, -⟩ := sep_cons.mp s4
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ⟨fun _ => ⟨c.vM, c.vN⟩, s1 _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mem_blk0))⟩
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ⟨fun h0 => (own_of c.ev h0).imp_right fun h => h.1, s3 _ mem_blk0⟩
  · have hm : y ∈ hBlksOf m1.dmem (STStream.vOf m1) hs := by
      rw [hBlksOf_eq]
      exact List.mem_cons_of_mem _ hy
    exact ⟨fun h0 => (blks_own c.hints y hm h0).imp_right fun h => h.1, (sH y hy).symm⟩

/-- **The separation after `Hints::stream`'s push.** -/
theorem MCtx.sep1 (c : MCtx m1 mS hs e q) :
    Sep ((STStream.vOf m1, 24) :: blkR mS.dmem e 16 :: hBlksOf mS.dmem (STStream.vOf m1) (hs ++ [(nm1 m1, [])])) := by
  obtain ⟨-, h0, hle, -, n4, -⟩ := c.geo
  obtain ⟨-, hq1, -⟩ := c.pp
  obtain ⟨-, -, hQ1, hQ2⟩ := c.ent_new
  obtain ⟨kh, -⟩ := c.eK
  obtain ⟨ce, pe, -⟩ := hdr_at (x := e) (x' := e) kh (Nat.le_refl _)
  rw [c.blks1, blkR_eq ce pe]
  obtain ⟨-, h2⟩ := sep_cons.mp c.sep
  obtain ⟨-, h4⟩ := sep_cons.mp h2
  have hs0 : Sep ((STStream.vOf m1, 24) :: blkR m1.dmem e 16 ::
      ((List.range hs.length).flatMap fun j => eBlks m1.dmem (hEnt m1.dmem (STStream.vOf m1) j) (cnt hs j))) := by
    refine sep_sub ?_ c.sep
    rw [hBlksOf_eq]
    exact ((((List.Sublist.refl _).cons _).cons_cons _).cons _).cons_cons _
  have hL : Sep ((ptrAt mS.dmem (STStream.vOf m1), capAt mS.dmem (STStream.vOf m1) * 48) ::
      blkR mS.dmem (hEnt mS.dmem (STStream.vOf m1) hs.length) 1 :: (8, 0) :: (STStream.vOf m1, 24) ::
      blkR m1.dmem e 16 ::
      ((List.range hs.length).flatMap fun j => eBlks m1.dmem (hEnt m1.dmem (STStream.vOf m1) j) (cnt hs j))) := by
    refine sep_cons.mpr ⟨fun y hy => ?_, sep_cons.mpr ⟨fun y hy => ?_, sep_cons.mpr ⟨fun y _ h => absurd rfl h, hs0⟩⟩⟩
    · -- the new block against the rest
      intro hn hy0
      rcases List.mem_cons.mp hy with rfl | hy
      · obtain ⟨hn', he⟩ := hQ2 hy0
        have := (hq1 hn').2.2.2.1
        rw [hQ1, he]
        exact this
      rcases List.mem_cons.mp hy with rfl | hy
      · exact absurd rfl hy0
      · obtain ⟨hm, hO⟩ := c.oth y hy
        obtain ⟨m1', m2⟩ := hm hy0
        exact (apart_new m1' m2 (Nat.pos_of_ne_zero hy0) (Nat.pos_of_ne_zero hn) c.newb
          (notIn_of_sr hO m2 c.oN)).symm
    · -- the name's copy against the rest
      intro hn hy0
      rcases List.mem_cons.mp hy with rfl | hy
      · exact absurd rfl hy0
      · obtain ⟨hm, -⟩ := c.oth y hy
        obtain ⟨m1', m2⟩ := hm hy0
        obtain ⟨hn', he⟩ := hQ2 hn
        have hF := (hq1 hn').1
        refine (apart_new (O := (0, 0)) m1' m2 (Nat.pos_of_ne_zero hy0) (Nat.pos_of_ne_zero hn)
          (fun t ht => .inr ?_) fun t _ h => by unfold InRange at h; omega).symm
        rw [hQ1]
        rw [he] at ht
        exact hF.2.1 t ht
  exact sep_perm (List.perm_iff_count.mpr fun x => by
    simp only [List.count_cons, List.count_append, List.count_nil]; omega) hL

/-- **The new blocks' bytes**: in the old block or not data memory at `m1`. -/
theorem MCtx.new1 (c : MCtx m1 mS hs e q) :
    ∀ r ∈ hBlksOf mS.dmem (STStream.vOf m1) (hs ++ [(nm1 m1, [])]), ∀ t < r.2,
      InAny (hBlksOf m1.dmem (STStream.vOf m1) hs) (r.1 + BitVec.ofNat 64 t) ∨
        m1.dmem.get? (r.1 + BitVec.ofNat 64 t) = none := by
  obtain ⟨-, hq1, -⟩ := c.pp
  obtain ⟨-, -, hQ1, hQ2⟩ := c.ent_new
  intro r hr t ht
  rw [c.blks1] at hr
  simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | (hr | rfl | rfl)
  · rcases c.newb t ht with h | h
    · exact .inl ⟨_, mem_blk0, h⟩
    · exact .inr h
  · refine .inl ⟨r, ?_, inRange_self ht⟩
    rw [hBlksOf_eq]
    exact List.mem_cons_of_mem _ hr
  · obtain ⟨hn', he⟩ := hQ2 (by omega)
    rw [hQ1]
    rw [he] at ht
    exact .inr ((hq1 hn').1.2.1 t ht)
  · exact absurd ht (Nat.not_lt_zero _)

end

end

end X86.Pilot.STHPush
