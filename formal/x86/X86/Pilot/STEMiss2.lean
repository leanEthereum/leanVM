module

public import X86.Pilot.STEMiss
public import X86.Pilot.STHMiss3

/-!
# `Hints::extend`: `Hints::stream`'s push, the hints after it

`MC.hints1`: the hints hold `hs` and the name with no entries; `MC.blks1`: their blocks; `MC.sep1`: separated with the
header and `R`; `MC.new1`: the new blocks' bytes the old block's or not data memory.
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model
  X86.Pilot.STHPush

@[expose] public section

variable [AllocModel]

section
variable {m1 mS : MachineData} {hs : List Strm} {R : List (BitVec 64 × Nat)} {q : BitVec 64}

/-- **The new entry**: the name's copy, an empty stream. -/
theorem MC.ent_new (c : MC m1 mS hs R q) :
    EntAt mS.dmem (hEnt mS.dmem (STStream.vOf m1) hs.length) (nm1 m1, []) ∧
      eBlks mS.dmem (hEnt mS.dmem (STStream.vOf m1) hs.length) 0 =
        [blkR mS.dmem (hEnt mS.dmem (STStream.vOf m1) hs.length) 1, (8, 0)] ∧
      (blkR mS.dmem (hEnt mS.dmem (STStream.vOf m1) hs.length) 1).1 = q ∧
      ((blkR mS.dmem (hEnt mS.dmem (STStream.vOf m1) hs.length) 1).2 ≠ 0 → STStream.nOf m1 ≠ 0 ∧
        (blkR mS.dmem (hEnt mS.dmem (STStream.vOf m1) hs.length) 1).2 = STStream.nOf m1) := by
  obtain ⟨-, -, hle, -, n4, hel⟩ := c.geo
  obtain ⟨-, hq1, -⟩ := c.pp
  have n63 := c.n63
  have hj1 := elem_of hel (Nat.lt_succ_self _)
  rw [List.getElem?_append_right (by simp [elems]), show hs.length -
    (elems m1.dmem (STStream.ptrM m1) 6 hs.length).length = 0 by simp [elems], List.getElem?_cons_zero] at hj1
  obtain ⟨c1, p1, l1, c2, p2, l2⟩ := ent6v (Option.some.inj hj1)
  obtain ⟨x, hx⟩ : ∃ x, x = hEnt mS.dmem (STStream.vOf m1) hs.length := ⟨_, rfl⟩
  have hx' : ptrAt mS.dmem (STStream.vOf m1) + BitVec.ofNat 64 (48 * hs.length) = x := hx.symm
  rw [hx'] at c1 p1 l1 c2 p2 l2
  rw [← hx]
  have hcap : capAt mS.dmem x =
      if STStream.nOf m1 = 0 then 0 else STStream.nOf m1 := by
    unfold capAt
    rw [c1, capW_nat]
  have hlen : lenAt mS.dmem x = STStream.nOf m1 := l1
  have hc2 : capAt mS.dmem (x + BitVec.ofNat 64 24) = 0 := by
    unfold capAt
    rw [c2]
    rfl
  have hl2 : lenAt mS.dmem (x + BitVec.ofNat 64 24) = 0 := by
    rw [l2]
    rfl
  have e1 : x.toNat = (ptrAt mS.dmem (STStream.vOf m1)).toNat + 48 * hs.length := by
    rw [← hx']
    exact toNat_add_ofNat _ _ (by omega)
  have hb1 : blkAt mS.dmem x 1 =
      if STStream.nOf m1 = 0 then 0 else STStream.nOf m1 := by
    unfold blkAt
    rw [hcap]
    by_cases hn : STStream.nOf m1 = 0 <;> simp [hn]
  refine ⟨⟨⟨by rw [hlen, hcap]; split <;> omega, by rw [hcap]; split <;> omega, fun h0 => ?_⟩, ?_,
    ⟨⟨by rw [hl2, hc2]; exact Nat.le_refl 0, by rw [hc2]; decide, fun h => absurd hc2 h⟩, by rw [hl2]; rfl,
    fun j hj => absurd hj (Nat.not_lt_zero _)⟩⟩, ?_, p1, fun h0 => ?_⟩
  · have hn : STStream.nOf m1 ≠ 0 := fun hn => h0 (by rw [hcap, hn]; rfl)
    obtain ⟨f1, f2, -, f4, f5⟩ := hq1 hn
    have hc : capAt mS.dmem x * 1 = STStream.nOf m1 := by
      rw [hcap]
      simp [hn]
    rw [hc, p1]
    have qN := f1.1
    unfold Apart at f4 ⊢
    unfold NoWrap at qN
    exact ⟨f5, f2, f1.2.2.1, f1.1, f1.2.2.2, by omega⟩
  · rw [p1, hlen]
    show bytesOf mS.dmem q (STStream.nOf m1) = nm1 m1
    by_cases hn : STStream.nOf m1 = 0
    · unfold nm1
      rw [hn]
      rfl
    · exact (hq1 hn).2.2.1
  · show blkR mS.dmem _ 1 :: [blkR mS.dmem _ 24] = _
    unfold blkR blkAt
    rw [hc2, p2]
    rfl
  · change blkAt mS.dmem x 1 ≠ 0 at h0
    change STStream.nOf m1 ≠ 0 ∧ blkAt mS.dmem x 1 = STStream.nOf m1
    rw [hb1] at h0 ⊢
    by_cases hn : STStream.nOf m1 = 0
    · simp [hn] at h0
    · simp only [hn, ↓reduceIte]
      exact ⟨hn, trivial⟩

/-- **The hints after `Hints::stream`'s push.** -/
theorem MC.hints1 (c : MC m1 mS hs R q) : HintsAt mS.dmem (STStream.vOf m1) (hs ++ [(nm1 m1, [])]) := by
  obtain ⟨hL, -⟩ := c.geo
  obtain ⟨-, -, hV, -⟩ := c.pp
  refine hintsAt_iff.mpr ⟨hV, by rw [hL]; simp, fun j hj => ?_⟩
  rw [List.length_append, List.length_singleton] at hj
  rcases Nat.lt_or_ge j hs.length with h | h
  · rw [List.getElem_append_left h]
    exact (c.ent_old h).1
  · have e1 : j = hs.length := by omega
    subst e1
    rw [List.getElem_append_right (Nat.le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    exact c.ent_new.1

/-- **The hints' blocks after `Hints::stream`'s push.** -/
theorem MC.blks1 (c : MC m1 mS hs R q) : hBlksOf mS.dmem (STStream.vOf m1) (hs ++ [(nm1 m1, [])]) =
    (ptrAt mS.dmem (STStream.vOf m1), capAt mS.dmem (STStream.vOf m1) * 48) ::
      (((List.range hs.length).flatMap fun j => eBlks m1.dmem (hEnt m1.dmem (STStream.vOf m1) j) (cnt hs j)) ++
        [blkR mS.dmem (hEnt mS.dmem (STStream.vOf m1) hs.length) 1, (8, 0)]) := by
  obtain ⟨-, h0, -⟩ := c.geo
  rw [hBlksOf_eq, List.length_append, List.length_singleton, show hs.length + 1 = Nat.succ hs.length from rfl,
    List.range_succ, List.flatMap_append, List.flatMap_singleton, blk_of h0, cnt_last]
  have hf : ((List.range hs.length).flatMap fun j =>
      eBlks mS.dmem (hEnt mS.dmem (STStream.vOf m1) j) (cnt (hs ++ [(nm1 m1, [])]) j)) =
      (List.range hs.length).flatMap fun j => eBlks m1.dmem (hEnt m1.dmem (STStream.vOf m1) j) (cnt hs j) :=
    flatMap_eq fun j hj => by
      have hj' := List.mem_range.mp hj
      rw [cnt_app hj']
      exact (c.ent_old hj').2
  rw [hf, show (nm1 m1, ([] : List (List V))).2.length = 0 from rfl, c.ent_new.2.1]

/-- The ranges other than the new ones: data memory at `m1`, apart from the old block. -/
theorem MC.oth (c : MC m1 mS hs R q) : ∀ y ∈ (STStream.vOf m1, 24) ::
    (((List.range hs.length).flatMap fun j => eBlks m1.dmem (hEnt m1.dmem (STStream.vOf m1) j) (cnt hs j)) ++ R),
    (y.2 ≠ 0 → Mapped m1.dmem y.1 y.2 ∧ NoWrap y.1 y.2) ∧ SR y (blkR m1.dmem (STStream.vOf m1) 48) := by
  obtain ⟨s1, sH, -⟩ := c.sr
  intro y hy
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ⟨fun _ => ⟨c.vM, c.vN⟩, s1 _ (List.mem_append_left _ mem_blk0)⟩
  refine ⟨fun h0 => ?_, (sH y hy).symm⟩
  rcases List.mem_append.mp hy with hy | hy
  · have hm : y ∈ hBlksOf m1.dmem (STStream.vOf m1) hs := by
      rw [hBlksOf_eq]
      exact List.mem_cons_of_mem _ hy
    exact (blks_own c.hints y hm h0).imp_right fun h => h.1
  · exact c.rOk y hy h0

/-- **The separation after `Hints::stream`'s push.** -/
theorem MC.sep1 (c : MC m1 mS hs R q) :
    Sep ((STStream.vOf m1, 24) :: hBlksOf mS.dmem (STStream.vOf m1) (hs ++ [(nm1 m1, [])]) ++ R) := by
  obtain ⟨-, h0, hle, -, n4, -⟩ := c.geo
  obtain ⟨-, hq1, -⟩ := c.pp
  obtain ⟨-, -, hQ1, hQ2⟩ := c.ent_new
  rw [c.blks1]
  have hs0 : Sep ((STStream.vOf m1, 24) ::
      (((List.range hs.length).flatMap fun j => eBlks m1.dmem (hEnt m1.dmem (STStream.vOf m1) j) (cnt hs j)) ++
        R)) := by
    refine sep_sub ?_ c.sep
    rw [hBlksOf_eq, List.cons_append]
    exact ((List.Sublist.refl _).cons _).cons_cons _
  have hL : Sep ((ptrAt mS.dmem (STStream.vOf m1), capAt mS.dmem (STStream.vOf m1) * 48) ::
      blkR mS.dmem (hEnt mS.dmem (STStream.vOf m1) hs.length) 1 :: (8, 0) :: (STStream.vOf m1, 24) ::
      (((List.range hs.length).flatMap fun j => eBlks m1.dmem (hEnt m1.dmem (STStream.vOf m1) j) (cnt hs j)) ++
        R)) := by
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
    simp only [List.count_cons, List.count_append, List.cons_append, List.count_nil]; omega) hL

/-- **The new blocks' bytes**: in the old block or not data memory at `m1`. -/
theorem MC.new1 (c : MC m1 mS hs R q) :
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

end X86.Pilot.STE
