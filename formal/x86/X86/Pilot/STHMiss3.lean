module

public import X86.Pilot.STHMiss2

/-!
# `Hints::push`'s postcondition: a miss, the new entry

`MCtx.ent_new`: the new entry, the name's copy and an empty stream; `MCtx.hints1`: the hints hold `hs` and the name
with no entries; `MCtx.blks1`: their blocks.
-/

namespace X86.Pilot.STHPush

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model

@[expose] public section

variable [AllocModel]

section
variable {m1 mS : MachineData} {hs : List Strm} {e q : BitVec 64}

/-- The name `Hints::stream` was given. -/
def nm1 (m1 : MachineData) : List UInt8 := bytesOf m1.dmem (STStream.nmOf m1) (STStream.nOf m1)

omit [AllocModel] in
theorem capW_nat (m1 : MachineData) :
    (STStream.capW m1).toNat = if STStream.nOf m1 = 0 then 0 else STStream.nOf m1 := by
  unfold STStream.capW
  by_cases hn : STStream.nOf m1 = 0 <;> simp only [hn, ↓reduceIte] <;> rfl

/-- **The new entry**: the name's copy, an empty stream. -/
theorem MCtx.ent_new (c : MCtx m1 mS hs e q) :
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
theorem MCtx.hints1 (c : MCtx m1 mS hs e q) : HintsAt mS.dmem (STStream.vOf m1) (hs ++ [(nm1 m1, [])]) := by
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
theorem MCtx.blks1 (c : MCtx m1 mS hs e q) : hBlksOf mS.dmem (STStream.vOf m1) (hs ++ [(nm1 m1, [])]) =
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

end

end

end X86.Pilot.STHPush
