module

public import X86.Pilot.STHMiss

/-!
# `Hints::push`'s postcondition: a miss, the hints after `Hints::stream`'s push

`MCtx.hints1`: after `Hints::stream`'s push the hints hold `hs` and the name with no entries; `MCtx.blks1`: their
blocks, the new block, the old entries', the name's copy and the empty stream's.
-/

namespace X86.Pilot.STHPush

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model

@[expose] public section

/-- An entry's six words copied, as two headers. -/
theorem ent6 {d d' : DataMem} {p p' : BitVec 64} {j : Nat} (h : elem d' p' 6 j = elem d p 6 j) :
    word d' (p' + BitVec.ofNat 64 (48 * j)) = word d (p + BitVec.ofNat 64 (48 * j)) ∧
      ptrAt d' (p' + BitVec.ofNat 64 (48 * j)) = ptrAt d (p + BitVec.ofNat 64 (48 * j)) ∧
      lenAt d' (p' + BitVec.ofNat 64 (48 * j)) = lenAt d (p + BitVec.ofNat 64 (48 * j)) ∧
      word d' (p' + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 24) =
        word d (p + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 24) ∧
      ptrAt d' (p' + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 24) =
        ptrAt d (p + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 24) ∧
      lenAt d' (p' + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 24) =
        lenAt d (p + BitVec.ofNat 64 (48 * j) + BitVec.ofNat 64 24) := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ent6v (STStream.elem6 d p j)
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := ent6v (h.trans (STStream.elem6 d p j))
  exact ⟨b1.trans a1.symm, b2.trans a2.symm, b3.trans a3.symm, b4.trans a4.symm, b5.trans a5.symm,
    b6.trans a6.symm⟩

theorem cnt_app {hs : List Strm} {s : Strm} {j : Nat} (hj : j < hs.length) : cnt (hs ++ [s]) j = cnt hs j := by
  rw [cnt_of (by simp; omega), cnt_of hj, List.getElem_append_left hj]

theorem cnt_last {hs : List Strm} {s : Strm} : cnt (hs ++ [s]) hs.length = s.2.length := by
  rw [cnt_of (by simp)]
  simp

variable [AllocModel]

section
variable {m1 mS : MachineData} {hs : List Strm} {e q : BitVec 64}

/-- The new block as numbers, its elements. -/
theorem MCtx.geo (c : MCtx m1 mS hs e q) : lenAt mS.dmem (STStream.vOf m1) = hs.length + 1 ∧
    capAt mS.dmem (STStream.vOf m1) ≠ 0 ∧ hs.length + 1 ≤ capAt mS.dmem (STStream.vOf m1) ∧
    Mapped mS.dmem (ptrAt mS.dmem (STStream.vOf m1)) (capAt mS.dmem (STStream.vOf m1) * 48) ∧
    (ptrAt mS.dmem (STStream.vOf m1)).toNat + capAt mS.dmem (STStream.vOf m1) * 48 ≤ 2 ^ 64 ∧
    elems mS.dmem (ptrAt mS.dmem (STStream.vOf m1)) 6 (hs.length + 1) =
      elems m1.dmem (STStream.ptrM m1) 6 hs.length ++ [[STStream.capW m1, q, reg m1 .rdx, 0, 8, 0]] := by
  obtain ⟨-, -, hV, hel, -⟩ := c.pp
  have hn := c.len
  have hL : lenAt mS.dmem (STStream.vOf m1) = hs.length + 1 := by
    have := congrArg List.length hel
    rw [STPush.elems_len, List.length_append, STStream.xsOf, STPush.elems_len] at this
    simp only [List.length_singleton] at this
    omega
  rw [hL] at hel
  have hle := hV.le
  have h0 : capAt mS.dmem (STStream.vOf m1) ≠ 0 := by omega
  obtain ⟨-, -, o3, o4, -, -⟩ := hV.own h0
  unfold NoWrap at o4
  refine ⟨hL, h0, by omega, o3, o4, ?_⟩
  rw [hel]
  unfold STStream.xsOf
  rw [hn]

/-- The separation, from the header's, the entry's and the old block's points of view. -/
theorem MCtx.sr (c : MCtx m1 mS hs e q) :
    (∀ x ∈ (e, 24) :: blkR m1.dmem e 16 :: hBlksOf m1.dmem (STStream.vOf m1) hs, SR (STStream.vOf m1, 24) x) ∧
      (∀ x ∈ blkR m1.dmem e 16 :: hBlksOf m1.dmem (STStream.vOf m1) hs, SR (e, 24) x) ∧
      (∀ x ∈ hBlksOf m1.dmem (STStream.vOf m1) hs, SR (blkR m1.dmem e 16) x) ∧
      Sep (hBlksOf m1.dmem (STStream.vOf m1) hs) := by
  obtain ⟨h1, h2⟩ := sep_cons.mp c.sep
  obtain ⟨h3, h4⟩ := sep_cons.mp h2
  obtain ⟨h5, h6⟩ := sep_cons.mp h4
  exact ⟨h1, h3, h5, h6⟩

/-- A range data memory apart from the old block misses the new block's entries. -/
theorem MCtx.apN (c : MCtx m1 mS hs e q) {r : BitVec 64 × Nat} (hm : r.2 ≠ 0 → Mapped m1.dmem r.1 r.2 ∧
    NoWrap r.1 r.2) (hO : SR r (blkR m1.dmem (STStream.vOf m1) 48)) {j : Nat} (hj : j ≤ hs.length) :
    SR r (hEnt mS.dmem (STStream.vOf m1) j, 48) := fun h0 _ => by
  obtain ⟨-, -, hle, -, n4, -⟩ := c.geo
  obtain ⟨m1', m2⟩ := hm h0
  refine apart_new m1' m2 (Nat.pos_of_ne_zero h0) (by dsimp only; omega) (fun t ht => ?_) (notIn_of_sr hO m2 c.oN)
  have e1 : hEnt mS.dmem (STStream.vOf m1) j + BitVec.ofNat 64 t =
      ptrAt mS.dmem (STStream.vOf m1) + BitVec.ofNat 64 (48 * j + t) := by
    unfold hEnt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e1]
  exact c.newb _ (by omega)

/-- **The old entries**, copied into the new block. -/
theorem MCtx.ent_old (c : MCtx m1 mS hs e q) {j : Nat} (hj : j < hs.length) :
    EntAt mS.dmem (hEnt mS.dmem (STStream.vOf m1) j) hs[j] ∧
      eBlks mS.dmem (hEnt mS.dmem (STStream.vOf m1) j) (cnt hs j) =
        eBlks m1.dmem (hEnt m1.dmem (STStream.vOf m1) j) (cnt hs j) := by
  obtain ⟨-, -, hle, -, n4, hel⟩ := c.geo
  obtain ⟨s1, -, -, s4⟩ := c.sr
  rw [hBlksOf_eq] at s4
  obtain ⟨sH, -⟩ := sep_cons.mp s4
  have hj1 := elem_of hel (Nat.lt_succ_of_lt hj)
  rw [List.getElem?_append_left (by simp [elems, hj])] at hj1
  have hj2 := elem_of (L := elems m1.dmem (STStream.ptrM m1) 6 hs.length) rfl hj
  obtain ⟨c1, p1, l1, c2, p2, l2⟩ := ent6 (Option.some.inj (hj1.trans hj2.symm))
  have mem : ∀ r ∈ eBlks m1.dmem (hEnt m1.dmem (STStream.vOf m1) j) hs[j].2.length,
      r ∈ (List.range hs.length).flatMap fun i => eBlks m1.dmem (hEnt m1.dmem (STStream.vOf m1) i) (cnt hs i) :=
    fun r hr => List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, by rw [cnt_of hj]; exact hr⟩
  have mem' : ∀ r ∈ eBlks m1.dmem (hEnt m1.dmem (STStream.vOf m1) j) hs[j].2.length,
      r ∈ hBlksOf m1.dmem (STStream.vOf m1) hs := fun r hr => by
    rw [hBlksOf_eq]
    exact List.mem_cons_of_mem _ (mem r hr)
  have e1 : (hEnt mS.dmem (STStream.vOf m1) j).toNat = (ptrAt mS.dmem (STStream.vOf m1)).toNat + 48 * j :=
    toNat_add_ofNat _ _ (by omega)
  rw [cnt_of hj]
  refine ent_move_w ((hintsAt_iff.mp c.hints).2.2 j hj) c1 p1 l1 c2 p2 l2 (fun r hr => c.bk_of
    (blks_own c.hints r (mem' r hr)) (s1 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem' r hr)))).symm
    (sH r (mem r hr)).symm (c.win r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (mem' r hr)))))) (by unfold NoWrap; omega) fun r hr =>
    c.apN (fun h0 => (blks_own c.hints r (mem' r hr) h0).imp_right fun h => h.1) (sH r (mem r hr)).symm
      (Nat.le_of_lt hj)

end

end

end X86.Pilot.STHPush
