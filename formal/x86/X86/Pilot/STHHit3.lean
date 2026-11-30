module

public import X86.Pilot.STHHit2

/-!
# `Hints::push`'s postcondition: a push into stream `i`, the entries after

`Ctx.ent_ne`: every other entry as it was, its blocks too; `Ctx.ent_i`: stream `i`'s name as it was, its stream
holding the entry's elements too (`str_push`); `Ctx.hints'`: the hints hold `hsI hs i (vecV d e)`; `Ctx.blks'`: their
blocks, `Rb`'s with the new block and the entry's.
-/

namespace X86.Pilot.STHPush

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees X86.Model

@[expose] public section

/-- `x` appended to stream `i`. -/
def hsI (hs : List Strm) (i : Nat) (x : List V) : List Strm := hs.modify i fun s => (s.1, s.2 ++ [x])

theorem cnt_ne {hs : List Strm} {i j : Nat} {x : List V} (hj : j < hs.length) (hne : j ≠ i) :
    cnt (hsI hs i x) j = cnt hs j := by
  rw [cnt_of (by simp [hsI, hj]), cnt_of hj]
  simp only [hsI]
  rw [List.getElem_modify_ne _ _ (Ne.symm hne)]

theorem cnt_i {hs : List Strm} {i : Nat} {x : List V} (hi : i < hs.length) :
    cnt (hsI hs i x) i = cnt hs i + 1 := by
  rw [cnt_of (by simp [hsI, hi]), cnt_of hi]
  simp [hsI]

variable [AllocModel]

section
variable {d d' : DataMem} {v e : BitVec 64} {hs : List Strm} {i : Nat} {X : BitVec 64 → Prop}

theorem Ctx.hEnt' (c : Ctx d d' v e hs i X) (j : Nat) : hEnt d' v j = hEnt d v j := by
  unfold hEnt
  rw [(hdr_at (x := v) (x' := v) c.hdr (Nat.le_refl _)).2.1]

theorem Ctx.entN (c : Ctx d d' v e hs i X) {j : Nat} (hj : j < hs.length) :
    (hEnt d v j).toNat = (ptrAt d v).toNat + 48 * j ∧ NoWrap (hEnt d v j) 48 := by
  obtain ⟨h0, hl, hle, hb, m1, m2, m3, hS⟩ := c.geo
  have e1 : (hEnt d v j).toNat = (ptrAt d v).toNat + 48 * j := toNat_add_ofNat _ _ (by omega)
  exact ⟨e1, by unfold NoWrap; omega⟩

/-- An entry's blocks in the hints' block's separation. -/
theorem Ctx.entSR (c : Ctx d d' v e hs i X) {j : Nat} (hj : j < hs.length) {r : BitVec 64 × Nat}
    (hr : r ∈ Rb d v hs i) : SR r (hEnt d v j, 48) := by
  obtain ⟨h0, hl, hle, hb, m1, m2, m3, hS⟩ := c.geo
  obtain ⟨-, -, -, s4, -⟩ := c.sr
  have h := (s4 r hr).symm
  rw [hb] at h
  have e1 := (c.entN hj).1
  exact sr_sub h (by omega) (by omega)

/-- **Every other entry as it was.** -/
theorem Ctx.ent_ne (c : Ctx d d' v e hs i X) {j : Nat} (hj : j < hs.length) (hne : j ≠ i) :
    EntAt d' (hEnt d v j) hs[j] ∧ eBlks d' (hEnt d v j) (cnt hs j) = eBlks d (hEnt d v j) (cnt hs j) := by
  obtain ⟨h0, hl, hle, hb, m1, m2, m3, hS⟩ := c.geo
  have hi := c.hi
  have mR : ∀ r ∈ eBlks d (hEnt d v j) (cnt hs j), r ∈ Rb d v hs i := fun r hr => by
    unfold Rb
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr h, hr⟩))
    · refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_map.mpr ⟨j - (i + 1), ?_, by omega⟩, hr⟩)
      exact List.mem_range.mpr (by omega)
  have mR' : ∀ r ∈ eBlks d (hEnt d v j) (hs[j]).2.length, r ∈ Rb d v hs i := fun r hr =>
    mR r (by rw [cnt_of hj]; exact hr)
  have e1 := (c.entN hj).1
  rw [cnt_of hj]
  refine ent_move ((hintsAt_iff.mp c.hints).2.2 j hj) (fun k hk => ?_) (fun r hr => (c.bkR r
    (List.mem_cons_of_mem _ (mR' r hr))).1) (c.entN hj).2 fun r hr => c.entSR hj (mR' r hr)
  have := c.hbyte (t := 48 * j + k) (by omega) (by omega)
  unfold hEnt
  rwa [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **Stream `i`**: its name as it was, the entry's elements appended to its stream. -/
theorem Ctx.ent_i (c : Ctx d d' v e hs i X) :
    EntAt d' (hEnt d v i) ((hs[i]'c.hi).1, (hs[i]'c.hi).2 ++ [vecV d e]) ∧ capAt d' (sA d v i) ≠ 0 ∧
      eBlks d' (hEnt d v i) (cnt hs i + 1) = blkR d (hEnt d v i) 1 ::
        (ptrAt d' (sA d v i), capAt d' (sA d v i) * 24) :: (rI d v hs i ++ [blkR d e 16]) := by
  obtain ⟨h0, hl, hle, hb, m1, m2, m3, hS⟩ := c.geo
  have hi := c.hi
  obtain ⟨n1, nb, st⟩ := (hintsAt_iff.mp c.hints).2.2 i hi
  have e1 := (c.entN hi).1
  have hw : ∀ k < 24, d'.get? (hEnt d v i + BitVec.ofNat 64 k) = d.get? (hEnt d v i + BitVec.ofNat 64 k) :=
    fun k hk => by
      have := c.hbyte (t := 48 * i + k) (by omega) (by omega)
      unfold hEnt
      rwa [BitVec.add_assoc, ← BitVec.ofNat_add]
  obtain ⟨cw, pw, lw⟩ := hdr_at hw (Nat.le_refl _)
  have mA : blkR d (hEnt d v i) 1 ∈ blkR d e 16 :: Rb d v hs i :=
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
  have bA := (c.bkR _ mA).1
  have mI : ∀ r ∈ blkR d e 16 :: (List.range (hs[i]'hi).2.length).map
      (fun j => blkR d (sE d (hEnt d v i + BitVec.ofNat 64 24) j) 16), r ∈ blkR d e 16 :: Rb d v hs i := by
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact List.mem_cons_self
    · refine List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ ?_)))
      unfold rI
      rw [cnt_of hi]
      exact hr
  obtain ⟨s1, s2, s3⟩ := str_push st c.ev c.vp fun r hr => c.bkR r (mI r hr)
  refine ⟨⟨vec_move n1 cw pw lw (BM.of_bk (by decide) n1 bA) fun h0 => (n1.own h0).2.2.2.2.2,
    (bytes_move n1 pw lw bA).trans nb, s1⟩, s2, ?_⟩
  unfold eBlks
  rw [blkR_eq cw pw, cnt_of hi]
  refine congrArg _ (s3.trans ?_)
  unfold rI
  rw [cnt_of hi]
  rfl

end

end

end X86.Pilot.STHPush
