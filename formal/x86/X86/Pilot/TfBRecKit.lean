module

public import X86.Pilot.TfBRecPre

/-!
# `transform_block`: around the recursive call

The callee for chunk `j` (`RecGeo`): its frame `Fr` is in the caller's (`RecGeo.fr`) and misses this frame, the
other chunks, the other digests (`missB`, `missBlk`, `missOut`). A digest of a chunk is one of the block
(`leafH_shift`).
-/

namespace X86.Pilot.TfB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.TransformCache X86.Pilot.LeafHash

@[expose] public section

/-- A digest of rows from `c` on is the block's digest `c + i`. -/
theorem leafH_shift (d : DataMem) (s r : BitVec 64) (c i : Nat) :
    leafH d s (r + BitVec.ofNat 64 (rbOf d s * c)) i = leafH d s r (c + i) := by
  unfold leafH leafL
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add]

section
variable [AllocModel] [XHostV]

/-- The callee for chunk `j`. -/
structure RecGeo (m m' : MachineData) (j : Nat) : Prop where
  pre : Pre m'
  sp : rspOf m' = Bm m
  b : (blkOf m').toNat = (blkOf m).toNat + 8 * (j * subOf m)
  len : lenOf m' = subOf m
  o : (outOf m').toNat = (outOf m).toNat + 32 * (j * rowsC m)
  oNeq : oN m' = 32 * rowsC m
  k : Kept m.dmem m'.dmem
  lt : j < cnt m
  wle : wsz m' + 176 ≤ wsz m

theorem RecGeo.nums {m m' : MachineData} {j : Nat} (hpre : Pre m) (h : RecGeo m m' j) :
    (W m').toNat + wsz m' = (Bm m).toNat ∧ j * subOf m + subOf m ≤ lenOf m ∧ j * rowsC m + rowsC m ≤ 2 ^ rOf m := by
  have g' := h.pre.geo
  have := g'.sp
  have hsl := hpre.slot h.lt
  have hpw : rowsC m * cnt m = 2 ^ rOf m := by
    unfold rowsC cnt; rw [← Nat.pow_add]; congr 1; have := Nat.min_le_left (rOf m) 3; unfold gOf; omega
  refine ⟨by rw [g'.w, ← h.sp]; omega, by rw [Nat.mul_comm]; exact hsl, ?_⟩
  rw [← hpw, ← Nat.succ_mul, Nat.mul_comm (rowsC m)]; exact Nat.mul_le_mul_right _ h.lt

/-- The callee's frame is in the caller's. -/
theorem RecGeo.fr {m m' : MachineData} {j : Nat} (hpre : Pre m) (h : RecGeo m m' j) {q : BitVec 64} (hq : Fr m' q) :
    Fr m q := by
  have g := hpre.geo
  have gs := g.sp
  have gw := g.w
  have gb := g.b
  have gws := g.ws
  have gt := g.top
  have g' := h.pre.geo
  obtain ⟨hW, hb, ho⟩ := h.nums hpre
  have hbN := hpre.bNw
  have hoN := hpre.oNw
  have hbN' := h.pre.bNw
  have hoN' := h.pre.oNw
  have hwN' := h.pre.wNw
  unfold NoWrap at hbN hoN hbN' hoN' hwN'
  have hoNm : oN m = 32 * 2 ^ rOf m := rfl
  have hwsz : wsz m' ≤ wN m' := by unfold wN; omega
  rcases hq with hq | hq | hq | hq | hq
  · refine .inl ?_
    rw [inRange_iff (by omega), h.b, h.len] at hq
    rw [inRange_iff hpre.bNw]
    omega
  · refine .inr (.inl ?_)
    rw [inRange_iff (by omega), h.o, h.oNeq] at hq
    rw [inRange_iff hpre.oNw, hoNm]
    omega
  · refine .inr (.inr (.inl ?_))
    have := h.wle
    rw [inRange_iff (by omega)] at hq
    rw [inRange_iff (hpre.wNw.mono (by unfold wN; omega))]
    omega
  · exact .inr (.inr (.inr (.inl hq)))
  · refine .inr (.inr (.inr (.inr ?_)))
    rcases e : m.dmem.get? q with _ | x
    · rfl
    · have := h.k q (by rw [e]; rfl)
      rw [hq] at this
      exact absurd this (by decide)

/-- A byte of this frame (from `Bm`) misses the callee's frame. -/
theorem RecGeo.missB {m m' : MachineData} {j : Nat} (hpre : Pre m) (h : RecGeo m m' j) {o : Nat} (ho : o < 216) :
    ¬Fr m' (Bm m + BitVec.ofNat 64 o) := by
  have g := hpre.geo
  have gs := g.sp
  have gb := g.b
  have gws := g.ws
  have gt := g.top
  have g' := h.pre.geo
  obtain ⟨hW, -, -⟩ := h.nums hpre
  obtain ⟨rM, rN, rG, rB, rO⟩ := hpre.bm
  have hbN' := h.pre.bNw
  have hoN' := h.pre.oNw
  have hwN' := h.pre.wNw
  unfold NoWrap at rN hbN' hoN' hwN'
  have hbN := hpre.bNw
  have hoN := hpre.oNw
  unfold NoWrap at hbN hoN
  have hoNm : oN m = 32 * 2 ^ rOf m := rfl
  obtain ⟨-, hb2, ho2⟩ := h.nums hpre
  have e : (Bm m + BitVec.ofNat 64 o).toNat = (Bm m).toNat + o := toNat_add_ofNat _ _ (by omega)
  unfold Apart at rB rO
  rintro (hq | hq | hq | hq | hq)
  · rw [inRange_iff (by omega), h.b, h.len, e] at hq; omega
  · rw [inRange_iff (by omega), h.o, h.oNeq, e] at hq; omega
  · rw [inRange_iff (by unfold wN at hwN'; omega), e] at hq; omega
  · exact not_inRange_of_apart rG rN base_nw ho hq
  · have := (rM.of_kept h.k) o ho
    rw [hq] at this
    exact absurd this (by decide)

/-- A block byte outside chunk `j` misses the callee's frame. -/
theorem RecGeo.missBlk {m m' : MachineData} {j : Nat} (hpre : Pre m) (h : RecGeo m m' j) {i : Nat}
    (hi : i < 8 * lenOf m) (hj : i < 8 * (j * subOf m) ∨ 8 * (j * subOf m + subOf m) ≤ i) :
    ¬Fr m' (blkOf m + BitVec.ofNat 64 i) := by
  have g := hpre.geo
  have gw := g.w
  have gws := g.ws
  have g' := h.pre.geo
  obtain ⟨hW, -, -⟩ := h.nums hpre
  have hbN := hpre.bNw
  have hoN := hpre.oNw
  have hbN' := h.pre.bNw
  have hoN' := h.pre.oNw
  have hwN' := h.pre.wNw
  unfold NoWrap at hbN hoN hbN' hoN' hwN'
  have hbo := hpre.bo
  have hbW := hpre.bW
  unfold Apart at hbo hbW
  have hoNm : oN m = 32 * 2 ^ rOf m := rfl
  obtain ⟨-, hb2, ho2⟩ := h.nums hpre
  have e : (blkOf m + BitVec.ofNat 64 i).toNat = (blkOf m).toNat + i := toNat_add_ofNat _ _ (by omega)
  rintro (hq | hq | hq | hq | hq)
  · rw [inRange_iff (by omega), h.b, h.len, e] at hq; omega
  · rw [inRange_iff (by omega), h.o, h.oNeq, e] at hq; omega
  · have := g'.w
    have := h.wle
    have := g.sp
    have hsp' : (rspOf m').toNat = (rspOf m).toNat - 176 := by rw [h.sp, g.b]
    rw [inRange_iff (by unfold wN at hwN'; omega), e] at hq
    unfold wN at hbW; omega
  · exact not_inRange_of_apart hpre.bG hpre.bNw base_nw hi hq
  · have := (hpre.bMap.of_kept h.k) i hi
    rw [hq] at this
    exact absurd this (by decide)

/-- An `out` byte outside chunk `j`'s digests misses the callee's frame. -/
theorem RecGeo.missOut {m m' : MachineData} {j : Nat} (hpre : Pre m) (h : RecGeo m m' j) {i : Nat}
    (hi : i < oN m) (hj : i < 32 * (j * rowsC m) ∨ 32 * (j * rowsC m + rowsC m) ≤ i) :
    ¬Fr m' (outOf m + BitVec.ofNat 64 i) := by
  have g := hpre.geo
  have gw := g.w
  have gws := g.ws
  have g' := h.pre.geo
  obtain ⟨hW, -, -⟩ := h.nums hpre
  have hbN := hpre.bNw
  have hoN := hpre.oNw
  have hbN' := h.pre.bNw
  have hoN' := h.pre.oNw
  have hwN' := h.pre.wNw
  unfold NoWrap at hbN hoN hbN' hoN' hwN'
  have hbo := hpre.bo
  have hoW := hpre.oW
  unfold Apart at hbo hoW
  have hoNm : oN m = 32 * 2 ^ rOf m := rfl
  obtain ⟨-, hb2, ho2⟩ := h.nums hpre
  have e : (outOf m + BitVec.ofNat 64 i).toNat = (outOf m).toNat + i := toNat_add_ofNat _ _ (by omega)
  rintro (hq | hq | hq | hq | hq)
  · rw [inRange_iff (by omega), h.b, h.len, e] at hq; omega
  · rw [inRange_iff (by omega), h.o, h.oNeq, e] at hq; omega
  · have := g'.w
    have := h.wle
    have := g.sp
    have hsp' : (rspOf m').toNat = (rspOf m).toNat - 176 := by rw [h.sp, g.b]
    rw [inRange_iff (by unfold wN at hwN'; omega), e] at hq
    unfold wN at hoW; omega
  · exact not_inRange_of_apart hpre.oG hpre.oNw base_nw hi hq
  · have := (hpre.oMap.of_kept h.k) i hi
    rw [hq] at this
    exact absurd this (by decide)

end

end

end X86.Pilot.TfB
