module

public import X86.Pilot.ExecScalarsReadPost
import all Kraken.Mem

/-!
# `cpu::execute::execute_scalars`: `Mem::read`'s effect, byte facts

Tools for `post_of`: ranges apart share no byte (`nin`), blocks sharing no byte are apart (`apartL_of`), two distinct
blocks of a `Mem` share no byte (`mb_disj`, by their index in `memBlocks`). `PA d M q`: what a byte of a page or of
the array after `Mem::at` was before it (an old page's, the old array's, or not data memory): `pa_pg`, `pa_arr`. Such
a byte is in no other block of the old `Mem` (`pa_not`) and outside any range all the blocks avoid (`pa_out`). The
cell's bytes lie in its page (`inPg_of`); a cell of zero bytes is `Cell::UNWRITTEN` (`cellOf_zero`).
-/

namespace X86.Pilot.ExecScalarsRead

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemCall
open X86.Pilot.ExecScalarsMemSpec

@[expose] public section

/-- Two ranges apart share no byte. -/
theorem nin {a b q : BitVec 64} {n k : Nat} (h : Apart a n b k) (ha : NoWrap a n) (hb : NoWrap b k)
    (h1 : InRange a n q) : ¬InRange b k q := by
  unfold NoWrap at ha hb
  unfold Apart at h
  rw [X86.Sym.inRange_iff ha] at h1
  rw [X86.Sym.inRange_iff hb]
  omega

/-- Two nonempty ranges that share no byte are apart. -/
theorem apart_of_bytes {a b : BitVec 64} {n k : Nat} (hn0 : 0 < n) (hk0 : 0 < k)
    (h : ∀ p, InRange a n p → ¬InRange b k p) : Apart a n b k := by
  unfold Apart
  refine Classical.byContradiction fun hc => ?_
  have hc1 : b.toNat < a.toNat + n := by omega
  have hc2 : a.toNat < b.toNat + k := by omega
  rcases Nat.le_total a.toNat b.toNat with hab | hab
  · refine h b ?_ ?_
    · unfold InRange
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hab)]
      omega
    · unfold InRange
      simp only [BitVec.sub_self, BitVec.toNat_zero]
      omega
  · refine h a ?_ ?_
    · unfold InRange
      simp only [BitVec.sub_self, BitVec.toNat_zero]
      omega
    · unfold InRange
      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hab)]
      omega

/-- Blocks that pairwise share no byte are apart. -/
theorem apartL_of {l : List (BitVec 64 × Nat)}
    (h : ∀ (i j : Nat) (a b : BitVec 64 × Nat) (q : BitVec 64), i < j → l[i]? = some a → l[j]? = some b →
      InRange a.1 a.2 q → InRange b.1 b.2 q → False) : apartL l := by
  unfold apartL
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij ha hb
  exact apart_of_bytes (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb) fun q h1 h2 =>
    h i j _ _ q hij (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hj) h1 h2

theorem ne0 {a q : BitVec 64} {n : Nat} (h : InRange a n q) : n ≠ 0 := fun h0 => by
  unfold InRange at h
  omega

/-- A byte of a range data memory is data memory. -/
theorem some_of {d : DataMem} {a q : BitVec 64} {n : Nat} (hm : Mapped d a n) (h : InRange a n q) :
    (d.get? q).isSome := by
  obtain ⟨hk, he⟩ := inRange_eq h
  rw [← he]
  exact hm _ hk

variable [AllocModel]

/-- **Two distinct blocks of a `Mem` share no byte.** -/
theorem mb_disj {d : DataMem} {M : BitVec 64} (hI : MemInv d M) {i j : Nat} {a b : BitVec 64 × Nat}
    {q : BitVec 64} (hij : i ≠ j) (ha : (memBlocks d M)[i]? = some a) (hb : (memBlocks d M)[j]? = some b)
    (h1 : InRange a.1 a.2 q) (h2 : InRange b.1 b.2 q) : False := by
  have hp := List.pairwise_iff_getElem.mp hI.apart
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  have a0 := ne0 h1
  have b0 := ne0 h2
  have na := (hI.own _ (List.getElem_mem hi) a0).2
  have nb := (hI.own _ (List.getElem_mem hj) b0).2
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact nin (hp i j hi hj h a0 b0) na nb h1 h2
  · exact nin (hp j i hj hi h b0 a0) nb na h2 h1

omit [AllocModel] in
theorem mb_pg {d : DataMem} {M : BitVec 64} {j : Nat} (hj : j < lenAt d M) :
    (memBlocks d M)[j]? = some (pptr d M j, 1572864) := by
  unfold memBlocks
  rw [List.getElem?_append_left (by simpa using hj)]
  simp [hj]

omit [AllocModel] in
theorem mb_tail (d : DataMem) (M : BitVec 64) (k : Nat) :
    (memBlocks d M)[lenAt d M + k]? = [vblk d M 24, (GPowX.mP d (at' M 24), 24 * GPowX.mN d (at' M 24)),
      vblk d (at' M 56) 8, vblk d (at' M 80) 8, vblk d (at' M 104) 4][k]? := by
  unfold memBlocks
  rw [List.getElem?_append_right (by simp)]
  simp

omit [AllocModel] in
theorem mb_arr (d : DataMem) (M : BitVec 64) : (memBlocks d M)[lenAt d M]? = some (vblk d M 24) := by
  simpa using mb_tail d M 0

omit [AllocModel] in
theorem mb_lk (d : DataMem) (M : BitVec 64) :
    (memBlocks d M)[lenAt d M + 1]? = some (GPowX.mP d (at' M 24), 24 * GPowX.mN d (at' M 24)) := by
  simpa using mb_tail d M 1

omit [AllocModel] in
theorem mb_ch (d : DataMem) (M : BitVec 64) : (memBlocks d M)[lenAt d M + 2]? = some (vblk d (at' M 56) 8) := by
  simpa using mb_tail d M 2

omit [AllocModel] in
theorem mb_ed (d : DataMem) (M : BitVec 64) : (memBlocks d M)[lenAt d M + 3]? = some (vblk d (at' M 80) 8) := by
  simpa using mb_tail d M 3

omit [AllocModel] in
theorem mb_rd (d : DataMem) (M : BitVec 64) : (memBlocks d M)[lenAt d M + 4]? = some (vblk d (at' M 104) 4) := by
  simpa using mb_tail d M 4

/-- A byte of a block of the `Mem` is data memory. -/
theorem blk_some {d : DataMem} {M : BitVec 64} (hI : MemInv d M) {b : BitVec 64 × Nat} (hb : b ∈ memBlocks d M)
    {q : BitVec 64} (hq : InRange b.1 b.2 q) : (d.get? q).isSome :=
  some_of (hI.own b hb (ne0 hq)).1 hq

/-- A byte of a block of the `Mem` is in the `Mem`. -/
theorem inMem_of {d : DataMem} {M : BitVec 64} (hI : MemInv d M) {b : BitVec 64 × Nat} (hb : b ∈ memBlocks d M)
    {i : Nat} (hi : i < b.2) : InMem d M (b.1 + BitVec.ofNat 64 i) :=
  ⟨b, hb, inRange_add (hI.own b hb (by omega)).2 hi⟩

/-- A byte of a block of the `Mem` is outside a range every block avoids. -/
theorem blk_out {d : DataMem} {M : BitVec 64} (hI : MemInv d M) {B : BitVec 64} {n : Nat}
    (hap : ∀ b ∈ memBlocks d M, b.2 ≠ 0 → Apart b.1 b.2 B n) (hN : NoWrap B n) {b : BitVec 64 × Nat}
    (hb : b ∈ memBlocks d M) {q : BitVec 64} (hq : InRange b.1 b.2 q) : ¬InRange B n q :=
  nin (hap b hb (ne0 hq)) (hI.own b hb (ne0 hq)).2 hN hq

/-! ## Bytes of the pages and the array after `Mem::at` -/

omit [AllocModel] in
/-- A byte of an old page. -/
def InPg (d : DataMem) (M q : BitVec 64) : Prop := ∃ j < lenAt d M, InRange (pptr d M j) 1572864 q

omit [AllocModel] in
/-- An old page's byte, the old array's, or not data memory. -/
def PA (d : DataMem) (M q : BitVec 64) : Prop := InPg d M q ∨ InArr d M q ∨ d.get? q = none

/-- A byte of a page after `Mem::at`. -/
theorem pa_pg {d D : DataMem} {M : BitVec 64} (hg : Grown d D M) {j i : Nat} (hj : j < lenAt D M)
    (hi : i < 1572864) : PA d M (pptr D M j + BitVec.ofNat 64 i) := by
  by_cases hl : j < lenAt d M
  · have h := inRange_add (hg.pages.own j hj).2.2.2.1 hi
    rw [hg.ptr j hl] at h ⊢
    exact .inl ⟨j, hl, h⟩
  · by_cases ha : InArr d M (pptr D M j + BitVec.ofNat 64 i)
    · exact .inr (.inl ha)
    · exact .inr (.inr (hg.fresh j (by omega) hj i hi ha))

/-- A byte of the array after `Mem::at`. -/
theorem pa_arr {d D : DataMem} {M : BitVec 64} (hg : Grown d D M) {i : Nat} (hi : i < blkAt D M 24) :
    PA d M (ptrAt D M + BitVec.ofNat 64 i) := by
  by_cases ha : InArr d M (ptrAt D M + BitVec.ofNat 64 i)
  · exact .inr (.inl ha)
  · exact .inr (.inr (hg.arr i hi ha))

theorem pa_of_pg {d D : DataMem} {M : BitVec 64} (hg : Grown d D M) {q : BitVec 64} (h : InPg D M q) : PA d M q := by
  obtain ⟨j, hj, hin⟩ := h
  obtain ⟨hk, he⟩ := inRange_eq hin
  rw [← he]
  exact pa_pg hg hj hk

theorem pa_of_arr {d D : DataMem} {M : BitVec 64} (hg : Grown d D M) {q : BitVec 64} (h : InArr D M q) :
    PA d M q := by
  obtain ⟨hk, he⟩ := inRange_eq h
  rw [← he]
  exact pa_arr hg hk

/-- **Such a byte is in no other block** of the old `Mem`. -/
theorem pa_not {d : DataMem} {M : BitVec 64} (hI : MemInv d M) {q : BitVec 64} (hpa : PA d M q) {k : Nat}
    (hk : 1 ≤ k) {b : BitVec 64 × Nat} (hb : (memBlocks d M)[lenAt d M + k]? = some b) (hq : InRange b.1 b.2 q) :
    False := by
  rcases hpa with ⟨j, hj, hin⟩ | ha | hn
  · exact mb_disj hI (by omega) (mb_pg hj) hb hin hq
  · exact mb_disj hI (i := lenAt d M) (by omega) (mb_arr d M) hb ha hq
  · have := blk_some hI (List.mem_of_getElem? hb) hq
    rw [hn] at this
    exact absurd this (by decide)

/-- **Such a byte is outside a range** data memory that every block avoids. -/
theorem pa_out {d : DataMem} {M : BitVec 64} (hI : MemInv d M) {B : BitVec 64} {n : Nat}
    (hap : ∀ b ∈ memBlocks d M, b.2 ≠ 0 → Apart b.1 b.2 B n) (hM : Mapped d B n) (hN : NoWrap B n) {q : BitVec 64}
    (hpa : PA d M q) : ¬InRange B n q := by
  rcases hpa with ⟨j, hj, hin⟩ | ha | hn
  · exact blk_out hI hap hN (List.mem_of_getElem? (mb_pg hj)) hin
  · exact blk_out hI hap hN (List.mem_of_getElem? (mb_arr d M)) ha
  · intro h
    have := some_of hM h
    rw [hn] at this
    exact absurd this (by decide)

/-! ## The cell -/

/-- Bytes of a page are a byte of a page. -/
theorem inPg_of {D : DataMem} {M q : BitVec 64} (hP : PagesAt D M) {j o k : Nat} (hj : j < lenAt D M)
    (hk : o + k ≤ 1572864) (hq : InRange (pptr D M j + BitVec.ofNat 64 o) k q) : InPg D M q := by
  have hn := (hP.own j hj).2.2.2.1
  unfold NoWrap at hn
  rw [inRange_add_iff (by omega)] at hq
  exact ⟨j, hj, by rw [X86.Sym.inRange_iff hn]; omega⟩

omit [AllocModel] in
theorem cell_add (D : DataMem) (M : BitVec 64) (c o : Nat) :
    cellAddr D M c + BitVec.ofNat 64 o = pptr D M (c / 65536) + BitVec.ofNat 64 (24 * (c % 65536) + o) := by
  unfold cellAddr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The cell's bytes from `o` are in its page. -/
theorem cell_pg {D : DataMem} {M q : BitVec 64} (hP : PagesAt D M) {c o k : Nat} (hlt : c / 65536 < lenAt D M)
    (hk : o + k ≤ 24) (hq : InRange (cellAddr D M c + BitVec.ofNat 64 o) k q) : InPg D M q := by
  rw [cell_add] at hq
  exact inPg_of hP hlt (by omega) hq

omit [AllocModel] in
/-- A one-byte word not zero is data memory. -/
theorem some_of_wordN1 {d : DataMem} {a : BitVec 64} (h : wordN d a 1 ≠ 0) : (d.get? a).isSome := by
  rcases hq : d.get? a with _ | x
  · exfalso
    apply h
    have e : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
    have hq' : d[a]? = none := hq
    unfold wordN Mem.loadInt Mem.loadBytes
    simp [e, hq']
  · rfl

omit [AllocModel] in
/-- **A cell of zero bytes** is `Cell::UNWRITTEN`. -/
theorem cellOf_zero {d : DataMem} {a : BitVec 64} (h : ∀ i < 24, d.get? (a + BitVec.ofNat 64 i) = some 0) :
    cellOf d a = CellW.unw := by
  have s : ∀ o i, o + i < 24 → d.get? (at' a o + BitVec.ofNat 64 i) = some ((fun _ => (0 : UInt8)) i) :=
    fun o i hi => by
      unfold at'
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h _ hi
  have e0 : word d a = 0 := by
    unfold word
    rw [loadInt_of_get? d a 8 (fun _ => (0 : UInt8)) fun i hi => h i (by omega)]
    rfl
  have e8 : word d (at' a 8) = 0 := by
    unfold word
    rw [loadInt_of_get? _ _ 8 _ fun i hi => s 8 i (by omega)]
    rfl
  have e16 : wordN d (at' a 16) 4 = 0 := by
    unfold wordN
    rw [loadInt_of_get? _ _ 4 _ fun i hi => s 16 i (by omega)]
    rfl
  have e20 : wordN d (at' a 20) 1 = 0 := by
    unfold wordN
    rw [loadInt_of_get? _ _ 1 _ fun i hi => s 20 i (by omega)]
    rfl
  unfold cellOf u32 CellW.unw
  rw [e0, e8, e16, e20]
  rfl

end

end X86.Pilot.ExecScalarsRead
