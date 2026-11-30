module

public import X86.Pilot.ExecScalarsReadInv

/-!
# `cpu::execute::execute_scalars`: `Mem::read`'s effect, the invariant after

The `Mem`'s blocks after (`mb_eq`): `d`'s pages and array, the entry's links' table, `chains` and `edges`, the reads'
block after. They are apart (`apart`): a byte of a page or of the array was an old page's, the old array's or not data
memory (`PA`), so in no other old block; the reads' block after is the old one or bytes not data memory in `d`.
`memInv`: `MemInv` after.
-/

namespace X86.Pilot.ExecScalarsRead

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemCall
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCongr

@[expose] public section

variable {m m' : MachineData} {d d0 : DataMem}

/-- The `Mem`'s blocks after. -/
def mbs (m m' : MachineData) (d : DataMem) : List (BitVec 64 × Nat) :=
  (List.range (lenAt d (reg m .rdi))).map (fun j => (pptr d (reg m .rdi) j, 1572864)) ++
    [vblk d (reg m .rdi) 24, (GPowX.mP m.dmem (at' (reg m .rdi) 24), 24 * GPowX.mN m.dmem (at' (reg m .rdi) 24)),
      vblk m.dmem (at' (reg m .rdi) 56) 8, vblk m.dmem (at' (reg m .rdi) 80) 8, vblk m'.dmem (at' (reg m .rdi) 104) 4]

theorem mbs_pg {i : Nat} (hi : i < lenAt d (reg m .rdi)) :
    (mbs m m' d)[i]? = some (pptr d (reg m .rdi) i, 1572864) := by
  unfold mbs
  rw [List.getElem?_append_left (by simpa using hi)]
  simp [hi]

theorem mbs_tail (k : Nat) : (mbs m m' d)[lenAt d (reg m .rdi) + k]? =
    [vblk d (reg m .rdi) 24, (GPowX.mP m.dmem (at' (reg m .rdi) 24), 24 * GPowX.mN m.dmem (at' (reg m .rdi) 24)),
      vblk m.dmem (at' (reg m .rdi) 56) 8, vblk m.dmem (at' (reg m .rdi) 80) 8,
      vblk m'.dmem (at' (reg m .rdi) 104) 4][k]? := by
  unfold mbs
  rw [List.getElem?_append_right (by simp)]
  simp

theorem mbs0 : (mbs m m' d)[lenAt d (reg m .rdi) + 0]? = some (vblk d (reg m .rdi) 24) := by rw [mbs_tail]; rfl
theorem mbs1 : (mbs m m' d)[lenAt d (reg m .rdi) + 1]? =
    some (GPowX.mP m.dmem (at' (reg m .rdi) 24), 24 * GPowX.mN m.dmem (at' (reg m .rdi) 24)) := by rw [mbs_tail]; rfl
theorem mbs2 : (mbs m m' d)[lenAt d (reg m .rdi) + 2]? = some (vblk m.dmem (at' (reg m .rdi) 56) 8) := by
  rw [mbs_tail]; rfl
theorem mbs3 : (mbs m m' d)[lenAt d (reg m .rdi) + 3]? = some (vblk m.dmem (at' (reg m .rdi) 80) 8) := by
  rw [mbs_tail]; rfl
theorem mbs4 : (mbs m m' d)[lenAt d (reg m .rdi) + 4]? = some (vblk m'.dmem (at' (reg m .rdi) 104) 4) := by
  rw [mbs_tail]; rfl
theorem mbs_none {k : Nat} (hk : 4 < k) : (mbs m m' d)[lenAt d (reg m .rdi) + k]? = none := by
  rw [mbs_tail]
  simp
  omega

variable [AllocModel]

/-- A vector's block: data memory, not wrapping, apart from the registry. -/
theorem vblk_own {D : DataMem} {v : BitVec 64} {e : Nat} (hv : VecAt D v e) (h0 : (vblk D v e).2 ≠ 0) :
    Mapped D (vblk D v e).1 (vblk D v e).2 ∧ NoWrap (vblk D v e).1 (vblk D v e).2 ∧
      Apart (vblk D v e).1 (vblk D v e).2 base size := by
  have hc0 : capAt D v ≠ 0 := fun h => h0 (by show blkAt D v e = 0; unfold blkAt; simp [h])
  obtain ⟨-, -, o3, o4, o5, -⟩ := hv.own hc0
  have e : (vblk D v e).2 = capAt D v * e := by
    show blkAt _ _ _ = _
    unfold blkAt
    simp only [hc0, ↓reduceIte]
  rw [e]
  exact ⟨o3, o4, o5⟩

namespace Cx

variable (hc : Cx m m' d d0)
include hc

theorem mb_eq : memBlocks m'.dmem (reg m .rdi) = mbs m m' d := by
  unfold memBlocks mbs
  rw [hc.len_m']
  have hA := hc.hdr_agree (o := 24) (n := 32) (by decide) (.inl (by decide))
  have hP : GPowX.mP m'.dmem (at' (reg m .rdi) 24) = GPowX.mP m.dmem (at' (reg m .rdi) 24) :=
    Agree.atR hA (o := 8) (by decide)
  have hN : GPowX.mN m'.dmem (at' (reg m .rdi) 24) = GPowX.mN m.dmem (at' (reg m .rdi) 24) := by
    unfold GPowX.mN
    rw [Agree.atR hA (o := 16) (by decide)]
  have v : ∀ o, 24 ≤ o → o + 24 ≤ 104 → vblk m'.dmem (at' (reg m .rdi) o) 8 = vblk m.dmem (at' (reg m .rdi) o) 8 :=
    fun o h1 h2 => by
      unfold vblk blkAt capAt
      rw [hc.ptr_o h1 h2, Agree.wd (hc.hdr_agree h1 (.inl h2)) (by decide)]
  have v0 : vblk m'.dmem (reg m .rdi) 24 = vblk d (reg m .rdi) 24 := by
    unfold vblk
    rw [hc.ptr_m', hc.blk_m']
  rw [hP, hN, v 56 (by decide) (by decide), v 80 (by decide) (by decide), v0]
  congr 1
  exact List.map_congr_left fun j hj => by rw [hc.pptr_m' (List.mem_range.mp hj)]

/-- A byte of a page or the array after, of the reads' block after: not both. -/
theorem xR {q : BitVec 64} (hpa : PA m.dmem (reg m .rdi) q) (hs : (d.get? q).isSome)
    (hR : ReadOwn.InRd m'.dmem (ReadOwn.RV m) q) : False := by
  rcases hc.rd' hR with h | h
  · exact pa_not hc.inv hpa (k := 4) (by decide) (mb_rd _ _) h
  · rw [h] at hs
    exact absurd hs (by decide)

/-- A byte of the links' table, `chains` or `edges`, of the reads' block after: not both. -/
theorem lR {k : Nat} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) {b : BitVec 64 × Nat}
    (hb : (memBlocks m.dmem (reg m .rdi))[lenAt m.dmem (reg m .rdi) + k]? = some b) {q : BitVec 64}
    (hq : InRange b.1 b.2 q) (hR : ReadOwn.InRd m'.dmem (ReadOwn.RV m) q) : False := by
  rcases hc.rd' hR with h | h
  · exact mb_disj hc.inv (j := lenAt _ _ + 4) (by omega) hb (mb_rd _ _) hq h
  · have := hc.blk_d hk1 hb hq
    rw [h] at this
    exact absurd this (by decide)

theorem fA {q : BitVec 64} (h : InArr d (reg m .rdi) q) : PA m.dmem (reg m .rdi) q ∧ (d.get? q).isSome := by
  have hc0 : capAt d (reg m .rdi) ≠ 0 := fun h0 => by
    have := ne0 h
    unfold blkAt at this
    simp [h0] at this
  refine ⟨pa_of_arr hc.gr h, some_of (hc.gr.pages.vec.own hc0).2.2.1 ?_⟩
  unfold InArr at h
  rwa [blk_eq hc0] at h

/-- **The blocks after are apart.** -/
theorem apart : apartL (mbs m m' d) := by
  have hP := hc.gr.pages
  have hI := hc.inv
  refine apartL_of fun i j a b q hij ha hb h1 h2 => ?_
  rcases Nat.lt_or_ge i (lenAt d (reg m .rdi)) with hi | hi
  · rw [mbs_pg hi] at ha
    cases ha
    have hpa := pa_of_pg hc.gr ⟨i, hi, h1⟩
    have hs := some_of (hP.own i hi).2.2.1 h1
    rcases Nat.lt_or_ge j (lenAt d (reg m .rdi)) with hj | hj
    · rw [mbs_pg hj] at hb
      cases hb
      exact nin (hP.pp i j hi hj (by omega)) (hP.own i hi).2.2.2.1 (hP.own j hj).2.2.2.1 h1 h2
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ 4 < k) with rfl | rfl | rfl | rfl | rfl | hk
      · rw [mbs0] at hb
        cases hb
        have hc0 : capAt d (reg m .rdi) ≠ 0 := fun h0 => by
          have := ne0 h2
          unfold vblk blkAt at this
          simp [h0] at this
        obtain ⟨-, -, -, o4, -, -, o7⟩ := hP.own i hi
        have h2' := h2
        unfold vblk at h2'
        rw [blk_eq hc0] at h2'
        exact nin o7 o4 (hP.vec.own hc0).2.2.2.1 h1 h2'
      · rw [mbs1] at hb
        cases hb
        exact pa_not hI hpa (k := 1) (by decide) (mb_lk _ _) h2
      · rw [mbs2] at hb
        cases hb
        exact pa_not hI hpa (k := 2) (by decide) (mb_ch _ _) h2
      · rw [mbs3] at hb
        cases hb
        exact pa_not hI hpa (k := 3) (by decide) (mb_ed _ _) h2
      · rw [mbs4] at hb
        cases hb
        exact hc.xR hpa hs h2
      · rw [mbs_none hk] at hb
        cases hb
  · obtain ⟨k1, rfl⟩ := Nat.exists_eq_add_of_le hi
    obtain ⟨k2, rfl⟩ := Nat.exists_eq_add_of_le (show lenAt d (reg m .rdi) ≤ j by omega)
    have hk : k1 < k2 := by omega
    have hk2 : k2 ≤ 4 := Nat.le_of_not_lt fun h5 => by
      rw [mbs_none h5] at hb
      cases hb
    rcases (by omega : k1 = 0 ∨ k1 = 1 ∨ k1 = 2 ∨ k1 = 3) with rfl | rfl | rfl | rfl <;>
    rcases (by omega : k2 = 1 ∨ k2 = 2 ∨ k2 = 3 ∨ k2 = 4) with rfl | rfl | rfl | rfl <;>
    first
      | (exfalso; omega)
      | skip
    · rw [mbs0] at ha
      rw [mbs1] at hb
      cases ha
      cases hb
      exact pa_not hI (hc.fA h1).1 (k := 1) (by decide) (mb_lk _ _) h2
    · rw [mbs0] at ha
      rw [mbs2] at hb
      cases ha
      cases hb
      exact pa_not hI (hc.fA h1).1 (k := 2) (by decide) (mb_ch _ _) h2
    · rw [mbs0] at ha
      rw [mbs3] at hb
      cases ha
      cases hb
      exact pa_not hI (hc.fA h1).1 (k := 3) (by decide) (mb_ed _ _) h2
    · rw [mbs0] at ha
      rw [mbs4] at hb
      cases ha
      cases hb
      exact hc.xR (hc.fA h1).1 (hc.fA h1).2 h2
    · rw [mbs1] at ha
      rw [mbs2] at hb
      cases ha
      cases hb
      exact mb_disj hI (i := lenAt _ _ + 1) (j := lenAt _ _ + 2) (by omega) (mb_lk _ _) (mb_ch _ _) h1 h2
    · rw [mbs1] at ha
      rw [mbs3] at hb
      cases ha
      cases hb
      exact mb_disj hI (i := lenAt _ _ + 1) (j := lenAt _ _ + 3) (by omega) (mb_lk _ _) (mb_ed _ _) h1 h2
    · rw [mbs1] at ha
      rw [mbs4] at hb
      cases ha
      cases hb
      exact hc.lR (k := 1) (by decide) (by decide) (mb_lk _ _) h1 h2
    · rw [mbs2] at ha
      rw [mbs3] at hb
      cases ha
      cases hb
      exact mb_disj hI (i := lenAt _ _ + 2) (j := lenAt _ _ + 3) (by omega) (mb_ch _ _) (mb_ed _ _) h1 h2
    · rw [mbs2] at ha
      rw [mbs4] at hb
      cases ha
      cases hb
      exact hc.lR (k := 2) (by decide) (by decide) (mb_ch _ _) h1 h2
    · rw [mbs3] at ha
      rw [mbs4] at hb
      cases ha
      cases hb
      exact hc.lR (k := 3) (by decide) (by decide) (mb_ed _ _) h1 h2

/-- A block of the links, `chains` or `edges`: data memory after, not wrapping. -/
theorem blk_own {k : Nat} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) {b : BitVec 64 × Nat}
    (hb : (memBlocks m.dmem (reg m .rdi))[lenAt m.dmem (reg m .rdi) + k]? = some b) (h0 : b.2 ≠ 0) :
    Mapped m'.dmem b.1 b.2 ∧ NoWrap b.1 b.2 := by
  obtain ⟨hM, hN⟩ := hc.inv.own b (List.mem_of_getElem? hb) h0
  exact ⟨fun i hi => by rw [hc.blk_m hk1 hk3 hb (inRange_add hN hi)]; exact hM i hi, hN⟩

/-- The array after: data memory after, not wrapping, apart from the registry. -/
theorem arr_own (h0 : (vblk d (reg m .rdi) 24).2 ≠ 0) :
    Mapped m'.dmem (vblk d (reg m .rdi) 24).1 (vblk d (reg m .rdi) 24).2 ∧
      NoWrap (vblk d (reg m .rdi) 24).1 (vblk d (reg m .rdi) 24).2 ∧
      Apart (vblk d (reg m .rdi) 24).1 (vblk d (reg m .rdi) 24).2 base size := by
  obtain ⟨o3, o4, o5⟩ := vblk_own hc.gr.pages.vec h0
  refine ⟨fun i hi => ?_, o4, o5⟩
  show (m'.dmem.get? (ptrAt d (reg m .rdi) + BitVec.ofNat 64 i)).isSome
  rw [hc.arr_d hi]
  exact o3 i hi

/-- **The blocks after**: data memory, not wrapping, apart from the registry. -/
theorem own : ∀ b ∈ mbs m m' d, b.2 ≠ 0 → (Mapped m'.dmem b.1 b.2 ∧ NoWrap b.1 b.2) ∧ Apart b.1 b.2 base size := by
  have hP := hc.gr.pages
  intro b hb h0
  unfold mbs at hb
  rcases List.mem_append.mp hb with hb | hb
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
    have hj' := List.mem_range.mp hj
    exact ⟨⟨fun i hi => hc.page_some hj' hi, (hP.own _ hj').2.2.2.1⟩, (hP.own _ hj').2.2.2.2.1⟩
  · simp only [List.mem_cons] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | hb
    · obtain ⟨o3, o4, o5⟩ := hc.arr_own h0
      exact ⟨⟨o3, o4⟩, o5⟩
    · exact ⟨hc.blk_own (k := 1) (by decide) (by decide) (mb_lk _ _) h0,
        hc.inv.gh _ (List.mem_of_getElem? (mb_lk _ _)) h0⟩
    · exact ⟨hc.blk_own (k := 2) (by decide) (by decide) (mb_ch _ _) h0,
        hc.inv.gh _ (List.mem_of_getElem? (mb_ch _ _)) h0⟩
    · exact ⟨hc.blk_own (k := 3) (by decide) (by decide) (mb_ed _ _) h0,
        hc.inv.gh _ (List.mem_of_getElem? (mb_ed _ _)) h0⟩
    · obtain ⟨o3, o4, o5⟩ := vblk_own hc.unread h0
      exact ⟨⟨o3, o4⟩, o5⟩
    · cases hb

/-- **The `Mem`'s invariant after.** -/
theorem memInv : MemInv m'.dmem (reg m .rdi) := by
  have e := hc.mb_eq
  have hA := hc.hdr_agree (o := 24) (n := 32) (by decide) (.inl (by decide))
  have hN : GPowX.mN m'.dmem (at' (reg m .rdi) 24) = GPowX.mN m.dmem (at' (reg m .rdi) 24) := by
    unfold GPowX.mN
    rw [Agree.atR hA (o := 16) (by decide)]
  have hL : GPowX.mL m'.dmem (at' (reg m .rdi) 24) = GPowX.mL m.dmem (at' (reg m .rdi) 24) := by
    unfold GPowX.mL
    rw [Agree.atR hA (o := 24) (by decide)]
  refine ⟨hc.pages, ?_, hc.links,
    hc.vec_m' (k := 2) (by decide) (by decide) (by decide) (by decide) (by decide) hc.inv.chains (mb_ch _ _),
    hc.vec_m' (k := 3) (by decide) (by decide) (by decide) (by decide) (by decide) hc.inv.edges (mb_ed _ _),
    hc.unread, by rw [e]; exact hc.apart, by rw [e]; exact fun b hb h0 => (hc.own b hb h0).1, ?_,
    by rw [e]; exact fun b hb h0 => (hc.own b hb h0).2⟩
  · unfold UsedOk
    rw [hc.used_m', hc.len_m']
    exact hc.x.af.uok
  · rw [hN, hL]
    exact hc.inv.half

end Cx

end

end X86.Pilot.ExecScalarsRead
