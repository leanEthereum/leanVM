module

public import X86.Pilot.ExecScalarsReadDec

/-!
# `cpu::execute::execute_scalars`: `Mem::read`'s effect, the structures after

After the call: the pages as `at` left them (`pages`: `PagesAt` of `d` through `PostX`'s frame, the pages and the
array still live by `LiveD`, the cell's state byte data memory as it reads 2); the links, `chains` and `edges` as at the
entry (`links`, `vec_m'`, their blocks still live: `live_blk`); the unwritten reads a vector (`unread`).
-/

namespace X86.Pilot.ExecScalarsRead

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.ExecPages X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ExecScalarsModel X86.Pilot.ExecScalarsDec X86.Pilot.ExecScalarsCuts X86.Pilot.ExecScalarsMemCall
open X86.Pilot.ExecScalarsMemSpec X86.Pilot.ExecScalarsCongr

@[expose] public section

variable [AllocModel] {m m' : MachineData} {d d0 : DataMem}

namespace Cx

variable (hc : Cx m m' d d0)
include hc

/-- The pages' bytes are data memory after. -/
theorem page_some {j i : Nat} (hj : j < lenAt d (reg m .rdi)) (hi : i < 1572864) :
    (m'.dmem.get? (pptr d (reg m .rdi) j + BitVec.ofNat 64 i)).isSome := by
  by_cases hne : j = (reg m .rsi).toNat / 65536 ∧ i = 24 * ((reg m .rsi).toNat % 65536) + 20
  · obtain ⟨rfl, rfl⟩ := hne
    have st2 := hc.x.st2
    unfold ReadOwn.cellOf ReadOwn.MOf at st2
    rw [hc.c_eq, cell_add] at st2
    exact some_of_wordN1 (by rw [st2]; decide)
  · rw [hc.page_d hj hi hne]
    exact (hc.gr.pages.own j hj).2.2.1 i hi

/-- **The pages after.** -/
theorem pages : PagesAt m'.dmem (reg m .rdi) := by
  have hP := hc.gr.pages
  have hI := hc.inv
  have e1 := hc.cap_m'
  have e2 := hc.ptr_m'
  have e3 := hc.len_m'
  refine ⟨⟨by rw [e3, e1]; exact hP.vec.le, by rw [e1]; exact hP.vec.capOk, fun h0 => ?_⟩, by rw [e1]; exact hP.cap,
    by rw [e3]; exact hP.len, fun j hj => ?_, fun j hj => ?_, fun i j hi hj hne => ?_, fun h0 => ?_⟩
  · rw [e1] at h0 ⊢
    rw [e2]
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hP.vec.own h0
    refine ⟨o1, hc.x.ext.live _ _ (by omega) o2 o3 fun i hi h => ?_, fun i hi => ?_, o4, o5, o6⟩
    · exact pa_not hI (pa_arr hc.gr (by rw [blk_eq h0]; exact hi)) (k := 4) (by decide) (mb_rd _ _) h
    · rw [hc.arr_d (by rw [blk_eq h0]; exact hi)]
      exact o3 i hi
  · rw [e3] at hj
    rw [e2]
    have hle := hP.vec.le
    have hc0 : capAt d (reg m .rdi) ≠ 0 := by omega
    have hw : ∀ o, o + 8 ≤ 24 * lenAt d (reg m .rdi) → word m'.dmem (ptrAt d (reg m .rdi) + BitVec.ofNat 64 o) =
        word d (ptrAt d (reg m .rdi) + BitVec.ofNat 64 o) := fun o ho => word_congr fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hc.arr_d (by rw [blk_eq hc0]; omega)
    rw [hw _ (by omega), hw _ (by omega)]
    exact hP.desc j hj
  · rw [e3] at hj
    rw [hc.pptr_m' hj, e2, e1]
    obtain ⟨o1, o2, o3, o4, o5, o6, o7⟩ := hP.own j hj
    refine ⟨o1, hc.x.ext.live _ _ (by decide) o2 o3 fun i hi h => ?_, fun i hi => hc.page_some hj hi, o4, o5, o6, o7⟩
    exact pa_not hI (pa_pg hc.gr hj hi) (k := 4) (by decide) (mb_rd _ _) h
  · rw [e3] at hi hj
    rw [hc.pptr_m' hi, hc.pptr_m' hj]
    exact hP.pp i j hi hj hne
  · rw [e1] at h0 ⊢
    rw [e2]
    exact hP.am h0

/-- **A block of the links, `chains` or `edges` still live.** -/
theorem live_blk {k : Nat} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) {b : BitVec 64 × Nat}
    (hb : (memBlocks m.dmem (reg m .rdi))[lenAt m.dmem (reg m .rdi) + k]? = some b) (hl : live m.dmem b.1 = some b.2)
    (h0 : b.2 ≠ 0) : live m'.dmem b.1 = some b.2 := by
  have hI := hc.inv
  obtain ⟨hM, hN⟩ := hI.own b (List.mem_of_getElem? hb) h0
  have hin : ∀ i < b.2, InRange b.1 b.2 (b.1 + BitVec.ofNat 64 i) := fun i hi => inRange_add hN hi
  refine hc.x.ext.live _ _ (Nat.pos_of_ne_zero h0) (hc.gr.live _ _ (Nat.pos_of_ne_zero h0) hl hM fun i hi h => ?_)
    (fun i hi => hc.blk_d hk1 hb (hin i hi)) fun i hi h => ?_
  · exact mb_disj hI (i := lenAt _ _) (by omega) (mb_arr _ _) hb h (hin i hi)
  · exact mb_disj hI (i := lenAt _ _ + 4) (by omega) (mb_rd _ _) hb h (hin i hi)

/-- **The links after.** -/
theorem links : GPowX.MapOk m'.dmem (at' (reg m .rdi) 24) := by
  have hk := hc.inv.links
  refine (GPowX.MapOk.keep hk (X := fun q => m'.dmem.get? q ≠ m.dmem.get? q) (fun p hp => Decidable.of_not_not hp)
    (fun q hq => ⟨fun h => hq ?_, fun hn h => hq ?_⟩) fun hn => ?_).1
  · obtain ⟨hk', he⟩ := inRange_eq h
    rw [← he]
    exact hc.hdr_agree (o := 24) (n := 32) (by decide) (.inl (by decide)) _ hk'
  · exact hc.blk_m (k := 1) (by decide) (by decide) (mb_lk _ _) h
  · have t5 := (hk.tbl hn).2.2.2.2.1
    exact (hc.live_blk (k := 1) (by decide) (by decide) (mb_lk _ _) t5 (by omega)).trans t5.symm

/-- **`chains` and `edges` after.** -/
theorem vec_m' {o e k : Nat} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) (h24 : 24 ≤ o) (ho : o + 24 ≤ 104) (he : 0 < e)
    (hv : VecAt m.dmem (at' (reg m .rdi) o) e)
    (hb : (memBlocks m.dmem (reg m .rdi))[lenAt m.dmem (reg m .rdi) + k]? = some (vblk m.dmem (at' (reg m .rdi) o) e)) :
    VecAt m'.dmem (at' (reg m .rdi) o) e := by
  have hw : word m'.dmem (at' (reg m .rdi) o) = word m.dmem (at' (reg m .rdi) o) :=
    Agree.wd (hc.hdr_agree h24 (.inl ho)) (by decide)
  have hcap : capAt m'.dmem (at' (reg m .rdi) o) = capAt m.dmem (at' (reg m .rdi) o) := by
    unfold capAt
    rw [hw]
  have hp := hc.ptr_o h24 ho
  refine ⟨by rw [hc.len_o h24 ho, hcap]; exact hv.le, by rw [hcap]; exact hv.capOk, fun h0 => ?_⟩
  rw [hcap] at h0 ⊢
  rw [hp]
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hv.own h0
  have hblk : (vblk m.dmem (at' (reg m .rdi) o) e).2 = capAt m.dmem (at' (reg m .rdi) o) * e := by
    show blkAt _ _ _ = _
    unfold blkAt
    simp only [h0, ↓reduceIte]
  have h0' : (vblk m.dmem (at' (reg m .rdi) o) e).2 ≠ 0 := by
    rw [hblk]
    exact Nat.mul_ne_zero h0 (by omega)
  have hl := hc.live_blk hk1 hk3 hb (by rw [hblk]; exact o2) h0'
  rw [hblk] at hl
  refine ⟨o1, hl, fun i hi => ?_, o4, o5, o6⟩
  have hin : InRange (vblk m.dmem (at' (reg m .rdi) o) e).1 (vblk m.dmem (at' (reg m .rdi) o) e).2
      (ptrAt m.dmem (at' (reg m .rdi) o) + BitVec.ofNat 64 i) := by
    rw [hblk]
    exact inRange_add o4 hi
  rw [hc.blk_m hk1 hk3 hb hin]
  exact o3 i hi

/-- **The unwritten reads after**: as at the entry, or pushed. -/
theorem unread : VecAt m'.dmem (at' (reg m .rdi) 104) 4 := by
  by_cases hw : wordN d (ReadOwn.cellOf m d + BitVec.ofNat 64 20) 1 = BitVec.ofNat 64 2
  · rw [hc.x.wr hw]
    have hv := hc.inv.unread
    have hA : Agree m.dmem d (at' (reg m .rdi) 104) 24 := fun i hi => hc.x.rd.hd i hi
    have hw0 : word d (at' (reg m .rdi) 104) = word m.dmem (at' (reg m .rdi) 104) := Agree.wd hA (by decide)
    have hcap : capAt d (at' (reg m .rdi) 104) = capAt m.dmem (at' (reg m .rdi) 104) := by
      unfold capAt
      rw [hw0]
    have hp : ptrAt d (at' (reg m .rdi) 104) = ptrAt m.dmem (at' (reg m .rdi) 104) := Agree.atR hA (o := 8) (by decide)
    have hl : lenAt d (at' (reg m .rdi) 104) = lenAt m.dmem (at' (reg m .rdi) 104) := by
      unfold lenAt
      rw [Agree.atR hA (o := 16) (by decide)]
    refine ⟨by rw [hl, hcap]; exact hv.le, by rw [hcap]; exact hv.capOk, fun h0 => ?_⟩
    rw [hcap] at h0 ⊢
    rw [hp]
    obtain ⟨o1, o2, o3, o4, o5, o6⟩ := hv.own h0
    have hblk : blkAt m.dmem (at' (reg m .rdi) 104) 4 = capAt m.dmem (at' (reg m .rdi) 104) * 4 := by
      unfold blkAt
      simp only [h0, ↓reduceIte]
    refine ⟨o1, hc.gr.live _ _ (by omega) o2 o3 fun i hi h => ?_, fun i hi => ?_, o4, o5, o6⟩
    · refine mb_disj hc.inv (i := lenAt _ _) (j := lenAt _ _ + 4) (by omega) (mb_arr _ _) (mb_rd _ _) h ?_
      show InRange _ (blkAt _ _ _) _
      rw [hblk]
      exact inRange_add o4 hi
    · have e := hc.x.rd.el i (by show i < blkAt m.dmem (at' (reg m .rdi) 104) 4; rw [hblk]; exact hi)
      show (d.get? (ptrAt m.dmem (ReadOwn.RV m) + BitVec.ofNat 64 i)).isSome
      rw [e]
      exact o3 i hi
  · exact (hc.x.nw hw).1

end Cx

end

end X86.Pilot.ExecScalarsRead
