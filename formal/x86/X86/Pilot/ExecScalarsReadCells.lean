module

public import X86.Pilot.ExecScalarsReadKeep

/-!
# `cpu::execute::execute_scalars`: `Mem::read`'s effect, the pages and the cells

From `at`'s memory `d`: the pages' bytes but the cell's state byte (`page_d`), the array (`arr_d`), so the header's
pages fields and `used` (`wd_d`), the pages' pointers (`pptr_m'`). The cells: another cell as in `d` (`cell_ne`), the
cell `Written` with its word and count (`cell_c`); `d`'s cells the entry's (`cell_dm`: old pages kept, new ones
zero). `cell_m'`: the model's cells after.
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

/-- **The pages' bytes in `d`**, the cell's state byte aside. -/
theorem page_d {j i : Nat} (hj : j < lenAt d (reg m .rdi)) (hi : i < 1572864)
    (hne : ¬(j = (reg m .rsi).toNat / 65536 ∧ i = 24 * ((reg m .rsi).toNat % 65536) + 20)) :
    m'.dmem.get? (pptr d (reg m .rdi) j + BitVec.ofNat 64 i) = d.get? (pptr d (reg m .rdi) j + BitVec.ofNat 64 i) := by
  have hI := hc.inv
  have hP := hc.gr.pages
  obtain ⟨-, -, hmap, hnw, hg, hM, -⟩ := hP.own j hj
  have hin := inRange_add hnw hi
  have hpa := pa_pg hc.gr hj hi
  refine hc.extK (hmap i hi) (fun h => ?_) (fun h => ?_) (fun h => ?_) (nin hg hnw base_nw hin)
    (pa_out hI hc.bW hc.stkM hc.stkN hpa)
  · unfold ReadOwn.cellOf ReadOwn.MOf at h
    rw [hc.c_eq, cell_add] at h
    have hj' := hc.lt
    obtain ⟨-, -, -, hnw', -, -, -⟩ := hP.own _ hj'
    have w := hnw
    have w' := hnw'
    unfold NoWrap at w w'
    rw [inRange_add_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
    by_cases hjj : j = (reg m .rsi).toNat / 65536
    · subst hjj
      omega
    · have hap := hP.pp j _ hj hj' hjj
      unfold Apart at hap
      omega
  · exact nin hM hnw hc.pre.1.hNw hin (h.widen (by decide) hc.pre.1.hNw (by decide))
  · exact pa_not hI hpa (k := 4) (by decide) (mb_rd _ _) h

/-- **The array's bytes in `d`.** -/
theorem arr_d {i : Nat} (hi : i < blkAt d (reg m .rdi) 24) :
    m'.dmem.get? (ptrAt d (reg m .rdi) + BitVec.ofNat 64 i) = d.get? (ptrAt d (reg m .rdi) + BitVec.ofNat 64 i) := by
  have hI := hc.inv
  have hP := hc.gr.pages
  have hpa := pa_arr hc.gr hi
  have hc0 : capAt d (reg m .rdi) ≠ 0 := by
    intro h0
    unfold blkAt at hi
    simp [h0] at hi
  rw [blk_eq hc0] at hi
  obtain ⟨-, -, hmap, hnw, hg, -⟩ := hP.vec.own hc0
  have hin := inRange_add hnw hi
  refine hc.extK (hmap i hi) (fun h => ?_) (fun h => ?_) (fun h => ?_) (nin hg hnw base_nw hin)
    (pa_out hI hc.bW hc.stkM hc.stkN hpa)
  · obtain ⟨j, hj, hpg⟩ := cell_pg hP hc.x.af.lt (by decide) h
    obtain ⟨-, -, -, hnw', -, -, ha⟩ := hP.own j hj
    exact nin ha hnw' hnw hpg hin
  · exact nin (hP.am hc0) hnw hc.pre.1.hNw hin (h.widen (by decide) hc.pre.1.hNw (by decide))
  · exact pa_not hI hpa (k := 4) (by decide) (mb_rd _ _) h

/-- A header word outside the reads' header, as in `d`. -/
theorem wd_d {o : Nat} (ho : o + 8 ≤ 144) (hr : o + 8 ≤ 104 ∨ 128 ≤ o) :
    word m'.dmem (reg m .rdi + BitVec.ofNat 64 o) = word d (reg m .rdi + BitVec.ofNat 64 o) :=
  word_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hc.hdr_d (by omega) (by omega)

/-- A header word outside the first 24 bytes, the reads' header, `used` and `counts`, as at the entry. -/
theorem wd_m {o : Nat} (ho : o + 8 ≤ 144) (h24 : 24 ≤ o) (hr : o + 8 ≤ 104 ∨ 136 ≤ o) :
    word m'.dmem (reg m .rdi + BitVec.ofNat 64 o) = word m.dmem (reg m .rdi + BitVec.ofNat 64 o) :=
  word_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hc.hdr_m (by omega) (by omega) (by omega)

theorem cap_m' : capAt m'.dmem (reg m .rdi) = capAt d (reg m .rdi) := by
  have h := hc.wd_d (o := 0) (by decide) (.inl (by decide))
  rw [BitVec.add_zero] at h
  unfold capAt
  rw [h]

theorem ptr_m' : ptrAt m'.dmem (reg m .rdi) = ptrAt d (reg m .rdi) := hc.wd_d (by decide) (.inl (by decide))

theorem len_m' : lenAt m'.dmem (reg m .rdi) = lenAt d (reg m .rdi) := by
  unfold lenAt
  rw [hc.wd_d (by decide) (.inl (by decide))]

theorem used_m' : usedAt m'.dmem (reg m .rdi) = usedAt d (reg m .rdi) := by
  unfold usedAt
  rw [hc.wd_d (by decide) (.inr (by decide))]

theorem blk_m' : blkAt m'.dmem (reg m .rdi) 24 = blkAt d (reg m .rdi) 24 := by
  unfold blkAt
  rw [hc.cap_m']

theorem pptr_m' {j : Nat} (hj : j < lenAt d (reg m .rdi)) : pptr m'.dmem (reg m .rdi) j = pptr d (reg m .rdi) j := by
  unfold pptr
  rw [hc.ptr_m']
  have hle := hc.gr.pages.vec.le
  have hc0 : capAt d (reg m .rdi) ≠ 0 := by omega
  exact word_congr fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hc.arr_d (by rw [blk_eq hc0]; omega)

/-- **Another cell** as in `d`. -/
theorem cell_ne {c' : Nat} (hc' : c' / 65536 < lenAt d (reg m .rdi)) (hne : c' ≠ (reg m .rsi).toNat) :
    cellOf m'.dmem (cellAddr m'.dmem (reg m .rdi) c') = cellOf d (cellAddr d (reg m .rdi) c') := by
  have ha : cellAddr m'.dmem (reg m .rdi) c' = cellAddr d (reg m .rdi) c' := by
    unfold cellAddr
    rw [hc.pptr_m' hc']
  rw [ha]
  exact cellOf_congr fun i hi => by
    rw [cell_add]
    exact hc.page_d hc' (by omega) (by omega)

/-- **The cell**: `Written`, its word and count as in `d`. -/
theorem cell_c : cellOf m'.dmem (cellAddr m'.dmem (reg m .rdi) (reg m .rsi).toNat) =
    { cellOf d (cellAddr d (reg m .rdi) (reg m .rsi).toNat) with st := 2 } := by
  have ha : cellAddr m'.dmem (reg m .rdi) (reg m .rsi).toNat = cellAddr d (reg m .rdi) (reg m .rsi).toNat := by
    unfold cellAddr
    rw [hc.pptr_m' hc.lt]
  have hA : Agree d m'.dmem (cellAddr d (reg m .rdi) (reg m .rsi).toNat) 20 := fun i hi => by
    rw [cell_add]
    exact hc.page_d hc.lt (by omega) (by omega)
  have st2 := hc.x.st2
  unfold ReadOwn.cellOf ReadOwn.MOf at st2
  rw [hc.c_eq] at st2
  rw [ha]
  unfold cellOf
  rw [Agree.wd hA (by decide), Agree.at hA (o := 8) (by decide), Agree.u4 hA (o := 16) (by decide),
    show at' (cellAddr d (reg m .rdi) (reg m .rsi).toNat) 20 =
      cellAddr d (reg m .rdi) (reg m .rsi).toNat + BitVec.ofNat 64 20 from rfl, st2]
  rfl

/-- **`d`'s cells are the entry's**: old pages kept, new ones zero. -/
theorem cell_dm (c' : Nat) :
    (if c' / 65536 < lenAt d (reg m .rdi) then cellOf d (cellAddr d (reg m .rdi) c') else CellW.unw) =
      (memOf m.dmem (reg m .rdi)).cell c' := by
  have hg := hc.gr
  show _ = if c' / 65536 < lenAt m.dmem (reg m .rdi) then cellOf m.dmem (cellAddr m.dmem (reg m .rdi) c')
    else CellW.unw
  by_cases h1 : c' / 65536 < lenAt m.dmem (reg m .rdi)
  · have h2 : c' / 65536 < lenAt d (reg m .rdi) := Nat.lt_of_lt_of_le h1 hg.le
    simp only [h1, h2, ↓reduceIte]
    have ha : cellAddr d (reg m .rdi) c' = cellAddr m.dmem (reg m .rdi) c' := by
      unfold cellAddr
      rw [hg.ptr _ h1]
    rw [ha]
    exact cellOf_congr fun i hi => by
      rw [cell_add]
      exact hg.bytes _ h1 _ (by omega)
  · by_cases h2 : c' / 65536 < lenAt d (reg m .rdi)
    · simp only [h1, h2, ↓reduceIte]
      exact cellOf_zero fun i hi => by
        rw [cell_add]
        exact hg.zero _ (by omega) h2 _ (by omega)
    · simp only [h1, h2, ↓reduceIte]

/-- **The model's cells after.** -/
theorem cell_m' (c' : Nat) : (memOf m'.dmem (reg m .rdi)).cell c' = upd (memOf m.dmem (reg m .rdi)).cell
    (reg m .rsi).toNat { (memOf m.dmem (reg m .rdi)).cell (reg m .rsi).toNat with st := 2 } c' := by
  show (if c' / 65536 < lenAt m'.dmem (reg m .rdi) then cellOf m'.dmem (cellAddr m'.dmem (reg m .rdi) c')
    else CellW.unw) = _
  rw [hc.len_m']
  unfold upd
  by_cases e : c' = (reg m .rsi).toNat
  · subst e
    rw [← hc.cell_dm]
    simp only [hc.lt, ↓reduceIte]
    exact hc.cell_c
  · rw [← hc.cell_dm c']
    simp only [e, ↓reduceIte]
    by_cases h : c' / 65536 < lenAt d (reg m .rdi)
    · simp only [h, ↓reduceIte]
      exact hc.cell_ne h e
    · simp only [h, ↓reduceIte]

end Cx

end

end X86.Pilot.ExecScalarsRead
