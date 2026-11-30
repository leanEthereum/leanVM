module

public import X86.Pilot.LayoutOfMidPost5

/-!
# `cpu::layout::layout_of`: the buffers after a `table_blocks` call

Side `s`'s new `Vec<Block>` buffer owned (`bufS`) and apart from what was data memory off its old one (`apS`);
another side's `Vec<Block>` and buffer kept (`sideO`, `bufO`); a pending `Vec<Vec<Coord>>` (`vvS`) and the row
(`rowS`) kept.
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

variable [XHost] [AllocModel]

section
variable {m md : MachineData} {t : Nat} {d0 : DataMem} {s : Nat} {d' : DataMem} {ps : Nat → BitVec 64}

/-- **Side `s`'s new buffer owned.** -/
theorem bufS (hms : MS m t d0 s md.dmem) (hs : s < 3) (hx : TBX m md t s d' ps) : BufOk m d' (vo m s) := by
  have hl := hx.len
  have hp := css_pos m hms.t6 s
  have hle := hx.vec.le
  have hc : capAt d' (vo m s) ≠ 0 := by omega_only [hl, hp, hle]
  obtain ⟨o1, o2, o3, o4, o5, -⟩ := hx.vec.own hc
  refine ⟨hle, hx.vec.capOk, fun z => absurd z hc, fun _ => ⟨o1, o2, o3, o4, o5, fun i hi => ?_⟩⟩
  by_cases hO : OBs m s md.dmem (ptrAt d' (vo m s) + BitVec.ofNat 64 i)
  · obtain ⟨hc', hin⟩ := in_blk hO
    obtain ⟨j, hj, e⟩ := in_off' hin
    rw [e]
    exact ((hms.buf s hs).2.2.2 hc').2.2.2.2.2 j hj
  · exact fresh_of_kept hms.kp (hx.fresh i hi hO)

/-- **Side `s`'s new buffer apart** from a range of data memory off its old one. -/
theorem apS (hx : TBX m md t s d' ps) (hc : capAt d' (vo m s) ≠ 0)
    {B : BitVec 64} {n : Nat} (hn : 0 < n) (hm : Mapped md.dmem B n)
    (hO : ∀ b < n, ¬OBs m s md.dmem (B + BitVec.ofNat 64 b)) :
    Apart (ptrAt d' (vo m s)) (capAt d' (vo m s) * 80) B n :=
  ap_new (O := ptrAt md.dmem (vo m s)) (nO := blkAt md.dmem (vo m s) 80) (hx.vec.own hc).2.2.2.1
    (by omega_only [hc]) hn (fun i hi h' => hx.fresh i hi h') hm hO

/-- **Another side's `Vec<Block>`** kept. -/
theorem sideO (hpre : Pre m) (hms : MS m t d0 s md.dmem) (hs : s < 3) (hx : TBX m md t s d' ps) {i : Nat}
    (hi : i < 3) (hne : i ≠ s) : BlocksAt d' (YM m (s + 1) d') (vo m i) (sideB m t (s + 1) i) := by
  rw [sideB_succ_ne m hne]
  obtain ⟨hl, hb⟩ := hms.bl i hi
  obtain ⟨c1, c2, c3⟩ := hx.hdrO hpre hms hs hi hne
  refine ⟨c3.trans hl, fun j hj => ?_⟩
  rw [c2]
  obtain ⟨b1, -, -, -⟩ := hms.buf i hi
  have hc : capAt md.dmem (vo m i) ≠ 0 := by rw [← hl] at hj; omega_only [hj, b1]
  refine BlockAt.move (hb j hj) (fun o ho => word_congr fun b hb' => ?_) (fun a ha => ym_keep hs hx ha)
    (fun a ha => ym_succ hpre hms hs hx ha)
  simp only [off2]
  rw [← hl] at hj
  exact bufKeep hms hs hx hi hne hc _ (by omega_only [hj, b1, ho, hb'])

/-- **Another side's buffer** owned. -/
theorem bufO (hpre : Pre m) (hms : MS m t d0 s md.dmem) (hs : s < 3) (hx : TBX m md t s d' ps) {i : Nat}
    (hi : i < 3) (hne : i ≠ s) : BufOk m d' (vo m i) := by
  obtain ⟨c1, c2, c3⟩ := hx.hdrO hpre hms hs hi hne
  obtain ⟨b1, b2, b3, b4⟩ := hms.buf i hi
  unfold BufOk
  rw [c1, c2, c3]
  refine ⟨b1, b2, b3, fun hc => ?_⟩
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := b4 hc
  have hO := hms.offO hs d4 fun hc' => hms.ap i hi s hs hne hc hc'
  have hV := hms.offV hs d4 fun hc' => apart_symm (hms.vb s hs i hi (Nat.le_refl _) hc' hc)
  have h0 : (md.dmem.get? (ptrAt md.dmem (vo m i))).isSome := by
    have := d3 0 (by omega_only [hc]); rwa [BitVec.add_zero] at this
  refine ⟨d1, ?_, fun b hb => ?_, d4, d5, d6⟩
  · have := hx.live _ h0 (by have := hO 0 (by omega_only [hc]); rwa [BitVec.add_zero] at this)
      (by have := hV 0 (by omega_only [hc]); rwa [BitVec.add_zero] at this)
    rw [this]; exact d2
  · rw [bufKeep hms hs hx hi hne hc b hb]; exact d3 b hb

/-- **A pending `Vec<Vec<Coord>>`'s buffer** kept. -/
theorem vvKeep (hms : MS m t d0 s md.dmem) (hs : s < 3) (hx : TBX m md t s d' ps) {i : Nat} (hi : i < 3)
    (hsi : s < i) (hc : capAt md.dmem (hv m i) ≠ 0) :
    ∀ b < capAt md.dmem (hv m i) * 24, d'.get? (ptrAt md.dmem (hv m i) + BitVec.ofNat 64 b) =
      md.dmem.get? (ptrAt md.dmem (hv m i) + BitVec.ofNat 64 b) := by
  obtain ⟨-, -, o3, o4, o5, o6⟩ := (hms.vv i hi (by omega_only [hsi])).own hc
  exact hx.keepR o4 o3 (fun b hb => fresh_of_kept hms.k0 (o6 b hb))
    (hms.offO hs o4 fun hc' => hms.vb i hi s hs (by omega_only [hsi]) hc hc')
    (hms.offV hs o4 fun hc' => hms.vap i hi s hs (by omega_only [hsi]) (Nat.le_refl _) (by omega_only [hsi]) hc hc') o5

/-- **The row's buffer** kept. -/
theorem rowKeep (hms : MS m t d0 s md.dmem) (hs : s < 3) (hx : TBX m md t s d' ps) :
    ∀ b < rowC m md.dmem * 8, d'.get? (rowP m md.dmem + BitVec.ofNat 64 b) =
      md.dmem.get? (rowP m md.dmem + BitVec.ofNat 64 b) := by
  have hr := hms.row
  exact hx.keepR hr.nw hr.map (fun b hb => fresh_of_kept hms.k0 (hr.f0 b hb))
    (hms.offO hs hr.nw fun hc => hms.rb s hs hc)
    (hms.offV hs hr.nw fun hc => apart_symm (hms.vr s hs (Nat.le_refl _) hc)) hr.rg

end

end

end X86.Pilot.LayoutOf
