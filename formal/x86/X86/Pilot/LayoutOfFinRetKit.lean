module

public import X86.Pilot.LayoutOfFinFree
public import X86.Pilot.LayoutOfFinWalks
public import X86.Pilot.LayoutOfFinWalks2
public import X86.Pilot.LayoutOfFinLanes

/-!
# `cpu::layout::layout_of`: the result's parts

What the end writes besides the result lies in what the function may write (`xk_wr`); the result's bytes miss the
body (`miss_out`); a `Vec<Block>` header copied gives the blocks (`blocks_copy`, `post_blocks`), the placements'
header the placements (`post_place`); `rows` as at the entry (`rows_keep`).
-/

namespace X86.Pilot.LayoutOf

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.CoordModel X86.Pilot.PushKit

@[expose] public section

/-- A `Vec<Block>` whose header words are another's holds its blocks. -/
theorem blocks_copy {d : DataMem} {Y : BitVec 64 → Prop} {v v' : BitVec 64} {bs : List BlockM}
    (h : BlocksAt d Y v bs) (hp : ptrAt d v' = ptrAt d v) (hl : lenAt d v' = lenAt d v) :
    BlocksAt d (fun _ => True) v' bs :=
  ⟨hl.trans h.1, fun i hi => by
    rw [hp]
    exact BlockAt.keep (X := fun _ => False) (fun _ _ => rfl) (h.2 i hi) (fun _ _ h => h) (fun _ _ h => h)
      (fun _ _ => trivial)⟩

/-- **The placements** from their header's pointer and length. -/
theorem post_place {d : DataMem} {o pb : BitVec 64} {ps : List (BitVec 64 × BitVec 64)} (hl : ps.length = 158)
    (hpw : PW d pb ps 158) (h8 : word d (o + 8#64) = pb) (h16 : word d (o + 16#64) = BitVec.ofNat 64 158) :
    PlacementsAt d o ps :=
  ⟨by unfold lenAt; rw [show o + BitVec.ofNat 64 16 = o + 16#64 from rfl, h16, hl]; rfl, fun j hj => by
    unfold PushKit.ptrAt
    rw [show o + BitVec.ofNat 64 8 = o + 8#64 from rfl, h8]
    exact hpw j hj (by omega)⟩

theorem tau_mem (m : MachineData) {t : Nat} (ht : t < 6) : (456 + 8 * t, BitVec.ofNat 64 (tauOf m t)) ∈ fwsE m := by
  unfold fwsE
  exact List.mem_append_right _ (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩)

variable [XHostV] [AllocModel]

/-- **What the steps after the tables write is what the function may.** -/
theorem xk_wr {m : MachineData} (hpre : Pre m) {d0 : DataMem} (hk0 : Kept m.dmem d0) {a : BitVec 64}
    (h : Xk m d0 a) : Wr m a := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  have hwn : NoWrap (W m) (wN + 8) := hpre.wNw
  unfold NoWrap at hwn
  have hFn : (F m + 344#64).toNat = (F m).toNat + 344 := toNat_add_ofNat _ _ (by omega)
  rcases h with h | h | h | h
  · rw [inRange_iff (by omega)] at h
    exact .inr (.inl (by rw [inRange_iff (by omega)]; omega))
  · rw [inRange_iff (by rw [hFn]; omega), hFn] at h
    exact .inr (.inl (by rw [inRange_iff (by omega)]; omega))
  · exact .inr (.inr (.inl h))
  · refine .inr (.inr (.inr ?_))
    cases hx : m.dmem.get? a with
    | none => rfl
    | some y => have := hk0 a (by rw [hx]; rfl); rw [h] at this; exact absurd this (by decide)

/-- **The result's bytes miss the body.** -/
theorem miss_out {m : MachineData} (hpre : Pre m) {d0 : DataMem} {n : Nat} (hb : Body m d0 n)
    (hk0 : Kept m.dmem d0) : Miss m d0 (fun a => Xk m d0 a ∨ InRange (outOf m) 208 a) := by
  obtain ⟨g0, g1, g2, g3, g4, g5⟩ := geo hpre
  intro a hx
  rcases hx with hx | hx
  · exact miss_Xk hpre hb hk0 a hx
  have hon := hpre.oNw
  have hoW := hpre.oW
  unfold NoWrap at hon
  unfold Apart at hoW
  have hFh : (F m + 272#64).toNat = (F m).toNat + 272 := toNat_add_ofNat _ _ (by omega)
  obtain ⟨i, hi, rfl⟩ := in_off' hx
  have hs : (m.dmem.get? (outOf m + BitVec.ofNat 64 i)).isSome := hpre.oMap i hi
  have ht : (outOf m + BitVec.ofNat 64 i).toNat = (outOf m).toNat + i := toNat_add_ofNat _ _ (by omega)
  refine ⟨fun hy => by rw [hy.1] at hs; exact absurd hs (by decide), fun hin => ?_, fun v hv hc hin => ?_, .inl hx⟩
  · rw [inRange_iff (by rw [hFh]; omega), hFh, ht] at hin
    omega
  · obtain ⟨-, -, -, hb4⟩ := hb.buf v hv
    obtain ⟨-, -, -, -, -, hf⟩ := hb4 hc
    obtain ⟨j, hj, he⟩ := in_off' hin
    rw [he, hf j hj] at hs; exact absurd hs (by decide)

omit [XHostV] [AllocModel] in
theorem fne {x : BitVec 64} {a b : Nat} (hab : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b) :
    x + BitVec.ofNat 64 a ≠ x + BitVec.ofNat 64 b := fun h => hab (by
  have := congrArg (· - x) h
  simpa only [BitVec.add_comm x, BitVec.add_sub_cancel] using this)

omit [XHostV] [AllocModel] in
theorem oh_cases {m : MachineData} {v : BitVec 64} (hv : v ∈ oH m) :
    v = outOf m ∨ v = outOf m + 24#64 ∨ v = outOf m + 48#64 := by
  simpa [oH] using hv

/-- A header copied: the same capacity, pointer and length. -/
def HdrEq (d : DataMem) (v w : BitVec 64) : Prop :=
  capAt d v = capAt d w ∧ PushKit.ptrAt d v = PushKit.ptrAt d w ∧ lenAt d v = lenAt d w

omit [XHostV] [AllocModel] in
theorem hdrEq_of {d : DataMem} {v w : BitVec 64} (h : ∀ o ∈ [0, 8, 16], word d (v + BitVec.ofNat 64 o) =
    word d (w + BitVec.ofNat 64 o)) : HdrEq d v w := by
  have h0 := h 0 (by simp); rw [BitVec.add_zero, BitVec.add_zero] at h0
  exact ⟨by unfold capAt; rw [h0], h 8 (by simp), by unfold lenAt; rw [h 16 (by simp)]⟩

/-- **The result's three `Vec<Block>`s** from the body's headers copied: the blocks, their arrays' bytes in `YR`, the
buffers owned and pairwise apart. -/
theorem post_out {m m' : MachineData} (hbd : Body m m'.dmem 6) (e0 : HdrEq m'.dmem (outOf m) (F m + 272#64))
    (e1 : HdrEq m'.dmem (outOf m + 24#64) (F m + 296#64)) (e2 : HdrEq m'.dmem (outOf m + 48#64) (F m + 320#64)) :
    BlocksAt m'.dmem (YR m m') (outOf m) (pushOf m 6) ∧ BlocksAt m'.dmem (YR m m') (outOf m + 24#64) (pullOf m 6) ∧
      BlocksAt m'.dmem (YR m m') (outOf m + 48#64) (countOf m 6) ∧ (∀ v ∈ oH m, VOwn m m'.dmem v 80) ∧
      (∀ v ∈ oH m, ∀ v' ∈ oH m, v ≠ v' → capAt m'.dmem v ≠ 0 → capAt m'.dmem v' ≠ 0 →
        Apart (PushKit.ptrAt m'.dmem v) (capAt m'.dmem v * 80) (PushKit.ptrAt m'.dmem v')
          (capAt m'.dmem v' * 80)) ∧
      (∀ v ∈ oH m, ∃ w ∈ vH m, HdrEq m'.dmem v w) := by
  have hcor : ∀ v ∈ oH m, ∃ w ∈ vH m, HdrEq m'.dmem v w := fun v hv => by
    rcases oh_cases hv with rfl | rfl | rfl
    · exact ⟨_, by simp [vH], e0⟩
    · exact ⟨_, by simp [vH], e1⟩
    · exact ⟨_, by simp [vH], e2⟩
  have hY : ∀ a, Yc m m'.dmem a → YR m m' a := fun a ⟨y1, y2, y3, y4⟩ => ⟨y1, y2, y3, fun v hv hc => by
    obtain ⟨w, hw, c1, c2, -⟩ := hcor v hv
    rw [c1] at hc
    rw [c1, c2]
    exact y4 w hw hc⟩
  have cp : ∀ {v w : BitVec 64} {bs : List BlockM}, HdrEq m'.dmem v w → BlocksAt m'.dmem (Yc m m'.dmem) w bs →
      BlocksAt m'.dmem (YR m m') v bs := fun he hb =>
    ⟨he.2.2.trans hb.1, fun i hi => by
      rw [he.2.1]
      exact BlockAt.keep (X := fun _ => False) (fun _ _ => rfl) (hb.2 i hi) (fun _ _ h => h) (fun _ _ h => h) hY⟩
  refine ⟨cp e0 hbd.push, cp e1 hbd.pull, cp e2 hbd.count, fun v hv => ?_, fun v hv v' hv' hne hc hc' => ?_, hcor⟩
  · obtain ⟨w, hw, c1, c2, c3⟩ := hcor v hv
    have := hbd.buf w hw
    unfold BufOk at this
    unfold VOwn
    rw [c1, c2, c3]
    exact this
  · have apF : ∀ {v v' w w' : BitVec 64}, HdrEq m'.dmem v w → HdrEq m'.dmem v' w' → w ∈ vH m → w' ∈ vH m →
        w ≠ w' → capAt m'.dmem v ≠ 0 → capAt m'.dmem v' ≠ 0 → Apart (PushKit.ptrAt m'.dmem v) (capAt m'.dmem v * 80)
          (PushKit.ptrAt m'.dmem v') (capAt m'.dmem v' * 80) := fun he he' hw hw' hne hc hc' => by
      rw [he.1] at hc
      rw [he'.1] at hc'
      rw [he.1, he.2.1, he'.1, he'.2.1]
      exact hbd.ap _ hw _ hw' hne hc hc'
    have f1 : F m + 272#64 ≠ F m + 296#64 := fne (by decide)
    have f2 : F m + 272#64 ≠ F m + 320#64 := fne (by decide)
    have f3 : F m + 296#64 ≠ F m + 320#64 := fne (by decide)
    have m1 : F m + 272#64 ∈ vH m := by simp [vH]
    have m2 : F m + 296#64 ∈ vH m := by simp [vH]
    have m3 : F m + 320#64 ∈ vH m := by simp [vH]
    rcases oh_cases hv with rfl | rfl | rfl <;> rcases oh_cases hv' with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact apF e0 e1 m1 m2 f1 hc hc'
    · exact apF e0 e2 m1 m3 f2 hc hc'
    · exact apF e1 e0 m2 m1 (Ne.symm f1) hc hc'
    · exact absurd rfl hne
    · exact apF e1 e2 m2 m3 f3 hc hc'
    · exact apF e2 e0 m3 m1 (Ne.symm f2) hc hc'
    · exact apF e2 e1 m3 m2 (Ne.symm f3) hc hc'
    · exact absurd rfl hne

/-- **`rows`' words as at the entry.** -/
theorem rows_keep {m : MachineData} (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (Wr m)) {t : Nat}
    (ht : t < 6) : word d (rowsP m + BitVec.ofNat 64 (8 * t)) = rowW m t := by
  unfold rowW
  refine hf.word fun i hi => ?_
  rw [off2]
  intro hx
  rcases hx with hx | hx | hx | hx
  · exact not_inRange_of_apart hpre.rO hpre.rNw hpre.oNw (by omega) hx
  · exact not_inRange_of_apart (hpre.rW.mono (Nat.le_refl _) (by omega)) hpre.rNw (hpre.wNw.mono (by omega))
      (by omega) hx
  · exact not_inRange_of_apart hpre.rG hpre.rNw AllocModel.base_nw (by omega) hx
  · have := hpre.rMap (8 * t + i) (by omega); rw [hx] at this; exact absurd this (by decide)

end

end X86.Pilot.LayoutOf
