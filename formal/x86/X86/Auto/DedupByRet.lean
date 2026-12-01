module

public import X86.Auto.DedupByEntry

/-!
# `dedup_by_key`: the return

`Fin m d w`: `w` indices kept, all read: the header's length word `w`, the dedup the kept list, only the pushes' slots,
the block and the length word written. `retPost`: `PostV` from it.
-/

namespace X86.Auto.DedupBy

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot X86.Pilot.PushKit X86.Auto.V
  X86.Code.F.Dedup_by_afb84cc7

@[expose] public section

section
variable [AllocModel] {m d : MachineData}

structure Fin (m d : MachineData) (w : Nat) : Prop where
  same : SameOutside m.dmem d.dmem fun a => InRange (W m) 24 a ∨ InRange (vp m) (8 * vlen m) a ∨
    InRange (hdrOf m + 16#64) 8 a
  len : word d.dmem (hdrOf m + 16#64) = BitVec.ofNat 64 w
  out : out m = Kp m d w
  le : w ≤ vlen m

/-- A header byte below the length word is none of the cells written. -/
theorem hdr_out (hpre : PreV m) {t : Nat} (ht : t < 16) :
    ¬ (InRange (W m) 24 (hdrOf m + BitVec.ofNat 64 t) ∨ InRange (vp m) (8 * vlen m) (hdrOf m + BitVec.ofNat 64 t) ∨
      InRange (hdrOf m + 16#64) 8 (hdrOf m + BitVec.ofNat 64 t)) := by
  have nh : (hdrOf m).toNat + 24 ≤ 2 ^ 64 := hpre.sep.nw (hdrOf m, 24) (by simp [own])
  have nw : (W m).toNat + 32 ≤ 2 ^ 64 := hpre.sep.nw (W m, 32) (by simp [own])
  have nb : (vp m).toNat + 8 * vcap m ≤ 2 ^ 64 := hpre.sep.nw (vp m, 8 * vcap m) (by simp [own])
  have a1 := hpre.sep.ap_own (i := 0) (j := 1) (x := (W m, 32)) (y := (hdrOf m, 24)) rfl rfl (by decide)
  have a1 : Apart (W m) 32 (hdrOf m) 24 := Ap.apart a1 (by dsimp only; omega) (by dsimp only; omega)
  have a2 := hpre.sep.ap_own (i := 1) (j := 2) (x := (hdrOf m, 24)) (y := (vp m, 8 * vcap m)) rfl rfl (by decide)
  have hle := hpre.le
  have e : (hdrOf m + BitVec.ofNat 64 t).toNat = (hdrOf m).toNat + t := toNat_add_ofNat _ _ (by omega)
  have e16 : (hdrOf m + 16#64).toNat = (hdrOf m).toNat + 16 := toNat_add_ofNat (hdrOf m) 16 (by omega)
  rintro (h | h | h)
  · rw [inRange_iff (by omega), e] at h
    unfold Apart at a1
    omega
  · rw [inRange_iff (by omega), e] at h
    have a2 := Ap.apart a2 (x := (hdrOf m, 24)) (y := (vp m, 8 * vcap m)) (by dsimp only; omega) (by dsimp only; omega)
    unfold Apart at a2
    dsimp only at a2
    omega
  · rw [inRange_iff (by omega), e, e16] at h
    omega

omit [AllocModel] in
theorem Kp_getD (m d : MachineData) {w i : Nat} (h : i < w) : (Kp m d w).getD i 0 = (cur m d i).toNat := by
  simp [Kp, List.getD_eq_getElem?_getD, h]

/-- **`PostV`** from a finished state. -/
theorem retPost {w : Nat} (hpre : PreV m) (hf : Fin m d w) (hs : Saved m d) : PostV m d := by
  have hlt := vlen_lt hpre
  have hle := hpre.le
  have hwl := hf.le
  have hl : (out m).length = w := by rw [hf.out, Kp_length]
  refine ⟨⟨hf.same.mono fun a h => ?_, hs⟩, ?_⟩
  · rcases h with h | h | h
    · exact ⟨(W m, 24), by simp, h⟩
    · exact ⟨(vp m, 8 * vlen m), by simp, h⟩
    · exact ⟨(hdrOf m + 16#64, 8), by simp, h⟩
  · refine ⟨hpre.nz, ?_, ?_, ?_, by rw [hl]; omega, fun i hi => ?_⟩
    · unfold capAt vcap capAt
      rw [hf.same.word (a := hdrOf m) fun i hi => hdr_out hpre (by omega)]
    · unfold PushKit.ptrAt vp PushKit.ptrAt
      rw [hf.same.word (a := hdrOf m + BitVec.ofNat 64 8) fun i hi => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact hdr_out hpre (by omega)]
    · unfold lenAt
      rw [hl, show hdrOf m + BitVec.ofNat 64 16 = hdrOf m + 16#64 from rfl, hf.len, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega)]
    · rw [hl] at hi
      show word d.dmem (vp m + BitVec.ofNat 64 (8 * i)) = _
      rw [hf.out, Kp_getD m d hi]
      exact (BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (cur m d i).isLt]; rfl)).symm

/-- Block bytes are not the pushes' slots. -/
theorem blk_notW (hpre : PreV m) {t : Nat} (ht : t < 8 * vcap m) : ¬InRange (W m) 24 (vp m + BitVec.ofNat 64 t) := by
  have nw : (W m).toNat + 32 ≤ 2 ^ 64 := hpre.sep.nw (W m, 32) (by simp [own])
  have nb : (vp m).toNat + 8 * vcap m ≤ 2 ^ 64 := hpre.sep.nw (vp m, 8 * vcap m) (by simp [own])
  have a1 := Ap.apart (hpre.sep.ap_own (i := 0) (j := 2) (x := (W m, 32)) (y := (vp m, 8 * vcap m)) rfl rfl
    (by decide)) (by dsimp only; omega) (by dsimp only; omega)
  unfold Apart at a1
  dsimp only at a1
  intro h
  rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
  omega

/-- Header bytes are not the pushes' slots. -/
theorem hdr_notW (hpre : PreV m) {t : Nat} (ht : t < 24) : ¬InRange (W m) 24 (hdrOf m + BitVec.ofNat 64 t) := by
  have nh : (hdrOf m).toNat + 24 ≤ 2 ^ 64 := hpre.sep.nw (hdrOf m, 24) (by simp [own])
  have nw : (W m).toNat + 32 ≤ 2 ^ 64 := hpre.sep.nw (W m, 32) (by simp [own])
  have a1 : Apart (W m) 32 (hdrOf m) 24 :=
    Ap.apart (hpre.sep.ap_own (i := 0) (j := 1) (x := (W m, 32)) (y := (hdrOf m, 24)) rfl rfl (by decide))
      (by dsimp only; omega) (by dsimp only; omega)
  unfold Apart at a1
  intro h
  rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at h
  omega

/-- A change of the pushes' slots only keeps the items. -/
theorem cur_frame' {d0 : MachineData} (hpre : PreV m) (hs : SameOutside d0.dmem d.dmem (InRange (W m) 24)) {j : Nat}
    (hj : j < vlen m) : cur m d j = cur m d0 j := by
  have := hpre.le
  exact hs.word fun i hi => by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact blk_notW hpre (by omega)

theorem cur_frame (hpre : PreV m) (hs : SameOutside m.dmem d.dmem (InRange (W m) 24)) {j : Nat} (hj : j < vlen m) :
    cur m d j = cur m m j := cur_frame' hpre hs hj

theorem Kp_frame (hpre : PreV m) (hs : SameOutside m.dmem d.dmem (InRange (W m) 24)) {w : Nat} (hw : w ≤ vlen m) :
    Kp m d w = Kp m m w := by
  unfold Kp
  exact List.map_congr_left fun j hj => by rw [cur_frame hpre hs (by have := List.mem_range.mp hj; omega)]

theorem Kp_frame' {d0 : MachineData} (hpre : PreV m) (hs : SameOutside d0.dmem d.dmem (InRange (W m) 24)) {w : Nat}
    (hw : w ≤ vlen m) : Kp m d w = Kp m d0 w := by
  unfold Kp
  exact List.map_congr_left fun j hj => by rw [cur_frame' hpre hs (by have := List.mem_range.mp hj; omega)]

/-- A leaf writing only the pushes' slots keeps the invariant. -/
theorem Core.frame {d0 : MachineData} {R w : Nat} (hC : Core m d0 R w) (hpre : PreV m)
    (hs : SameOutside d0.dmem d.dmem (InRange (W m) 24)) : Core m d R w := by
  have h1 := hC.w1
  have h2 := hC.wR
  have h3 := hC.Rl
  refine ⟨fun a ha => (hs a fun h => ha (.inl h)).trans (hC.wr a ha), h1, h2, h3, ?_, fun j hj hj' => ?_, ?_⟩
  · rw [Kp_frame' hpre hs (by omega), cur_frame' hpre hs (j := w - 1) (by omega)]
    exact hC.dd
  · rw [cur_frame' hpre hs hj']
    exact hC.tl j hj hj'
  · obtain ⟨q, hq, e⟩ := hC.lq
    exact ⟨q, hq, by rw [cur_frame' hpre hs (j := w - 1) (by omega)]; exact e⟩

omit [AllocModel] in
theorem out_small (h : vlen m < 2) : out m = Kp m m (vlen m) := by
  unfold out
  rcases (by omega : vlen m = 0 ∨ vlen m = 1) with h0 | h1
  · have : L m = [] := by unfold L; rw [h0]; rfl
    rw [this, h0]
    rfl
  · have : L m = [idx m 0] := by unfold L; rw [h1]; rfl
    rw [this, h1, idx_eq]
    rfl

end

end

end X86.Auto.DedupBy
