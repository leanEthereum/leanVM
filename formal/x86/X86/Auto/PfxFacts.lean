module

public import X86.Auto.PfxInv

/-!
# `path_fold`: `th` at a call, as views

The callee's cells from the views at the call (`preThOf`), its effect on them (`viewsTh`).
-/

namespace X86.Auto.Pfx

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Auto.V X86.Pilot
open X86.Pilot.KeccakF (rcL rcBytes tbl)

@[expose] public section

section
variable [XHostV] [AllocModel] {m d : MachineData}

theorem b0_val (hpre : PreV m) : (b0 m).toNat = (rspOf m).toNat - 168 := by
  have := hpre.sp
  exact toNat_below (by omega)

theorem wb_val (hpre : PreV m) : (Wb m).toNat = (rspOf m).toNat - 168 - 1288 := by
  have := hpre.sp
  have := b0_val hpre
  exact (toNat_below (by omega)).trans (by omega)

theorem nwF (hpre : PreV m) : NoWrap (b0 m) 176 := by
  have h := hpre.sep.nw (Wb m, 1464) (List.mem_append_left _ (by simp [ownP]))
  have := b0_val hpre
  have := wb_val hpre
  unfold NoWrap at h ⊢
  dsimp only at h
  omega

/-- The callee's window below its return slot: the window and the frame's first 8 bytes. -/
theorem thF (hpre : PreV m) (hrsp : rspOf d = b0 m + BitVec.ofNat 64 8) : XmssTh.F d = Wb m := by
  have := hpre.sp
  have := b0_val hpre
  have := wb_val hpre
  have hn := nwF hpre
  unfold NoWrap at hn
  unfold XmssTh.F
  rw [hrsp]
  apply BitVec.eq_of_toNat_eq
  rw [toNat_below (by rw [toNat_add_ofNat _ _ (by omega)]; omega), toNat_add_ofNat _ _ (by omega)]
  omega

/-- **`th`'s precondition at a call** from the views: the window with its return slot, the leaf's block, the
parameter, the tweak and payload in the frame, the round constants. -/
theorem preThOf (hpre : PreV m) (hV : VP m d.dmem) (hrsp : rspOf d = b0 m + BitVec.ofNat 64 8)
    (hdi : d.regs.get64 .rdi = curOf m) (hsi : d.regs.get64 .rsi = ppOf m)
    (hdx : d.regs.get64 .rdx = b0 m + BitVec.ofNat 64 28) (hcx : d.regs.get64 .rcx = b0 m + BitVec.ofNat 64 48)
    (hr8 : d.regs.get64 .r8 = BitVec.ofNat 64 32) (hdf : d.df = false) : XmssTh.Pre d := by
  have hF := thF hpre hrsp
  have hsp := hpre.sp
  have hb := b0_val hpre
  have hw := wb_val hpre
  have hnw := nwF hpre
  unfold NoWrap at hnw
  have hS := hV.sep
  rw [List.append_nil] at hS
  have hc := Sep.cut (pre := []) (x := Wb m) (n := 1464) (o := 1304) (post := [(curOf m, 16), (outOf m, 16)]) hS
    (by omega)
  have e1 : XmssTh.outOf d = curOf m := hdi
  have e2 : HashHasher.ppOf d = ppOf m := hsi
  have e3 : HashHasher.twOf d = Wb m + BitVec.ofNat 64 1304 + BitVec.ofNat 64 12 := by
    unfold HashHasher.twOf; rw [hdx, ← b0_eq hpre, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add]
  have e4 : XmssTh.plOf d = Wb m + BitVec.ofNat 64 1304 + BitVec.ofNat 64 32 := by
    unfold XmssTh.plOf; rw [hcx, ← b0_eq hpre, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add,
      ← BitVec.ofNat_add]
  have hnC : NoWrap (Wb m + BitVec.ofNat 64 1304) (1464 - 1304) := by
    unfold NoWrap
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hS' := hc.sub (own' := [(XmssTh.F d, 1304), (XmssTh.outOf d, 16)])
    (ro' := [(HashHasher.ppOf d, 16), (HashHasher.twOf d, 10), (XmssTh.plOf d, 32), (tbl rcL, 192)])
    (I := [0, 2]) (J := [5, 1, 1, 6]) (by decide)
    (All2.cons ⟨_, rfl, by rw [hF]; exact wi_refl _⟩ (All2.cons ⟨_, rfl, by rw [e1]; exact wi_refl _⟩ All2.nil))
    (All2.cons ⟨_, rfl, by rw [e2]; exact wi_refl _⟩
      (All2.cons ⟨_, rfl, by rw [e3]; exact wi_off hnC (by omega) (by omega)⟩
        (All2.cons ⟨_, rfl, by rw [e4]; exact wi_off hnC (by omega) (by omega)⟩
          (All2.cons ⟨_, rfl, wi_refl _⟩ All2.nil)))) (by decide)
  have hrsn : (rspOf d).toNat = (b0 m).toNat + 8 := by rw [hrsp]; exact toNat_add_ofNat _ _ (by omega)
  have hpl : (XmssTh.plOf d).toNat = (b0 m).toNat + 48 := by
    unfold XmssTh.plOf; rw [hcx]; exact toNat_add_ofNat _ _ (by omega)
  have hl : XmssTh.plLen d = 32 := by unfold XmssTh.plLen; rw [hr8]; rfl
  have hal := hpre.al
  refine preTh hS' (by omega) (by omega) hdf ?_ (by omega) hl ?_
  · have : HashHasher.ppOf d = ppOf m := hsi
    rw [this]
    exact hpre.ppLt
  · have hrc : BytesAt m.dmem (tbl rcL) rcBytes := hpre.rcAt
    have hro := hV.ro (tbl rcL, 192) (by simp [roP])
    have hn := hpre.sep.nw (tbl rcL, 192) (List.mem_append_right _ (by simp [roP]))
    exact fun i hi => (hro _ (DispatchKit.inRange_self hn (by have := KeccakF.rcBytes_length; omega))).trans
      (hrc i hi)

theorem wiW (hpre : PreV m) {lo l : Nat} (h : lo + l ≤ 176) (hl : 0 < l) :
    Wi (fb m 168 + BitVec.ofNat 64 lo, l) (Wb m, 1464) := by
  have hn := hpre.sep.nw (Wb m, 1464) (List.mem_append_left _ (by simp [ownP]))
  have e : fb m 168 + BitVec.ofNat 64 lo = Wb m + BitVec.ofNat 64 (1288 + lo) := by
    rw [show fb m 168 = b0 m from rfl, ← b0_eq hpre, BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [e]
  exact wi_off hn (by omega) hl

/-- The path is apart from the window below the frame. -/
theorem apO (hpre : PreV m) : Apart (pathOf m) 256 (Wb m) 1288 := by
  have h := hpre.sep.ro (Wb m, 1464) (by simp [ownP]) (pathOf m, 256) (by simp [roP])
  have hw : Wi (Wb m, 1288) (Wb m, 1464) := ⟨by dsimp only; omega, by dsimp only; omega⟩
  exact ((ap_wi hw (wi_refl _) h).apart (Nat.succ_pos _) (Nat.succ_pos _)).symm

/-- The path is apart from the frame. -/
theorem apFr (hpre : PreV m) : SepH (b0 m) 176 (pathOf m) 256 := by
  have h := hpre.sep.ro (Wb m, 1464) (by simp [ownP]) (pathOf m, 256) (by simp [roP])
  have hw : Wi (b0 m, 176) (Wb m, 1464) := by
    have := b0_val hpre
    have := wb_val hpre
    exact ⟨by dsimp only; omega, by dsimp only; omega⟩
  exact ap_wi hw (wi_refl _) h

/-- The callee's window below its return slot: the window below the frame or the frame's first 8 bytes. -/
theorem splitF (hpre : PreV m) {a : BitVec 64} (h : InRange (Wb m) 1296 a) :
    InRange (Wb m) 1288 a ∨ InRange (b0 m) 8 a := by
  have hn := hpre.sep.nw (Wb m, 1464) (List.mem_append_left _ (by simp [ownP]))
  have hb := b0_val hpre
  have hw := wb_val hpre
  have hsp := hpre.sp
  unfold NoWrap at hn
  dsimp only at hn
  have n1 : NoWrap (Wb m) 1296 := by unfold NoWrap; omega
  have n2 : NoWrap (Wb m) 1288 := by unfold NoWrap; omega
  have n3 : NoWrap (b0 m) 8 := by unfold NoWrap; omega
  rw [inRange_iff n1] at h
  rw [inRange_iff n2, inRange_iff n3]
  omega

theorem inWin (hpre : PreV m) {a : BitVec 64} {n : Nat} (hn : n ≤ 1456) (h : InRange (Wb m) n a) :
    InRange (Wb m) 1456 a := by
  have hnw := hpre.sep.nw (Wb m, 1464) (List.mem_append_left _ (by simp [ownP]))
  unfold NoWrap at hnw
  dsimp only at hnw
  rw [inRange_iff (by omega)] at h
  rw [inRange_iff (by omega)]
  omega

theorem inFrame (hpre : PreV m) {a : BitVec 64} (h : InRange (b0 m) 168 a) : InRange (Wb m) 1456 a := by
  have hn := nwF hpre
  have hnw := hpre.sep.nw (Wb m, 1464) (List.mem_append_left _ (by simp [ownP]))
  have hb := b0_val hpre
  have hw := wb_val hpre
  unfold NoWrap at hn hnw
  dsimp only at hnw
  rw [inRange_iff (by omega)] at h
  rw [inRange_iff (by omega)]
  omega

end

end

end X86.Auto.Pfx
