module

public import X86.Pilot.STETurnB1

/-!
# `Hints::extend`: `memcpy`'s precondition and postcondition in a turn

`mc_pre`: at `memcpy`'s call with room, its precondition; `mc_post`: its postcondition as `P38`'s copy facts.
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Model X86.Pilot.STHPush X86.Pilot.STKAt

@[expose] public section

variable [AllocModel] {K : Nat} {o : BitVec 64} {hs os : List Strm}

section
variable {m mc : MachineData} {t i : Nat} {d : DataMem}

/-- The window data memory at `memcpy`'s call. -/
theorem mc_win (hp : Pre K o hs os m) (ha : AH K o hs os m t i d)
    (hR : Room (sA d (selfOf m) i) (kOf os t) d mc.dmem (InRange (W K m) (stack + K))) :
    Mapped mc.dmem (W K m) (stack + K + 8) := fun u hu => by
  refine hR.2.2.2.2.2.2.2 _ (fun h => ?_) (winM hp ha.hx u hu)
  have hY : blkR d (sA d (selfOf m) i) 24 ∈ hBlksOf d (selfOf m) (H1 hs os t) ++ hBlksOf d o (oAt os t) :=
    List.mem_append_left _ (mem_O ha.hi)
  obtain ⟨b1, b2, -, -⟩ := hsx_bk ha.hx hY
  have h0 : blkAt d (sA d (selfOf m) i) 24 ≠ 0 := by unfold InRange at h; omega
  exact not_both (b1 h0).2.1 hp.stk.wNw (b2 h0 (by omega)) h (inRange_self hu)

/-- **`memcpy`'s precondition.** -/
theorem mc_pre (hK : 344 ≤ K) (hp : Pre K o hs os m) (ha : AH K o hs os m t i d)
    (g : AG (sA d (selfOf m) i) (sA d o t) (kOf os t) d (InRange (W K m) (stack + K)))
    (hR : Room (sA d (selfOf m) i) (kOf os t) d mc.dmem (InRange (W K m) (stack + K))) (hk0 : 0 < kOf os t)
    (hdi : reg mc .rdi = ptrAt mc.dmem (sA d (selfOf m) i) + BitVec.ofNat 64 (24 * lenAt d (sA d (selfOf m) i)))
    (hsi : reg mc .rsi = ptrAt d (sA d o t)) (hdx : (reg mc .rdx).toNat = 24 * kOf os t)
    (hsp : rspOf mc = B m) (hdf : mc.df = m.df) : Memcpy.Pre mc := by
  obtain ⟨g1, g2, g3, g4⟩ := geoW hK hp
  obtain ⟨dM, dN, sM, sNw, ds, -, -, dB⟩ := mc_geo g hR hk0
  have hz : (Memcpy.zone mc).toNat = (rspOf m).toNat - 104 := by
    show (rspOf mc - BitVec.ofNat 64 40).toNat = _
    rw [hsp, toNat_below (by unfold B; omega)]
    unfold B
    omega
  obtain ⟨zM, zN⟩ := sub_ok (b := Memcpy.zone mc) (n := 48) (mc_win hp ha hR) hp.stk.wNw (by omega) (by omega)
  obtain ⟨zM0, -⟩ := sub_ok (b := Memcpy.zone mc) (n := 48) (winM hp ha.hx) hp.stk.wNw (by omega) (by omega)
  have zO : ∀ u < 48, ¬InRange (ptrAt d (sA d (selfOf m) i)) (blkAt d (sA d (selfOf m) i) 24)
      (Memcpy.zone mc + BitVec.ofNat 64 u) := fun u hu h => by
    have hY : blkR d (sA d (selfOf m) i) 24 ∈ hBlksOf d (selfOf m) (H1 hs os t) ++ hBlksOf d o (oAt os t) :=
      List.mem_append_left _ (mem_O ha.hi)
    obtain ⟨b1, b2, -, -⟩ := hsx_bk ha.hx hY
    have h0 : blkAt d (sA d (selfOf m) i) 24 ≠ 0 := by unfold InRange at h; omega
    have zq : InRange (W K m) (stack + K + 8) (Memcpy.zone mc + BitVec.ofNat 64 u) := by
      rw [inRange_iff hp.stk.wNw, toNat_add_ofNat _ _ (by unfold NoWrap at zN; omega)]
      omega
    exact not_both (b1 h0).2.1 hp.stk.wNw (b2 h0 (by omega)) h zq
  have hzc : capAt d (sA d o t) ≠ 0 := by have := g.zv.le; have := g.zl; omega
  have zb : blkR d (sA d o t) 24 ∈ hBlksOf d (selfOf m) (H1 hs os t) ++ hBlksOf d o (oAt os t) :=
    List.mem_append_right _ (mem_O (by rw [oAt_length]; exact ha.ht))
  obtain ⟨-, zb2, -, -⟩ := hsx_bk ha.hx zb
  rw [blk_of hzc] at zb2
  have zbW := zb2 (by dsimp only; have := g.zv.le; have := g.zl; omega) (by omega)
  have hle := g.zv.le
  have hzl := g.zl
  unfold Apart at zbW
  dsimp only at zbW
  have hal := hp.al
  refine ⟨by rw [Memcpy.dst, Memcpy.len, hdi, hdx]; exact dM, by rw [Memcpy.dst, Memcpy.len, hdi, hdx]; exact dN,
    by rw [Memcpy.src, Memcpy.len, hsi, hdx]; exact sM, by rw [Memcpy.src, Memcpy.len, hsi, hdx]; exact sNw,
    by rw [Memcpy.dst, Memcpy.src, Memcpy.len, hdi, hsi, hdx]; exact ds, zM, zN, ?_, ?_,
    by rw [hsp]; unfold B; omega, hdf.trans hp.stk.df⟩
  · rw [Memcpy.dst, Memcpy.len, hdi, hdx]
    exact (apart_new (O := (ptrAt d (sA d (selfOf m) i), blkAt d (sA d (selfOf m) i) 24)) (d := d) zM0 zN
      (by decide) (by omega) dB zO).symm
  · rw [Memcpy.src, Memcpy.len, hsi, hdx]
    unfold Apart
    omega

/-- **`memcpy`'s postcondition** as the copy's facts. -/
theorem mc_post (hK : 344 ≤ K) (hp : Pre K o hs os m)
    (g : AG (sA d (selfOf m) i) (sA d o t) (kOf os t) d (InRange (W K m) (stack + K)))
    (hR : Room (sA d (selfOf m) i) (kOf os t) d mc.dmem (InRange (W K m) (stack + K))) (hk0 : 0 < kOf os t)
    (hdi : reg mc .rdi = ptrAt mc.dmem (sA d (selfOf m) i) + BitVec.ofNat 64 (24 * lenAt d (sA d (selfOf m) i)))
    (hsi : reg mc .rsi = ptrAt d (sA d o t)) (hdx : (reg mc .rdx).toNat = 24 * kOf os t)
    (hsp : rspOf mc = B m) {m' : MachineData} (hq : Memcpy.Post mc m') :
    (∀ u < 24 * kOf os t, m'.dmem.get? (ptrAt mc.dmem (sA d (selfOf m) i) +
      BitVec.ofNat 64 (24 * lenAt d (sA d (selfOf m) i)) + BitVec.ofNat 64 u) =
      mc.dmem.get? (ptrAt mc.dmem (sA d o t) + BitVec.ofNat 64 u)) ∧
      SameOutside mc.dmem m'.dmem (fun a => InRange (ptrAt mc.dmem (sA d (selfOf m) i) +
        BitVec.ofNat 64 (24 * lenAt d (sA d (selfOf m) i))) (24 * kOf os t) a ∨ InRange (W K m) (stack + K) a) ∧
      Kept mc.dmem m'.dmem := by
  obtain ⟨g1, g2, g3, g4⟩ := geoW hK hp
  obtain ⟨dM, -, sM, -, -, pz1, -, -⟩ := mc_geo g hR hk0
  obtain ⟨hb, -, hso, hsv⟩ := hq
  rw [Memcpy.dst, Memcpy.src, Memcpy.len, hdi, hsi, hdx] at hb
  rw [Memcpy.dst, Memcpy.len, hdi, hdx] at hso
  refine ⟨fun u hu => by rw [pz1]; exact bytes_get hb sM (dM.of_kept hsv.2.1) u hu, fun a ha => hso a fun h => ha ?_,
    hsv.2.1⟩
  rcases h with h | h
  · exact .inl h
  · refine .inr ?_
    unfold Memcpy.zone at h
    rw [hsp] at h
    have hB : (B m - BitVec.ofNat 64 40).toNat = (rspOf m).toNat - 104 := by
      rw [toNat_below (by unfold B; omega)]
      unfold B
      omega
    rw [inRange_iff (by omega), hB] at h
    rw [inRange_iff (by omega)]
    omega

end

end

end X86.Pilot.STE
