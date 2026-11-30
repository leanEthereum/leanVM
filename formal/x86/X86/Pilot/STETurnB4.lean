module

public import X86.Pilot.STETurnB3

/-!
# `Hints::extend`: the frame through a turn's append

`frame_off`: the frame's words (from offset 8) miss both stream headers, `other`'s entry, the old block and the
registry, and are data memory; `words_grow`, `words_mc`: the frame's words through `grow_amortized` and `memcpy`.
`rdi_eval`, `rdx_eval`: the binary's `24 n` products.
-/

namespace X86.Pilot.STE

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.PushKit X86.Pilot.ADCallees
  X86.Model X86.Pilot.STHPush X86.Pilot.STKAt

@[expose] public section

theorem rdi_eval (p : BitVec 64) (n : Nat) :
    BinOp.apply .add .W64 p (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 n)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 3)) =
      p + BitVec.ofNat 64 (24 * n) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Width.bits,
    Nat.reducePow, shiftCount]
  have hc : (BitVec.toNat (low Width.W8 (3#64)) &&& shiftMask Width.W64) = 3 := by decide
  rw [hc, Nat.shiftLeft_eq]
  omega

theorem rdx_eval (n : Nat) :
    BinOp.apply .add .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8))
      (BinOp.apply .mul .W64 (BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 8)) (BitVec.ofNat 64 2)) =
      BitVec.ofNat 64 (24 * n) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits, Nat.reducePow]
  omega

variable [AllocModel] {K : Nat} {o : BitVec 64} {hs os : List Strm}

section
variable {m : MachineData} {t i : Nat} {d : DataMem}

/-- **The frame from offset 8 misses the hints.** -/
theorem frame_off (hK : 344 ≤ K) (hp : Pre K o hs os m) (ha : AH K o hs os m t i d) {q : BitVec 64}
    (h1 : (B m).toNat + 8 ≤ q.toNat) (h2 : q.toNat < (B m).toNat + 72) :
    ¬InRange (sA d (selfOf m) i) 24 q ∧ ¬InRange (ptrAt d (sA d (selfOf m) i)) (blkAt d (sA d (selfOf m) i) 24) q ∧
      ¬InRange (hEnt d o t) 48 q ∧ ¬InRange base size q ∧ (d.get? q).isSome := by
  obtain ⟨g1, g2, g3, g4⟩ := geoW hK hp
  have hx := ha.hx
  have hi := ha.hi
  have ht : t < (oAt os t).length := by rw [oAt_length]; exact ha.ht
  have qW : InRange (W K m) (stack + K + 8) q := by
    rw [inRange_iff hp.stk.wNw]
    unfold B at h1 h2
    omega
  have offB : ∀ r ∈ hBlksOf d (selfOf m) (H1 hs os t) ++ hBlksOf d o (oAt os t), ¬InRange r.1 r.2 q := fun r hr h => by
    obtain ⟨b1, b2, -, -⟩ := hsx_bk hx hr
    have h0 : r.2 ≠ 0 := by unfold InRange at h; omega
    exact not_both (b1 h0).2.1 hp.stk.wNw (b2 h0 (by omega)) h qW
  obtain ⟨-, -, hle, hb, -, nV, -, eS⟩ := hgeo hx.self ha.hi
  obtain ⟨-, -, hleO, hbO, -, nO, -, -⟩ := hgeo hx.oth ht
  have eE := (hEnt_nat hx.oth ht).1
  have mV := offB _ (List.mem_append_left _ mem_blk0)
  have mO := offB _ (List.mem_append_right _ mem_blk0)
  rw [hb] at mV
  rw [hbO] at mO
  dsimp only at mV mO
  refine ⟨fun h => mV (inR_sub (by unfold NoWrap; omega) (sN hx.self ha.hi) (by omega) (by omega) h),
    offB _ (List.mem_append_left _ (mem_O ha.hi)), fun h => mO (inR_sub (by unfold NoWrap; omega)
      (hEnt_nat hx.oth ht).2 (by omega) (by omega) h), fun h => not_both base_nw hp.stk.wNw hp.stk.wG.symm h qW, ?_⟩
  obtain ⟨u, hu, rfl⟩ := PushSiteKit.of_inRange qW
  exact winM hp hx u hu

/-- **The frame's words through `grow_amortized`.** -/
theorem words_grow (hK : 344 ≤ K) (hp : Pre K o hs os m) (ha : AH K o hs os m t i d)
    (g : AG (sA d (selfOf m) i) (sA d o t) (kOf os t) d (InRange (W K m) (stack + K))) {mg mG : MachineData}
    (hd : SameOutside d mg.dmem (InRange (W K m) (stack + K))) (hk : Kept d mg.dmem)
    (hs : GrowAmortized.selfOf mg = sA d (selfOf m) i) (he : GrowAmortized.elemOf mg = 24)
    (hsp : rspOf mg = B m) (hw : WordsAt mg.dmem (B m) (ws m)) (hq : GrowAmortized.PostNN mg mG) :
    WordsAt mG.dmem (B m) (ws m) := by
  obtain ⟨g1, g2, g3, g4⟩ := geoW hK hp
  obtain ⟨⟨hok, -, -⟩, hrax⟩ := hq
  obtain ⟨-, -, hmv, hso⟩ := hok hrax
  obtain ⟨-, -, -, -, -, -, mnb, -⟩ := hmv
  have kh : KB d mg.dmem (sA d (selfOf m) i) 24 := fun u hu => hd _ (g.yX u hu)
  obtain ⟨cw, pw, -⟩ := hdr_at (x := sA d (selfOf m) i) (x' := sA d (selfOf m) i) kh (Nat.le_refl _)
  have hcap : GrowAmortized.capOf mg = capAt d (sA d (selfOf m) i) := by
    unfold GrowAmortized.capOf; rw [hs]; unfold capAt at *; rw [cw]
  have hptr : GrowAmortized.ptrOf mg = ptrAt d (sA d (selfOf m) i) := by unfold GrowAmortized.ptrOf; rw [hs]; exact pw
  have hosz : GrowAmortized.osz mg = blkAt d (sA d (selfOf m) i) 24 := by unfold GrowAmortized.osz blkAt; rw [hcap, he]
  simp only [hptr, hosz, hs] at mnb hso
  have mF := frame_ok hK hp ha.hx
  refine words_keep mF.2 hw hso fun q h1 h2 h => ?_
  obtain ⟨n1, n2, -, n4, n5⟩ := frame_off hK hp ha h1 h2
  rcases h with h | h | h | h | h
  · exact n1 (inR_sub g.yN (g.yN.mono (by decide)) (Nat.le_refl _) (by omega) h)
  · exact n2 h
  · obtain ⟨u, hu, e⟩ := PushSiteKit.of_inRange h
    have := hk _ n5
    rw [e, mnb u hu (by rw [← e]; exact n2)] at this
    exact absurd this (by decide)
  · exact n4 h
  · have hW : (GrowAmortized.W mg).toNat = (rspOf m).toNat - 64 - (stack + 200) := by
      unfold GrowAmortized.W
      rw [hsp, toNat_below (by unfold B; omega)]
      unfold B
      omega
    rw [inRange_iff (by omega), hW] at h
    unfold B at h1
    omega

/-- **The frame's words through `memcpy`.** -/
theorem words_mc (hK : 344 ≤ K) (hp : Pre K o hs os m) (ha : AH K o hs os m t i d) {mc m' : MachineData}
    (hR : Room (sA d (selfOf m) i) (kOf os t) d mc.dmem (InRange (W K m) (stack + K)))
    (hdi : reg mc .rdi = ptrAt mc.dmem (sA d (selfOf m) i) + BitVec.ofNat 64 (24 * lenAt d (sA d (selfOf m) i)))
    (hdx : (reg mc .rdx).toNat = 24 * kOf os t) (hsp : rspOf mc = B m) (hw : WordsAt mc.dmem (B m) (ws m))
    (hq : Memcpy.Post mc m') : WordsAt m'.dmem (B m) (ws m) := by
  obtain ⟨g1, g2, g3, g4⟩ := geoW hK hp
  obtain ⟨rV, rL, rC, -, rN, -, -, -⟩ := hR
  obtain ⟨-, -, hso, -⟩ := hq
  rw [Memcpy.dst, Memcpy.len, hdi, hdx] at hso
  have mF := frame_ok hK hp ha.hx
  refine words_keep mF.2 hw hso fun q h1 h2 h => ?_
  obtain ⟨-, n2, -, -, n5⟩ := frame_off hK hp ha h1 h2
  rcases h with h | h
  · have hk0 : 0 < kOf os t := by unfold InRange at h; omega
    have hc : capAt mc.dmem (sA d (selfOf m) i) ≠ 0 := by have := rV.le; omega
    obtain ⟨-, -, -, o4, -, -⟩ := rV.own hc
    have o4' := o4
    unfold NoWrap at o4'
    have e1 : (ptrAt mc.dmem (sA d (selfOf m) i) + BitVec.ofNat 64 (24 * lenAt d (sA d (selfOf m) i))).toNat =
        (ptrAt mc.dmem (sA d (selfOf m) i)).toNat + 24 * lenAt d (sA d (selfOf m) i) := toNat_add_ofNat _ _ (by omega)
    have hin := inR_sub o4 (by unfold NoWrap; omega) (by omega) (by omega) h
    obtain ⟨u, hu, e⟩ := PushSiteKit.of_inRange hin
    rw [e] at n2 n5
    rw [rN u hu n2] at n5
    exact absurd n5 (by decide)
  · unfold Memcpy.zone at h
    rw [hsp] at h
    have hB : (B m - BitVec.ofNat 64 40).toNat = (rspOf m).toNat - 104 := by
      rw [toNat_below (by unfold B; omega)]
      unfold B
      omega
    rw [inRange_iff (by omega), hB] at h
    unfold B at h1
    omega

end

end

end X86.Pilot.STE
