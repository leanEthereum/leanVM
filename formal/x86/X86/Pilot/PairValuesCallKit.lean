module

public import X86.Pilot.PairValuesStore
public import X86.Pilot.TransposeBytes
public import X86.Pilot.MapSums
public import X86.Spec.Bytes

/-!
# `keccak_gkr::table::pair_values` (`Table_pair_values`): the written path's calls

`transpose_bytes` of chunk `kq` of round `jj` (`tb_pre`, its writes `tb_wl`, its output `tb_tout`) and `map_sums` of
half `h` (`ms_pre`, `ms_wf`, its rows `ms_rows`), each called with RSP at `F0 + 24`; bytes of a read-only object
through a step (`ro_byte`), bytes of equal words (`byte_of_words`).
-/

namespace X86.Pilot.PairValuesCallKit

open X86.Sym X86.Pilot.PairValuesModel X86.Pilot.PairValuesDefs X86.Pilot.PairValuesKit X86.Pilot.PairValuesStore
open X86.Pilot.PairValuesCongr (word_keepW)
open X86.Pilot.Gf2Affine (xorBits affBit xorBits_congr)

@[expose] public section

theorem byte_of_words {d d' : DataMem} {a b : BitVec 64} (ha : Mapped d a 8) (hb : Mapped d' b 8)
    (h : word d a = word d' b) {j : Nat} (hj : j < 8) :
    VecBytes.memByte d (a + BitVec.ofNat 64 j) = VecBytes.memByte d' (b + BitVec.ofNat 64 j) := by
  unfold VecBytes.memByte
  rw [byteOf_word ha h hj, byteOf_word hb rfl hj]

section
variable [XHostV]

theorem ro_notWr {m : MachineData} (hpre : Pre m) {P : BitVec 64} {n : Nat} (hro : RO m P n) {o : Nat}
    (ho : o < n) : ¬Wr m (P + BitVec.ofNat 64 o) := by
  have on := hpre.oNw
  have kn := hpre.kNw
  have rn := hpre.rNw
  have hnw := hro.nw
  have h1 := hro.o
  have h2 := hro.k
  have h3 := hro.r
  unfold NoWrap at hnw on kn rn
  unfold Apart at h1 h2 h3
  have hP : (P + BitVec.ofNat 64 o).toNat = P.toNat + o := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  intro hw
  rcases hw with hw | hw | hw <;> unfold InRange at hw <;> rw [BitVec.toNat_sub, hP] at hw
  · omega
  · by_cases hz : 16 * rowsN m = 0
    · omega
    · omega
  · omega

theorem ro_byte {m : MachineData} (hpre : Pre m) {P : BitVec 64} {n : Nat} (hro : RO m P n) {d : DataMem}
    (hfr : SameOutside m.dmem d (Wr m)) {o : Nat} (ho : o < n) :
    VecBytes.memByte d (P + BitVec.ofNat 64 o) = VecBytes.memByte m.dmem (P + BitVec.ofNat 64 o) :=
  MapSums.memByte_same hfr (ro_notWr hpre hro ho)

theorem t1_eq : TransposeBytes.T1 = T1 := rfl
theorem t2_eq : TransposeBytes.T2 = T2 := rfl

theorem t1_at {m : MachineData} (hpre : Pre m) {d : DataMem} (hfr : SameOutside m.dmem d (Wr m)) :
    BytesAt d TransposeBytes.T1 TransposeBytes.t1Bytes :=
  fun i hi => (hfr _ (ro_notWr hpre hpre.t1 (lt_of_lt_of_eq hi rfl))).trans (hpre.t1At i hi)

theorem t2_at {m : MachineData} (hpre : Pre m) {d : DataMem} (hfr : SameOutside m.dmem d (Wr m)) :
    BytesAt d TransposeBytes.T2 TransposeBytes.t2Bytes :=
  fun i hi => (hfr _ (ro_notWr hpre hpre.t2 (lt_of_lt_of_eq hi rfl))).trans (hpre.t2At i hi)

/-! ## `transpose_bytes` -/

/-- **`transpose_bytes`' precondition** for chunk `kq` of round `jj`: the block's 1024 bytes from `4096 jj + 1024 kq`,
the output at frame 448. -/
theorem tb_pre {m : MachineData} (hpre : Pre m) (hw : IsWW m) {jj kq : Nat} (hj : jj < 25) (hq : kq < 4)
    {d : MachineData} (hk : Kept m.dmem d.dmem) (hfr : SameOutside m.dmem d.dmem (Wr m)) (hdf : d.df = false)
    (hsp : rspOf d = F0 m + BitVec.ofNat 64 24) (hdi : d.regs.get64 .rdi = FB m + BitVec.ofNat 64 448)
    (hsi : d.regs.get64 .rsi = blkP m + BitVec.ofNat 64 (4096 * jj + 1024 * kq)) : TransposeBytes.Pre d := by
  have hB := (hpre.wr hw.1 hw.2.1 hw.2.2).blk
  obtain ⟨g1, g2, -, g4, g5⟩ := geo hpre
  have hsp' := hpre.sp
  have hs : (rspOf d).toNat = (F0 m).toNat + 24 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]
  have hW : (TransposeBytes.W d).toNat = (F0 m).toNat - 4280 := by
    unfold TransposeBytes.W
    rw [BitVec.toNat_sub, hs, BitVec.toNat_ofNat]
    omega
  have bnw := hB.nw
  unfold NoWrap at bnw
  have hr : (TransposeBytes.rowsOf d).toNat = (blkP m).toNat + (4096 * jj + 1024 * kq) := by
    show (d.regs.get64 .rsi).toNat = _
    rw [hsi, toNat_add_ofNat _ _ (by omega)]
  have ho : (TransposeBytes.outOf d).toNat = (F0 m).toNat + 480 := by
    show (d.regs.get64 .rdi).toNat = _
    rw [hdi, toNat_add_ofNat _ _ (by omega)]
    omega
  have hgw : (Wb m).toNat ≤ (TransposeBytes.W d).toNat := by rw [hW]; omega
  have hgw' : (TransposeBytes.W d).toNat + 4312 ≤ (Wb m).toNat + 12248 := by rw [hW]; omega
  refine ⟨by rw [hs]; omega, (part_ok hpre.kMap hpre.kNw hk hgw hgw').1, (part_ok hpre.kMap hpre.kNw hk hgw hgw').2,
    ?_, ?_, ?_, ?_, ?_, ?_, t1_at hpre hfr, hpre.t1.nw, hpre.t1Al, ?_, t2_at hpre hfr, hpre.t2.nw, ?_, hpre.t12, hdf⟩
  · show Mapped d.dmem (d.regs.get64 .rsi) 1024
    rw [hsi]
    exact (hB.part hk (o := 4096 * jj + 1024 * kq) (n' := 1024) (by omega) (by decide)).1
  · show NoWrap (d.regs.get64 .rsi) 1024
    rw [hsi]
    exact (hB.part hk (o := 4096 * jj + 1024 * kq) (n' := 1024) (by omega) (by decide)).2
  · show Mapped d.dmem (d.regs.get64 .rdi) 1024
    rw [hdi, ← f0_ptr]
    exact (f0_map hpre hk).1.shift (by decide)
  · show NoWrap (d.regs.get64 .rdi) 1024
    rw [hdi, ← f0_ptr]
    exact (f0_map hpre hk).2.shift (by decide) (by decide)
  · exact apart_sub hB.k (by rw [hr]; omega) (by rw [hr]; omega) hgw hgw'
  · unfold Apart
    rw [ho, hW]
    omega
  · exact apart_sub hpre.t1.k (Nat.le_refl _) (Nat.le_refl _) hgw hgw'
  · exact apart_sub hpre.t2.k (Nat.le_refl _) (Nat.le_refl _) hgw hgw'

/-- **`transpose_bytes`' writes** are on our stack. -/
theorem tb_wl {m : MachineData} (hpre : Pre m) {d : MachineData} (hsp : rspOf d = F0 m + BitVec.ofNat 64 24)
    (hdi : d.regs.get64 .rdi = FB m + BitVec.ofNat 64 448) {p : BitVec 64}
    (h : InRange (TransposeBytes.outOf d) 1024 p ∨ InRange (TransposeBytes.W d) 4304 p) : Wl m p := by
  obtain ⟨g1, g2, -, g4, g5⟩ := geo hpre
  have hsp' := hpre.sp
  have hs : (rspOf d).toNat = (F0 m).toNat + 24 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]
  have hW : (TransposeBytes.W d).toNat = (F0 m).toNat - 4280 := by
    unfold TransposeBytes.W
    rw [BitVec.toNat_sub, hs, BitVec.toNat_ofNat]
    omega
  rcases h with h | h
  · exact range_wl hpre (lo := 448) (n := 1024) (by decide) (by rw [← hdi]; exact h)
  · rw [inRange_iff (by omega), hW] at h
    exact ⟨by omega, by omega⟩

/-- **`transpose_bytes`' output**: chunk `kq`'s columns. -/
theorem tb_tout {m : MachineData} (hpre : Pre m) (hw : IsWW m) {jj kq : Nat} (hj : jj < 25) (hq : kq < 4)
    {d d2 : MachineData} (hfr : SameOutside m.dmem d.dmem (Wr m))
    (hdi : d.regs.get64 .rdi = FB m + BitVec.ofNat 64 448)
    (hsi : d.regs.get64 .rsi = blkP m + BitVec.ofNat 64 (4096 * jj + 1024 * kq)) (hq' : TransposeBytes.Post d d2) :
    TOut m d2.dmem jj kq := by
  have hB := (hpre.wr hw.1 hw.2.1 hw.2.2).blk
  intro t ht b hb
  have h := hq'.1 t ht b hb
  rw [show TransposeBytes.outOf d = FB m + BitVec.ofNat 64 448 from hdi,
    show TransposeBytes.rowsOf d = blkP m + BitVec.ofNat 64 (4096 * jj + 1024 * kq) from hsi,
    BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add] at h
  rw [show 448 + 16 * t + b = 448 + (16 * t + b) by omega, h, ro_byte hpre hB hfr (by omega)]
  unfold blkB
  rw [show 4096 * jj + 1024 * kq + (64 * b + t) = 64 * (64 * jj + 16 * kq + b) + t by omega]

/-! ## `map_sums` -/

/-- **`map_sums`' precondition** for half `h` of round `jj`: the maps, the bytes from `bytes[32 h]`, the rows from
`1600 h + 64 jj`. -/
theorem ms_pre {m : MachineData} (hpre : Pre m) (hw : IsWW m) {jj h : Nat} (hj : jj < 25) (hh : h < 2)
    {d : MachineData} (hk : Kept m.dmem d.dmem) (hfr : SameOutside m.dmem d.dmem (Wr m)) (hdf : d.df = false)
    (hsp : rspOf d = F0 m + BitVec.ofNat 64 24) (hdi : d.regs.get64 .rdi = foldP m)
    (hsi : (d.regs.get64 .rsi).toNat = 32) (hdx : d.regs.get64 .rdx = FB m + BitVec.ofNat 64 (1504 + 2048 * h))
    (hcx : (d.regs.get64 .rcx).toNat = 512 - 256 * h) (h8 : (d.regs.get64 .r8).toNat = 8)
    (h9 : d.regs.get64 .r9 = rowsP m + BitVec.ofNat 64 (16 * (1600 * h + 64 * jj))) : MapSums.Pre d := by
  have hW := hpre.wit hw.1
  have hF := hW.fold
  have hR := (hpre.wr hw.1 hw.2.1 hw.2.2).rows
  obtain ⟨g1, g2, -, g4, g5⟩ := geo hpre
  have hsp' := hpre.sp
  have hal := f0_al hpre
  have hs : (rspOf d).toNat = (F0 m).toNat + 24 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]
  have hFb : (MapSums.Fb d).toNat = (F0 m).toNat - 6448 := by
    unfold MapSums.Fb
    rw [BitVec.toNat_sub, hs, BitVec.toNat_ofNat]
    omega
  have hn : MapSums.nOf d = 32 := hsi
  have hl : MapSums.lenOf d = 512 - 256 * h := hcx
  have hso : MapSums.sOf d = 8 := h8
  have hm : MapSums.mapsA d = foldP m := hdi
  have hwa : MapSums.wordsA d = FB m + BitVec.ofNat 64 (1504 + 2048 * h) := hdx
  have hoa : MapSums.outA d = rowsP m + BitVec.ofNat 64 (16 * (1600 * h + 64 * jj)) := h9
  have rn := hpre.rNw
  have fnw := hF.nw
  unfold NoWrap at rn fnw
  have hwn : (FB m + BitVec.ofNat 64 (1504 + 2048 * h)).toNat = (F0 m).toNat + (1536 + 2048 * h) := by
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  have hon : (rowsP m + BitVec.ofNat 64 (16 * (1600 * h + 64 * jj))).toNat =
      (rowsP m).toNat + 16 * (1600 * h + 64 * jj) := toNat_add_ofNat _ _ (by omega)
  have hgw : (Wb m).toNat ≤ (MapSums.Fb d).toNat := by rw [hFb]; omega
  have hgw' : (MapSums.Fb d).toNat + 6480 ≤ (Wb m).toNat + 12248 := by rw [hFb]; omega
  have hfw : (Wb m).toNat ≤ (F0 m).toNat ∧ (F0 m).toNat + 5664 ≤ (Wb m).toNat + 12248 := by omega
  refine ⟨by rw [hs]; omega, by rw [hs]; omega, (part_ok hpre.kMap hpre.kNw hk hgw hgw').1,
    (part_ok hpre.kMap hpre.kNw hk hgw hgw').2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [hso]; decide, by rw [hso]; decide, by rw [hl]; omega, fun _ => by rw [hso, hn, hl]; omega,
    t1_at hpre hfr, hpre.t1.nw, hpre.t1Al, ?_, ?_, t2_at hpre hfr, hpre.t2.nw, ?_, ?_, hpre.t12, hdf⟩
  · rw [hm, hn]; exact (hF.part0 hk (n' := 4096) (by decide) (by decide)).1
  · rw [hm, hn]; exact (hF.part0 hk (n' := 4096) (by decide) (by decide)).2
  · rw [hwa, hl, ← f0_ptr]; exact (f0_map hpre hk).1.shift (by omega)
  · rw [hwa, hl, ← f0_ptr]; exact (f0_map hpre hk).2.shift (by omega) (by omega)
  · rw [hoa]; exact (hpre.rMap.shift (o := 16 * (1600 * h + 64 * jj)) (n' := 1024) (by omega)).of_kept hk
  · rw [hoa]; exact hpre.rNw.shift (o := 16 * (1600 * h + 64 * jj)) (n' := 1024) (by omega) (by decide)
  · rw [hm, hn]; exact apart_sub hF.k (Nat.le_refl _) (by omega) hgw hgw'
  · rw [hwa, hl]; unfold Apart; rw [hwn, hFb]; omega
  · rw [hoa]; exact apart_sub hpre.rK (by rw [hon]; omega) (by rw [hon]; omega) hgw hgw'
  · rw [hm, hn, hwa, hl]; exact apart_sub hF.k (Nat.le_refl _) (by omega) (by rw [hwn]; omega) (by rw [hwn]; omega)
  · rw [hm, hn, hoa]; exact apart_sub hF.r (Nat.le_refl _) (by omega) (by rw [hon]; omega) (by rw [hon]; omega)
  · rw [hwa, hl, hoa]; have rk := hpre.rK; unfold Apart at rk ⊢; rw [hwn, hon]; omega
  · exact apart_sub hpre.t1.k (Nat.le_refl _) (Nat.le_refl _) hgw hgw'
  · rw [hoa]; exact apart_sub hpre.t1.r (Nat.le_refl _) (Nat.le_refl _) (by rw [hon]; omega) (by rw [hon]; omega)
  · exact apart_sub hpre.t2.k (Nat.le_refl _) (Nat.le_refl _) hgw hgw'
  · rw [hoa]; exact apart_sub hpre.t2.r (Nat.le_refl _) (Nat.le_refl _) (by rw [hon]; omega) (by rw [hon]; omega)

/-- **`map_sums`' writes**: its frame on our stack, its output in the rows. -/
theorem ms_wf {m : MachineData} (hpre : Pre m) (hw : IsWW m) {jj h : Nat} (hj : jj < 25) (hh : h < 2)
    {d : MachineData} (hsp : rspOf d = F0 m + BitVec.ofNat 64 24)
    (h9 : d.regs.get64 .r9 = rowsP m + BitVec.ofNat 64 (16 * (1600 * h + 64 * jj))) {p : BitVec 64}
    (hp : InRange (MapSums.Fb d) 6472 p ∨ InRange (MapSums.outA d) 1024 p) : Wf m p := by
  have hR := (hpre.wr hw.1 hw.2.1 hw.2.2).rows
  obtain ⟨g1, g2, -, g4, g5⟩ := geo hpre
  have hsp' := hpre.sp
  have hs : (rspOf d).toNat = (F0 m).toNat + 24 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]
  have hFb : (MapSums.Fb d).toNat = (F0 m).toNat - 6448 := by
    unfold MapSums.Fb
    rw [BitVec.toNat_sub, hs, BitVec.toNat_ofNat]
    omega
  have rn := hpre.rNw
  unfold NoWrap at rn
  have hon : (rowsP m + BitVec.ofNat 64 (16 * (1600 * h + 64 * jj))).toNat =
      (rowsP m).toNat + 16 * (1600 * h + 64 * jj) := toNat_add_ofNat _ _ (by omega)
  rcases hp with hp | hp
  · rw [inRange_iff (by omega), hFb] at hp
    exact .inl ⟨by omega, by omega⟩
  · rw [show MapSums.outA d = _ from h9, inRange_iff (by rw [hon]; omega), hon] at hp
    refine .inr (.inr ?_)
    rw [inRange_iff hpre.rNw]
    omega

/-- **`map_sums`' rows**: half `h`'s positions `64 jj` to `64 jj + 64`, folded. -/
theorem ms_rows {m : MachineData} (hpre : Pre m) (hw : IsWW m) {jj h : Nat} (hj : jj < 25) (hh : h < 2)
    {d d' : MachineData} (hfr : SameOutside m.dmem d.dmem (Wr m)) (hdi : d.regs.get64 .rdi = foldP m)
    (hsi : (d.regs.get64 .rsi).toNat = 32) (hdx : d.regs.get64 .rdx = FB m + BitVec.ofNat 64 (1504 + 2048 * h))
    (h8 : (d.regs.get64 .r8).toNat = 8)
    (h9 : d.regs.get64 .r9 = rowsP m + BitVec.ofNat 64 (16 * (1600 * h + 64 * jj)))
    (hb : BytesF m d.dmem jj 64) (hq : MapSums.Post d d') :
    ∀ x < 64, ∀ b < 16, VecBytes.memByte d'.dmem (rowsP m + BitVec.ofNat 64 (16 * (1600 * h + 64 * jj + x) + b)) =
      foldB m (1600 * h + 64 * jj + x) b := by
  have hF := (hpre.wit hw.1).fold
  intro x hx b hb'
  have e := hq.1 x hx b hb'
  rw [show MapSums.outA d = _ from h9, BitVec.add_assoc, ← BitVec.ofNat_add,
    show 16 * (1600 * h + 64 * jj) + (16 * x + b) = 16 * (1600 * h + 64 * jj + x) + b by omega,
    show MapSums.nOf d = 32 from hsi] at e
  rw [e]
  have key : ∀ q, MapSums.sumBit d 32 b x q = foldBit m (1600 * h + 64 * jj + x) b q := by
    intro q
    unfold MapSums.sumBit foldBit
    rw [show (1600 * h + 64 * jj + x) % 1600 = 64 * jj + x by omega,
      show (1600 * h + 64 * jj + x) / 1600 = h by omega]
    refine xorBits_congr fun t ht => ?_
    have hm : MapSums.matW d t b = matW m t b := by
      unfold MapSums.matW matW
      rw [show MapSums.mapsA d = foldP m from hdi]
      exact word_keepW hfr hpre hF (by omega)
    have hs : MapSums.srcB d t x = blkB m (64 * (64 * jj + x) + 32 * h + t) := by
      unfold MapSums.srcB
      rw [show MapSums.wordsA d = _ from hdx, show MapSums.sOf d = 8 from h8, BitVec.add_assoc, ← BitVec.ofNat_add,
        show 1504 + 2048 * h + (8 * 8 * t + x) = 1504 + 64 * (32 * h + t) + x by omega,
        hb (32 * h + t) (by omega) x hx, show 64 * (64 * jj + x) + (32 * h + t) = 64 * (64 * jj + x) + 32 * h + t by
          omega]
    rw [hm, hs]
  unfold MapSums.sumByte foldB
  simp only [key]

end

end

end X86.Pilot.PairValuesCallKit
