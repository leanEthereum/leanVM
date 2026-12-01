module

public import X86.Auto.RowsInv

/-!
# `PackFold::rows`: the callees' contracts at the calls

`transpose_bytes` of chunk `x / 1024` of the round's positions into the frame at 4192 (`tbPre`, `tbOut`), `map_sums`
of `bytes`' half `h` into `out`'s chunk (`msPre`, `msOut`), each from the caller's footprint and the call's RSP, 8
above the frame's base.
-/

namespace X86.Auto.Rows

open X86 X86.Sym X86.Cfg X86.Pilot X86.Pilot.VecBytes

@[expose] public section

section
variable [XHostV] {m : MachineData}

/-- `out` as the cuts' heap range. -/
theorem heapH {c : Cut2H} (hc : c.heap = [outH]) {k : Nat} {g : Nat → BitVec 64} {d : MachineData} (h : Args m g)
    (hpre : Pre m) : c.H k g d = [(outP m, 16 * outN m)] := by
  obtain ⟨-, -, h20, h21, -⟩ := h
  have h2 := hpre.oNw
  have h3 := hpre.oW
  have := toNat_lt (W m)
  unfold NoWrap Apart outN at *
  have hb : 16 * (g 21).toNat < 2 ^ 64 := by omega
  simp only [Cut2H.H, heapOf, hc, outH, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true]
  refine ⟨by simp only [ev_var, vars_envAt]; exact h20, ?_⟩
  rw [← h21]
  auto_ev
  auto_bv

/-- The bytes a callee reads, apart from the stack and `out`, are the entry's. -/
theorem same_ro (hpre : Pre m) {d : DataMem} (hf : SameOutside m.dmem d (Foot m 5288 (Ow m) [(outP m, 16 * outN m)]))
    {a : BitVec 64} {n : Nat} (hnw : NoWrap a n) (hw : Apart a n (W m) 11760) (ho : Apart a n (outP m) (16 * outN m))
    {i : Nat} (hi : i < n) : memByte d (a + BitVec.ofNat 64 i) = memByte m.dmem (a + BitVec.ofNat 64 i) :=
  MapSums.memByte_same hf (notFoot hpre hnw hw ho i hi)

/-- `transpose_bytes`' precondition: the rows at byte `x` of the block, the output at 4192 in the frame. -/
theorem tbPre (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (hf : SameOutside m.dmem d.dmem (Foot m 5288 (Ow m) [(outP m, 16 * outN m)])) (hdf : d.df = m.df)
    (hsp : rspOf d = FB m + BitVec.ofNat 64 8) {x : Nat} (hx : x + 1024 ≤ 102400)
    (hsi : d.regs.get64 .rsi = blkP m + BitVec.ofNat 64 x)
    (hdi : d.regs.get64 .rdi = FB m + BitVec.ofNat 64 4192) : TransposeBytes.Pre d := by
  have := r_nat hpre
  have := fb_nat hpre
  have := w_nat hpre
  have hbn := hpre.bNw
  unfold NoWrap at hbn
  have hr : (rspOf d).toNat = (rspOf m).toNat - 5280 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]; omega
  have hW : (TransposeBytes.W d).toNat = (rspOf m).toNat - 9584 := by
    unfold TransposeBytes.W
    rw [toNat_below (by omega)]
    omega
  have hO : (TransposeBytes.outOf d).toNat = (rspOf m).toNat - 1096 := by
    unfold TransposeBytes.outOf
    rw [hdi, toNat_add_ofNat _ _ (by omega)]
    omega
  have hR : Within (TransposeBytes.rowsOf d) 1024 (blkP m) 102400 := by
    unfold TransposeBytes.rowsOf Within
    rw [hsi, toNat_add_ofNat _ _ (by omega)]
    omega
  have hWw : Within (TransposeBytes.W d) 4312 (W m) 11760 := inStk hpre (by omega) (by omega)
  have hOw : Within (TransposeBytes.outOf d) 1024 (W m) 11760 := inStk hpre (by omega) (by omega)
  have hl1 : TransposeBytes.t1Bytes.length = 32 := rfl
  have hl2 : TransposeBytes.t2Bytes.length = 8 := rfl
  exact {
    sp := by omega
    wMap := (mapped_within hWw hpre.wNw hpre.wMap).of_kept hk
    wNw := nowrap_within hWw hpre.wNw
    rMap := (mapped_within hR hpre.bNw hpre.bMap).of_kept hk
    rNw := nowrap_within hR hpre.bNw
    oMap := (mapped_within hOw hpre.wNw hpre.wMap).of_kept hk
    oNw := nowrap_within hOw hpre.wNw
    rW := (apart_within hWw (apart_within hR hpre.bW).symm).symm
    oW := by unfold Apart; omega
    t1At := hpre.t1At.of_sameOutside hf fun i hi => notFoot hpre hpre.t1Nw hpre.t1W hpre.t1O i (hl1 ▸ hi)
    t1Nw := hpre.t1Nw
    t1Al := hpre.t1Al
    t1W := (apart_within hWw hpre.t1W.symm).symm
    t2At := hpre.t2At.of_sameOutside hf fun i hi => notFoot hpre hpre.t2Nw hpre.t2W hpre.t2O i (hl2 ▸ hi)
    t2Nw := hpre.t2Nw
    t2W := (apart_within hWw hpre.t2W.symm).symm
    t12 := hpre.t12
    df := hdf.trans hpre.df }

omit [XHostV] in
theorem addr_add (x : BitVec 64) (a b : Nat) :
    x + BitVec.ofNat 64 a + BitVec.ofNat 64 b = x + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- `transpose_bytes`' output: column `c`'s byte `b` is position `j + 16 k + b`'s byte `c`. -/
theorem tbOut (hpre : Pre m) {d d' : MachineData}
    (hf : SameOutside m.dmem d.dmem (Foot m 5288 (Ow m) [(outP m, 16 * outN m)])) {j k : Nat}
    (hjk : j + 16 * k + 16 ≤ 1600)
    (hsi : d.regs.get64 .rsi = blkP m + BitVec.ofNat 64 (64 * j + 1024 * k))
    (hdi : d.regs.get64 .rdi = FB m + BitVec.ofNat 64 4192) (hq : TransposeBytes.Post d d') :
    TOut m d'.dmem j k := by
  intro c hc b hb
  have e := hq.1 c hc b hb
  rw [show TransposeBytes.outOf d = _ from hdi, show TransposeBytes.rowsOf d = _ from hsi] at e
  simp only [addr_add] at e
  rw [show 4192 + 16 * c + b = 4192 + (16 * c + b) by omega, e,
    same_ro hpre hf hpre.bNw (apart_le hpre.bW (Nat.le_refl _))
    (apart_le hpre.bo (Nat.le_refl _)) (by omega)]
  unfold blkB
  congr 3
  omega

/-- `map_sums`' precondition: the maps `self`, `bytes`' half `h`, `out`'s chunk at position `j`. -/
theorem msPre (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (hf : SameOutside m.dmem d.dmem (Foot m 5288 (Ow m) [(outP m, 16 * outN m)])) (hdf : d.df = m.df)
    (hsp : rspOf d = FB m + BitVec.ofNat 64 8) {h j : Nat} (hh : h < 2) (hj : j + 64 ≤ 1600)
    (hdi : d.regs.get64 .rdi = selfP m) (hsi : d.regs.get64 .rsi = BitVec.ofNat 64 32)
    (hdx : d.regs.get64 .rdx = FB m + BitVec.ofNat 64 (64 + 2048 * h))
    (hcx : d.regs.get64 .rcx = BitVec.ofNat 64 (512 - 256 * h)) (h8 : d.regs.get64 .r8 = BitVec.ofNat 64 8)
    (h9 : d.regs.get64 .r9 = outP m + BitVec.ofNat 64 (16 * (1600 * h + j))) : MapSums.Pre d := by
  have := r_nat hpre
  have := fb_nat hpre
  have := w_nat hpre
  have hn := hpre.n
  have hon := hpre.oNw
  unfold NoWrap at hon
  have hr : (rspOf d).toNat = (rspOf m).toNat - 5280 := by rw [hsp, toNat_add_ofNat _ _ (by omega)]; omega
  have hF : (MapSums.Fb d).toNat = (rspOf m).toNat - 11752 := by
    unfold MapSums.Fb
    rw [toNat_below (by omega)]
    omega
  have hn32 : MapSums.nOf d = 32 := by unfold MapSums.nOf; rw [hsi]; rfl
  have hl : MapSums.lenOf d = 512 - 256 * h := by
    unfold MapSums.lenOf; rw [hcx]; show (512 - 256 * h) % 2 ^ 64 = _; omega
  have hs8 : MapSums.sOf d = 8 := by unfold MapSums.sOf; rw [h8]; rfl
  have hwa : (MapSums.wordsA d).toNat = (rspOf m).toNat - 5224 + 2048 * h := by
    unfold MapSums.wordsA
    rw [hdx, toNat_add_ofNat _ _ (by omega)]
    omega
  have hFw : Within (MapSums.Fb d) 6480 (W m) 11760 := inStk hpre (by omega) (by omega)
  have hWw : Within (MapSums.wordsA d) (8 * MapSums.lenOf d) (W m) 11760 := inStk hpre (by omega) (by rw [hl]; omega)
  have hOw : Within (MapSums.outA d) 1024 (outP m) (16 * outN m) := by
    unfold MapSums.outA Within
    rw [h9, toNat_add_ofNat _ _ (by omega)]
    omega
  have hM : MapSums.mapsA d = selfP m := hdi
  have hl1 : TransposeBytes.t1Bytes.length = 32 := rfl
  have hl2 : TransposeBytes.t2Bytes.length = 8 := rfl
  have hsW := hpre.sW
  have hoW := hpre.oW
  unfold Apart at hsW hoW
  exact {
    sp := by omega
    al := by have := hpre.al; omega
    fMap := (mapped_within hFw hpre.wNw hpre.wMap).of_kept hk
    fNw := nowrap_within hFw hpre.wNw
    mMap := by rw [hM, hn32]; exact hpre.sMap.of_kept hk
    mNw := by rw [hM, hn32]; exact hpre.sNw
    wMap := (mapped_within hWw hpre.wNw hpre.wMap).of_kept hk
    wNw := nowrap_within hWw hpre.wNw
    oMap := (mapped_within hOw hpre.oNw hpre.oMap).of_kept hk
    oNw := nowrap_within hOw hpre.oNw
    mF := by rw [hM, hn32]; unfold Apart; omega
    wF := by rw [hl]; unfold Apart; omega
    oF := (apart_within hFw (apart_within hOw hpre.oW).symm).symm
    mW := by rw [hM, hn32]; exact (apart_within hWw hpre.sW.symm).symm
    mO := by rw [hM, hn32]; exact (apart_within hOw hpre.so.symm).symm
    wO := (apart_within hOw (apart_within hWw hpre.oW.symm).symm).symm
    sPos := by rw [hs8]; omega
    s32 := by rw [hs8]; omega
    l32 := by rw [hl]; omega
    inb := by intro; rw [hs8, hn32, hl]; omega
    t1At := hpre.t1At.of_sameOutside hf fun i hi => notFoot hpre hpre.t1Nw hpre.t1W hpre.t1O i (hl1 ▸ hi)
    t1Nw := hpre.t1Nw
    t1Al := hpre.t1Al
    t1F := (apart_within hFw hpre.t1W.symm).symm
    t1O := (apart_within hOw hpre.t1O.symm).symm
    t2At := hpre.t2At.of_sameOutside hf fun i hi => notFoot hpre hpre.t2Nw hpre.t2W hpre.t2O i (hl2 ▸ hi)
    t2Nw := hpre.t2Nw
    t2F := (apart_within hFw hpre.t2W.symm).symm
    t2O := (apart_within hOw hpre.t2O.symm).symm
    t12 := hpre.t12
    df := hdf.trans hpre.df }

/-- `map_sums`' output: `out`'s rows `1600 h + j + n`, `n < 64`, folded. -/
theorem msOut (hpre : Pre m) {d d' : MachineData}
    (hf : SameOutside m.dmem d.dmem (Foot m 5288 (Ow m) [(outP m, 16 * outN m)])) {h j : Nat} (hh : h < 2)
    (hj : j + 64 ≤ 1600) (hdi : d.regs.get64 .rdi = selfP m) (hsi : d.regs.get64 .rsi = BitVec.ofNat 64 32)
    (hdx : d.regs.get64 .rdx = FB m + BitVec.ofNat 64 (64 + 2048 * h)) (h8 : d.regs.get64 .r8 = BitVec.ofNat 64 8)
    (h9 : d.regs.get64 .r9 = outP m + BitVec.ofNat 64 (16 * (1600 * h + j))) (hb : Bytes m d.dmem j 64)
    (hq : MapSums.Post d d') :
    ∀ n < 64, ∀ b < 16, memByte d'.dmem (outP m + BitVec.ofNat 64 (16 * (1600 * h + j + n) + b)) =
      foldB m (1600 * h + j + n) b := by
  intro n hn b hb'
  have e := hq.1 n hn b hb'
  rw [show MapSums.outA d = _ from h9, addr_add,
    show 16 * (1600 * h + j) + (16 * n + b) = 16 * (1600 * h + j + n) + b by
    omega, show MapSums.nOf d = 32 by unfold MapSums.nOf; rw [hsi]; rfl] at e
  rw [e]
  have key : ∀ q, MapSums.sumBit d 32 b n q = foldBit m (1600 * h + j + n) b q := by
    intro q
    unfold MapSums.sumBit foldBit
    rw [show (1600 * h + j + n) % 1600 = j + n by omega, show (1600 * h + j + n) / 1600 = h by omega]
    refine X86.Pilot.Gf2Affine.xorBits_congr fun t ht => ?_
    have hm : MapSums.matW d t b = matW m t b := by
      unfold MapSums.matW matW
      rw [show MapSums.mapsA d = selfP m from hdi]
      refine word_congr fun i hi => ?_
      rw [addr_add]
      exact hf _ (notFoot hpre hpre.sNw (apart_le hpre.sW (Nat.le_refl _)) (apart_le hpre.so (Nat.le_refl _)) _
        (by omega))
    have hs : MapSums.srcB d t n = blkB m (64 * (j + n) + 32 * h + t) := by
      unfold MapSums.srcB
      rw [show MapSums.wordsA d = _ from hdx, show MapSums.sOf d = 8 by unfold MapSums.sOf; rw [h8]; rfl, addr_add,
        show 64 + 2048 * h + (8 * 8 * t + n) = 64 + 64 * (32 * h + t) + n by omega, hb (32 * h + t) (by omega) n hn,
        show 64 * (j + n) + (32 * h + t) = 64 * (j + n) + 32 * h + t by omega]
    rw [hm, hs]
  unfold MapSums.sumByte foldB
  simp only [key]

end

end

end X86.Auto.Rows
