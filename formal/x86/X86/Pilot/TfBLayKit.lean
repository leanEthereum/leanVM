module

public import X86.Pilot.TfBLayPre
public import X86.Pilot.TfBLayModel

/-!
# `transform_block`: through `layers`

What `layers`' frame (`Lay.InRuns`, `Lay.Fr`) misses: the frame words and the `Vec` (`lay_miss`); what it may change
is in `Fr` (`lay_fr`); the block after it is the top `g` layers' output (`blk104`, by `lay_tic`).
-/

namespace X86.Pilot.TfB

open X86 X86.Sym X86.Alloc X86.AllocModel X86.Pilot.MallocKit X86.Pilot.RustAllocKit X86.Code.F.Transform_block_d4d1c2fa
open X86.Cfg

@[expose] public section

section
variable [AllocModel] [XHostV]

/-- The machine at `layers`' call. -/
structure AtLay (m : MachineData) (v : BitVec 64) (d : MachineData) : Prop where
  rsp : rspOf d = Bm m + BitVec.ofNat 64 32
  rdi : d.regs.get64 .rdi = selfOf m
  rsi : d.regs.get64 .rsi = v
  rdx : d.regs.get64 .rdx = BitVec.ofNat 64 (cnt m)
  rcx : d.regs.get64 .rcx = BitVec.ofNat 64 (layOf m)
  r8 : d.regs.get64 .r8 = idxOf m
  vec : VecAt m v (cnt m) d
  k : Kept m.dmem d.dmem
  fs : SameOutside m.dmem d.dmem (fun q => FrS m q ∨ InRange v (16 * cnt m) q)
  df : d.df = m.df

omit [XHostV] in
theorem AtLay.n {m d : MachineData} {v : BitVec 64} (h : AtLay m v d) : Lay.nOf d = cnt m := by
  show (d.regs.get64 .rdx).toNat = _; rw [h.rdx]; exact toN (by have := cnt8 m; omega)

theorem AtLay.L {m d : MachineData} {v : BitVec 64} (hpre : Pre m) (h : AtLay m v d) : Lay.LOf d = subOf m := by
  have hsl := hpre.slot (j := 0) (Nat.two_pow_pos _)
  have := hpre.lenLt
  unfold Lay.LOf Lay.rl
  rw [show Lay.rsOf d = v from h.rsi]
  rw [(h.vec.sl 0 (Nat.two_pow_pos _)).2]
  exact toN (by omega)

omit [XHostV] in
theorem AtLay.rp {m d : MachineData} {v : BitVec 64} (h : AtLay m v d) {k : Nat} (hk : k < cnt m) :
    Lay.rp d k = blkAt m (subOf m * k) := by
  unfold Lay.rp; rw [show Lay.rsOf d = v from h.rsi]; exact (h.vec.sl k hk).1

theorem AtLay.W {m d : MachineData} {v : BitVec 64} (hpre : Pre m) (h : AtLay m v d) :
    (Lay.W d).toNat = (rspOf m).toNat - 144 - (stack + 192) := by
  have g := hpre.geo
  have gs := g.sp
  have gws := g.ws
  have hsp' : (rspOf d).toNat = (rspOf m).toNat - 144 := by
    rw [h.rsp, bm_sub m 32 (by omega) (by omega), toNat_below (by omega)]
  unfold Lay.W WR; rw [toNat_below (by rw [hsp']; omega), hsp']

theorem AtLay.chunk {m d : MachineData} {v : BitVec 64} (hpre : Pre m) (h : AtLay m v d) {k : Nat} (hk : k < cnt m) :
    (Lay.rp d k).toNat = (blkOf m).toNat + 8 * (subOf m * k) ∧ 8 * (subOf m * k) + 8 * subOf m ≤ 8 * lenOf m := by
  have := hpre.slot hk
  have := hpre.sub.2.2.2.2
  have hbN := hpre.bNw
  unfold NoWrap at hbN
  rw [h.rp hk]
  unfold blkAt
  exact ⟨toNat_add_ofNat _ _ (by omega), by omega⟩

/-- A run's byte is the block's. -/
theorem AtLay.runs {m d : MachineData} {v : BitVec 64} (hpre : Pre m) (h : AtLay m v d) {q : BitVec 64}
    (hq : Lay.InRuns d q) : InRange (blkOf m) (8 * lenOf m) q := by
  obtain ⟨k, hk, hq⟩ := hq
  rw [h.n] at hk
  rw [h.L hpre] at hq
  obtain ⟨e1, e2⟩ := h.chunk hpre hk
  have hbN := hpre.bNw
  have hsub := hpre.sub
  unfold NoWrap at hbN
  rw [inRange_iff (by omega), e1] at hq
  rw [inRange_iff hpre.bNw]
  omega

/-- `layers`' frame is in `Fr`. -/
theorem AtLay.fr {m d : MachineData} {v : BitVec 64} (hpre : Pre m) (h : AtLay m v d) {q : BitVec 64}
    (hq : Lay.InRuns d q ∨ Lay.Fr d q) : Fr m q := by
  have g := hpre.geo
  have gs := g.sp
  have gw := g.w
  have gws := g.ws
  have gt := g.top
  have hW := h.W hpre
  rcases hq with hq | hq | hq | hq
  · exact .inl (h.runs hpre hq)
  · exact .inr (.inr (.inr (.inl hq)))
  · exact .inr (.inr (.inl (inR_sub (hpre.wNw.mono (by unfold wN; omega)) (by unfold NoWrap; omega) (by omega)
      (by omega) hq)))
  · refine .inr (.inr (.inr (.inr ?_)))
    rcases e : m.dmem.get? q with _ | x
    · rfl
    · have := h.k q (by rw [e]; rfl)
      rw [hq] at this
      exact absurd this (by decide)

/-- A frame byte from 32 is outside `layers`' frame. -/
theorem AtLay.missB {m d : MachineData} {v : BitVec 64} (hpre : Pre m) (h : AtLay m v d) {o i : Nat} (ho : 32 ≤ o)
    (hi : o + i < 216) : ¬(Lay.InRuns d (Bm m + BitVec.ofNat 64 o + BitVec.ofNat 64 i) ∨
      Lay.Fr d (Bm m + BitVec.ofNat 64 o + BitVec.ofNat 64 i)) := by
  have g := hpre.geo
  have gs := g.sp
  have gb := g.b
  have gws := g.ws
  have gt := g.top
  have hW := h.W hpre
  obtain ⟨rM, rN, rG, rB, -⟩ := hpre.bm
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  rintro (hq | hq | hq | hq)
  · exact not_inRange_of_apart rB rN hpre.bNw hi (h.runs hpre hq)
  · exact not_inRange_of_apart rG rN base_nw hi hq
  · unfold NoWrap at rN
    rw [inRange_iff (by omega), toNat_add_ofNat _ _ (by omega)] at hq
    omega
  · have := (rM.of_kept h.k) _ hi
    rw [hq] at this
    exact absurd this (by decide)

/-- A byte of the `Vec` is outside `layers`' frame. -/
theorem AtLay.missV {m d : MachineData} {v : BitVec 64} (hpre : Pre m) (h : AtLay m v d) {i : Nat}
    (hi : i < 16 * cnt m) : ¬(Lay.InRuns d (v + BitVec.ofNat 64 i) ∨ Lay.Fr d (v + BitVec.ofNat 64 i)) := by
  have g := hpre.geo
  have gs := g.sp
  have gw := g.w
  have gws := g.ws
  have gt := g.top
  have hW := h.W hpre
  have hF := h.vec.fresh
  have hsl := hpre.slot (j := 0) (Nat.two_pow_pos _)
  have hs1 := hpre.sub.2.2.2.2
  have hc1 : 1 ≤ cnt m := Nat.two_pow_pos _
  have hBv : Apart (blkOf m) (8 * lenOf m) v (16 * cnt m) := apart_of_fresh hF.2.1 hF.1 hpre.bMap (by omega)
    (by omega)
  obtain ⟨kM, kN, -, -, -⟩ := hpre.win (b := Lay.W d) (k := stack + 192) (by omega) (by unfold wN; omega)
  have hWv : Apart (Lay.W d) (stack + 192) v (16 * cnt m) := apart_of_fresh hF.2.1 hF.1 kM (by omega) (by omega)
  rintro (hq | hq | hq | hq)
  · exact not_inRange_of_apart hBv.symm hF.1 hpre.bNw hi (h.runs hpre hq)
  · exact not_inRange_of_apart hF.2.2.2 hF.1 base_nw hi hq
  · exact not_inRange_of_apart hWv.symm hF.1 kN hi hq
  · have := (hF.2.2.1.of_kept (fun _ x => x)) i hi
    rw [hq] at this
    exact absurd this (by decide)

/-- The block at the call is the entry's. -/
theorem AtLay.blk {m d : MachineData} {v : BitVec 64} (hpre : Pre m) (h : AtLay m v d) {t : Nat}
    (ht : t < lenOf m) : X86.word d.dmem (blkAt m t) = X86.word m.dmem (blkAt m t) := by
  have g := hpre.geo
  have gw := g.w
  have gws := g.ws
  have hF := h.vec.fresh
  have hsl := hpre.slot (j := 0) (Nat.two_pow_pos _)
  have hs1 := hpre.sub.2.2.2.2
  have hc1 : 1 ≤ cnt m := Nat.two_pow_pos _
  have hBv : Apart (blkOf m) (8 * lenOf m) v (16 * cnt m) := apart_of_fresh hF.2.1 hF.1 hpre.bMap (by omega)
    (by omega)
  have hw : wsz m ≤ wN m := by unfold wN; omega
  refine h.fs.word fun i hi hq => ?_
  unfold blkAt at hq
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hq
  rcases hq with (hq | hq | hq) | hq
  · exact not_inRange_of_apart (hpre.bW.mono (Nat.le_refl _) hw) hpre.bNw (hpre.wNw.mono hw) (by omega) hq
  · exact not_inRange_of_apart hpre.bG hpre.bNw base_nw (by omega) hq
  · have := hpre.bMap _ (by omega : 8 * t + i < 8 * lenOf m)
    rw [hq] at this
    exact absurd this (by decide)
  · exact not_inRange_of_apart hBv hpre.bNw hF.1 (by omega) hq

/-- **The block after `layers`**: the top `g` layers' output. -/
theorem AtLay.blk104 {m d d' : MachineData} {v : BitVec 64} (hpre : Pre m) (h : AtLay m v d) (hr1 : 1 ≤ rOf m)
    (hout : ∀ k < Lay.nOf d, ∀ w < Lay.LOf d, X86.word d'.dmem (Lay.rp d k + BitVec.ofNat 64 (8 * w)) =
      Lay.outW d k w) : ∀ i < lenOf m, X86.word d'.dmem (blkAt m i) = F1 m i := by
  intro i hi
  have hsub := hpre.sub
  have hs1 := hsub.2.2.2.2
  have hg1 : 1 ≤ gOf m := by unfold gOf; omega
  have hg3 := gle3 m
  have hgr : gOf m ≤ rOf m := Nat.min_le_left _ _
  have hk : i / subOf m < cnt m := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [Nat.mul_comm, ← hsub.2.1]; exact hi)
  have hw : i % subOf m < subOf m := Nat.mod_lt _ (by omega)
  have hdm := Nat.div_add_mod i (subOf m)
  have hfr := fr_of_frS h.vec.fresh.2.1 h.fs
  have hgd : Lay.gOf d = gOf m := by unfold Lay.gOf; rw [h.n]; exact Nat.log2_two_pow
  have hly : Lay.layOf d = layOf m := by
    show (d.regs.get64 .rcx).toNat = _; rw [h.rcx]; exact toN (BitVec.isLt _)
  have hid : Lay.idxOf d = idxOf m := h.r8
  have e1 : blkAt m i = Lay.rp d (i / subOf m) + BitVec.ofNat 64 (8 * (i % subOf m)) := by
    rw [h.rp hk]
    unfold blkAt
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2
    omega
  rw [e1, hout _ (by rw [h.n]; exact hk) _ (by rw [h.L hpre]; exact hw)]
  unfold Lay.outW Lay.P
  rw [hgd, hly, hid]
  have hmem := Lay.preP_mem (tw := Lay.tw d) (lay := layOf m) (idx := idxOf m) (gOf m) (Nat.le_refl _)
  rw [Lay.colF_congr _ _ (fun k' => X86.word m.dmem (blkAt m (k' * subOf m + i % subOf m))) (2 ^ gOf m)
      (fun x hx => (hmem x hx).2) (fun k' hk' => ?_) _ hk,
    lay_tic (Lay.tw d) hg1 hg3 (layOf m) (idxOf m) (fun t => X86.word m.dmem (blkAt m t)) hk hw]
  · unfold F1
    rw [show i / subOf m * subOf m + i % subOf m = i by rw [Nat.mul_comm]; exact hdm]
    refine TransformCache.tic_tw _ _ _ _ _ (fun j hj x => ?_) _ _ _
    unfold Lay.tw tw
    rw [show Lay.selfOf d = selfOf m from h.rdi]
    exact TransformCache.twv_congr hfr (fun i hi => hpre.self.notFr hpre hi)
      (fun i hi => (hpre.rows j (by omega)).notFr hpre hi) x
  · have hk'' : k' < cnt m := hk'
    unfold Lay.v0
    rw [h.rp hk'']
    have e2 : blkAt m (subOf m * k') + BitVec.ofNat 64 (8 * (i % subOf m)) =
        blkAt m (k' * subOf m + i % subOf m) := by
      unfold blkAt
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_comm k']
      congr 2
      omega
    rw [e2]
    refine h.blk hpre ?_
    have := Nat.mul_le_mul_left (subOf m) (Nat.succ_le_of_lt hk'')
    rw [Nat.mul_succ, ← hsub.2.1] at this
    rw [Nat.mul_comm]
    omega

end

end

end X86.Pilot.TfB
