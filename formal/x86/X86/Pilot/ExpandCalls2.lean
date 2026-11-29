module

public import X86.Pilot.ExpandGeo

/-!
# `constraints::expand`'s pool task (`New_call_23`): the callees

`Acc8::reduce` into item `v`'s words (`redStep`), `mul_base_unreduced` of a term (`mbuStep`), `partial::<F64>` of a
block past the rows (`partGet`), each from the frame's facts at its call. Also `AtM2`: `AtM` without R14, which only
the `partial` path sets. (The fixed copy of `ExpandCalls`' draft.)
-/

namespace X86.Pilot.ExpandCalls2

open X86.Sym X86.Pilot.ExpandWalks X86.Pilot.ExpandModel X86.Pilot.ExpandInv X86.Pilot.ExpandGeo
open X86.Pilot.ReduceMap (red64)

@[expose] public section

theorem word_of_li {d : DataMem} {a x : BitVec 64} (h : Mem.loadInt d a 8 = some (x.toNat : Int)) : word d a = x := by
  unfold word
  rw [h, Option.getD_some, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem fb_off (m : MachineData) (a b : Nat) :
    FB m + BitVec.ofNat 64 a + BitVec.ofNat 64 b = FB m + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A callee's writes: the red zone and the return slot, or from the block's words up. -/
def CW (m : MachineData) (p : BitVec 64) : Prop :=
  ((FB m).toNat + 24 ≤ p.toNat ∧ p.toNat < (FB m).toNat + 96) ∨
    ((FB m).toNat + 160 ≤ p.toNat ∧ p.toNat < (FB m).toNat + 896)

/-- `partial`'s writes: its red zone, the block's eight words. -/
def PW (m : MachineData) (p : BitVec 64) : Prop :=
  ((FB m).toNat + 24 ≤ p.toNat ∧ p.toNat < (FB m).toNat + 88) ∨
    ((FB m).toNat + 160 ≤ p.toNat ∧ p.toNat < (FB m).toNat + 224)

theorem pw_cw {m : MachineData} {p : BitVec 64} (h : PW m p) : CW m p := by
  unfold PW at h; unfold CW; omega

theorem cw_lw {m : MachineData} {p : BitVec 64} (h : CW m p) : LW m p := by
  unfold CW at h; unfold LW; omega

section
variable [Host]

/-- A byte of a frame range, as a number. -/
theorem inF {m : MachineData} (hpre : Pre m) {o n : Nat} (h : o + n ≤ 896) {p : BitVec 64}
    (hp : InRange (FB m + BitVec.ofNat 64 o) n p) : (FB m).toNat + o ≤ p.toNat ∧ p.toNat < (FB m).toNat + o + n := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  have := (rspOf m).isLt
  rw [inRange_iff (by rw [fb_add hpre (by omega)]; omega), fb_add hpre (by omega)] at hp
  omega

theorem tw_keep {m : MachineData} (hpre : Pre m) {v t : Nat} {st st' : MachineState} (h : TW m v t st)
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ p, X p → CW m p)
    (h12 : st'.data.regs.get64 .r12 = st.data.regs.get64 .r12)
    (h13 : st'.data.regs.get64 .r13 = st.data.regs.get64 .r13)
    (h15 : st'.data.regs.get64 .r15 = st.data.regs.get64 .r15) : TW m v t st' :=
  ⟨h.even, h.tl, (keepF hpre hf (by decide) fun p hp => by have := hX p hp; unfold CW at this; omega).trans h.w96,
    (keepF hpre hf (by decide) fun p hp => by have := hX p hp; unfold CW at this; omega).trans h.w152,
    h12.trans h.r12, h13.trans h.r13, h15.trans h.r15⟩

theorem tw_call {m : MachineData} (hpre : Pre m) {v t : Nat} {st st' : MachineState} (h : TW m v t st)
    {X : BitVec 64 → Prop} (hf : SameOutside st.data.dmem st'.data.dmem X) (hX : ∀ p, X p → CW m p)
    (hsv : Saved st.data st'.data) : TW m v t st' :=
  tw_keep hpre h hf hX (hsv.1 .r12 rfl) (hsv.1 .r13 rfl) (hsv.1 .r15 rfl)

theorem spill_keep {m : MachineData} (hpre : Pre m) {v t : Nat} {d d' : DataMem} (h : Spill m v t d)
    {X : BitVec 64 → Prop} (hf : SameOutside d d' X)
    (hX : ∀ p, X p → p.toNat < (FB m).toNat + 416 ∨ (FB m).toNat + 800 ≤ p.toNat) : Spill m v t d' :=
  ⟨fun j hj => (keepF hpre hf (by omega) fun p hp => by have := hX p hp; omega).trans (h.bc j hj),
    fun w hw => (keepF hpre hf (by omega) fun p hp => by have := hX p hp; omega).trans (h.acc w hw)⟩

/-- Back from `mul_base_unreduced` (`AtM` but R14, which only the `partial` path sets). -/
structure AtM2 (k : Nat) (m : MachineData) (v t : Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 109)
  ge : sOf m ≤ v
  lt : v < eOf m
  tw : TW m v t st
  out : ∀ w < 32, fwd m st.data.dmem (160 + 8 * w) = termOut m (linOf m (cOf m v)) (bOf m v) t w
  spill : Spill m v t st.data.dmem
  base : Base m v st

/-! ## `Acc8::reduce` -/

theorem redPre {m : MachineData} (hpre : Pre m) {v : Nat} (hv : v ≤ eOf m) {d : MachineData}
    (hk : Kept m.dmem d.dmem) (hf : SameOutside m.dmem d.dmem (Fr m v))
    (ha : AccReduce.accOf d = FB m + BitVec.ofNat 64 160)
    (ho : AccReduce.outOf d = FB m + BitVec.ofNat 64 416) (hsp : rspOf d = FB m + BitVec.ofNat 64 88) :
    AccReduce.Pre d := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  have hS := sep hpre
  have tT := hS.tT
  have oT := hS.oT
  have t0' := hpre.tNw
  unfold Apart at tT
  unfold NoWrap at t0'
  have eA := fb_add hpre (o := 160) (by decide)
  have eO := fb_add hpre (o := 416) (by decide)
  have eK := fb_add hpre (o := 88) (by decide)
  have ht : ∀ o, o + 8 ≤ 16 → word d.dmem (AccReduce.T + BitVec.ofNat 64 o) =
      word m.dmem (AccReduce.T + BitVec.ofNat 64 o) := fun o ho =>
    keepIn hpre hv hf hpre.tNw (Apart.symm hS.tT) (Apart.symm hS.oT) ho
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hpre.tMap.of_kept hk, hpre.tNw, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha]; exact (mapF hpre hk (by decide)).1
  · rw [ha]; exact (mapF hpre hk (by decide)).2
  · rw [ho]; exact (mapF hpre hk (by decide)).1
  · rw [ho]; exact (mapF hpre hk (by decide)).2
  · rw [hsp]; exact (mapF hpre hk (by decide)).1
  · rw [hsp]; exact (mapF hpre hk (by decide)).2
  · have := ht 0 (by decide)
    rw [BitVec.add_zero] at this
    rw [this]; exact hpre.t0
  · rw [ht 8 (by decide)]; exact hpre.t1
  · rw [ha, eA]; omega
  · rw [ho, eO]; omega
  · rw [ha, ho]; unfold Apart; rw [eA, eO]; omega
  · rw [ha, hsp]; unfold Apart; rw [eA, eK]; omega
  · rw [ha]; unfold Apart; rw [eA]; omega
  · rw [ho, hsp]; unfold Apart; rw [eO, eK]; omega
  · rw [ho]; unfold Apart; rw [eO]; omega
  · rw [hsp]; unfold Apart; rw [eK]; omega

omit [Host] in
/-- An even column's item: the reduced dot. -/
theorem expandW_even {m : MachineData} {v w : Nat} (h : cOf m v % 2 = 0) :
    expandW m v w = red64 (dotW m (linOf m (cOf m v)) (bOf m v) (w / 2) (w % 2) 0)
      (dotW m (linOf m (cOf m v)) (bOf m v) (w / 2) (w % 2) 1) := by
  unfold cOf at h
  unfold expandW
  simp only [show ¬(v % widthOf m % 2 = 1) by omega, ↓reduceIte]
  rfl

/-- **`reduce` of the accumulators after every term**: item `v`'s words at 416. -/
theorem redStep {k : Nat} (hred : Spec (Labels.label redL) AccReduce.Pre AccReduce.Post) {m : MachineData}
    (hpre : Pre m) {v : Nat} {env : Env} {st1 : MachineState} (hpc1 : Stop.Ok env k st1 (.call redL 208))
    (g1 : sOf m ≤ v) (g2 : v < eOf m) (hB : BaseC m v st1) (hev : cOf m v % 2 = 0)
    (h96 : fwd m st1.data.dmem 96 = BitVec.ofNat 64 v) (h12 : st1.data.regs.get64 .r12 = m.regs.get64 .rdx)
    (hsp : rspOf st1.data = FB m + BitVec.ofNat 64 88) (hsi : st1.data.regs.get64 .rsi = FB m + BitVec.ofNat 64 160)
    (hdi : st1.data.regs.get64 .rdi = FB m + BitVec.ofNat 64 416)
    (hacc : ∀ j < 32, fwd m st1.data.dmem (160 + 8 * j) =
      accW m (linOf m (cOf m v)) (bOf m v) (linOf m (cOf m v)).2 j) :
    Eventually (step1 Host.exe) (AtR k m v) st1 := by
  refine call_leaf hpc1 hred (redPre hpre (Nat.le_of_lt g2) hB.fix.kept hB.frame hsi hdi hsp)
    fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hout, hf, hsv⟩ := hQ
  have hX : ∀ p, InRange (AccReduce.outOf st1.data) 128 p → CW m p := fun p hp => by
    unfold AccReduce.outOf at hp
    rw [hdi] at hp
    have := inF hpre (o := 416) (n := 128) (by decide) hp
    unfold CW; omega
  refine ⟨hpc2, g1, g2, ?_, fun w hw => ?_, (hsv.1 .r12 rfl).trans h12,
    (basec_call hpre (Nat.le_of_lt g2) hB hf (fun p hp => cw_lw (hX p hp)) hsv).base
      (hsp2.trans (by rw [hsp, BitVec.add_assoc]; rfl))⟩
  · exact (keepF hpre hf (by decide) fun p hp => by have := hX p hp; unfold CW at this; omega).trans h96
  · have h0 := hout (w / 2) (by omega) (w % 2) (by omega)
    unfold AccReduce.outOf at h0
    rw [hdi, fb_off, show 416 + (16 * (w / 2) + 8 * (w % 2)) = 416 + 8 * w by omega] at h0
    unfold fwd
    rw [h0, expandW_even hev]
    have hw : ∀ h < 2, AccReduce.accW st1.data (w / 2) (w % 2) h =
        dotW m (linOf m (cOf m v)) (bOf m v) (w / 2) (w % 2) h := fun h hh => by
      rw [dotW_eq _ _ _ _ _ _ (by omega) hh, ← hacc _ (by omega)]
      unfold AccReduce.accW AccReduce.accOf fwd
      rw [hsi, fb_off]
      congr 3
      omega
    rw [hw 0 (by decide), hw 1 (by decide)]

/-! ## `mul_base_unreduced` -/

theorem mbuPre {m : MachineData} (hpre : Pre m) {d : MachineData} (hk : Kept m.dmem d.dmem)
    (hsi : d.regs.get64 .rsi = FB m + BitVec.ofNat 64 416) (hdi : d.regs.get64 .rdi = FB m + BitVec.ofNat 64 160)
    (hsp : rspOf d = FB m + BitVec.ofNat 64 88) : MulBaseUnreduced.Pre d := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  have eA := fb_add hpre (o := 416) (by decide)
  have eO := fb_add hpre (o := 160) (by decide)
  have eK := fb_add hpre (o := 88) (by decide)
  unfold MulBaseUnreduced.Pre
  simp only [reg]
  rw [hsi, hdi, hsp]
  refine ⟨(mapF hpre hk (by decide)).1, (mapF hpre hk (by decide)).2, by rw [eA]; omega,
    (mapF hpre hk (by decide)).1, (mapF hpre hk (by decide)).2, by rw [eO]; omega,
    (mapF hpre hk (by decide)).1, (mapF hpre hk (by decide)).2, ?_, ?_, ?_⟩ <;> unfold Apart
  · rw [eA, eO]; omega
  · rw [eA, eK]; omega
  · rw [eO, eK]; omega

omit [Host] in
theorem termOut_eq (m : MachineData) (L : BitVec 64 × Nat) (b t w : Nat) :
    termOut m L b t w =
      (BitVec.clmul (termW m L t (w / 4 % 2)) (ld m (termCol m L t) b (2 * (w / 8) + w / 2 % 2))).extractLsb'
      (64 * (w % 2)) 64 := rfl

/-- **`mul_base_unreduced` of term `t`**: the broadcast weight times the block's words, at 160. -/
theorem mbuStep {k : Nat} (hmbu : Spec (Labels.label mbuL) MulBaseUnreduced.Pre MbuFrame.PostS) {m : MachineData}
    (hpre : Pre m) {v t : Nat} {env : Env} {st1 : MachineState} (hpc1 : Stop.Ok env k st1 (.call mbuL 109))
    (g1 : sOf m ≤ v) (g2 : v < eOf m) (hB : BaseC m v st1) (htw : TW m v t st1) (hsp : Spill m v t st1.data.dmem)
    (hrsp : rspOf st1.data = FB m + BitVec.ofNat 64 88) (hsi : st1.data.regs.get64 .rsi = FB m + BitVec.ofNat 64 416)
    (hdi : st1.data.regs.get64 .rdi = FB m + BitVec.ofNat 64 160)
    (hfa : ∀ e < 8, MulBaseUnreduced.factor st1.data e = ld m (termCol m (linOf m (cOf m v)) t) (bOf m v) e) :
    Eventually (step1 Host.exe) (AtM2 k m v t) st1 := by
  refine call_leaf hpc1 hmbu (mbuPre hpre hB.fix.kept hsi hdi hrsp) fun st2 hpc2 hsp2 hQ => .done _ ?_
  obtain ⟨hout, hf, hsv⟩ := hQ
  have hY : ∀ p, InRange (reg st1.data .rdi) 256 p → (FB m).toNat + 160 ≤ p.toNat ∧ p.toNat < (FB m).toNat + 416 :=
    fun p hp => by
      simp only [reg] at hp
      rw [hdi] at hp
      have := inF hpre (o := 160) (n := 256) (by decide) hp
      omega
  have hX : ∀ p, InRange (reg st1.data .rdi) 256 p → CW m p := fun p hp => by
    have := hY p hp
    unfold CW; omega
  refine ⟨hpc2, g1, g2, tw_call hpre htw hf hX hsv, fun w hw => ?_,
    spill_keep hpre hsp hf fun p hp => by have := hY p hp; omega,
    (basec_call hpre (Nat.le_of_lt g2) hB hf (fun p hp => cw_lw (hX p hp)) hsv).base
      (hsp2.trans (by rw [hrsp, BitVec.add_assoc]; rfl))⟩
  have h0 := word_of_li (hout w hw)
  simp only [reg] at h0
  rw [hdi, fb_off] at h0
  unfold fwd
  rw [h0, termOut_eq]
  unfold MulBaseUnreduced.outWord
  simp only [reg]
  rw [hsi, fb_off, hfa _ (by omega)]
  have hb := hsp.bc (2 * (2 * (w / 8) + w / 2 % 2) + w / 4 % 2) (by omega)
  unfold fwd at hb
  rw [hb, show (2 * (2 * (w / 8) + w / 2 % 2) + w / 4 % 2) % 2 = w / 4 % 2 by omega]

/-! ## `partial::<F64>` -/

omit [Host] in
theorem mul8w (b : Nat) : BitVec.ofNat 64 (8 * b) * 8#64 = BitVec.ofNat 64 (64 * b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mod_mul_mod, show 8 * b * 8 = 64 * b by omega]

/-- **`partial` of a column's block past the rows**: `load_k`'s eight words at 160. -/
theorem partGet {m : MachineData} (hpre : Pre m) {v col : Nat} (g2 : v < eOf m) (hr : 8 * bOf m v < rowsOf m)
    (hn : rowsOf m - 8 * bOf m v < 8) (hc : ColOk m col (bOf m v)) {st1 : MachineState} (hB : BaseC m v st1)
    (hdi : st1.data.regs.get64 .rdi = FB m + BitVec.ofNat 64 160) (hsi : st1.data.regs.get64 .rsi = colData m col)
    (hdx : (st1.data.regs.get64 .rdx).toNat = colLen m col)
    (hcx : st1.data.regs.get64 .rcx = BitVec.ofNat 64 (8 * bOf m v))
    (h8 : st1.data.regs.get64 .r8 = BitVec.ofNat 64 (rowsOf m - 8 * bOf m v))
    (hrsp : rspOf st1.data = FB m + BitVec.ofNat 64 88) :
    Partial.Pre st1.data ∧ ∀ st2 : MachineState, Partial.Post st1.data st2.data →
      (∀ e < 8, fwd m st2.data.dmem (160 + 8 * e) = ld m col (bOf m v) e) ∧
      SameOutside st1.data.dmem st2.data.dmem (PW m) ∧ Saved st1.data st2.data := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := geo hpre
  have := (rspOf m).isLt
  have hk := hB.fix.kept
  have dK := hc.dK
  have d0 := hc.dNw
  unfold Apart at dK
  unfold NoWrap at d0
  have eO := fb_add hpre (o := 160) (by decide)
  have eZ := fb_add hpre (o := 24) (by decide)
  have hrows : rowsOf m < 2 ^ 64 := (word m.dmem (rowsP m)).isLt
  have hn8 : Partial.nOf st1.data = rowsOf m - 8 * bOf m v := by
    unfold Partial.nOf; rw [h8, lt64 (by omega)]
  have hz : Partial.zoneOf st1.data = FB m + BitVec.ofNat 64 24 := by
    unfold Partial.zoneOf
    rw [hrsp, show (88 : Nat) = 24 + 64 from rfl, ← fb_off, BitVec.add_sub_cancel]
  have hval : Partial.valOf st1.data = colData m col + BitVec.ofNat 64 (64 * bOf m v) := by
    unfold Partial.valOf; rw [hsi, hcx, mul8w]
  have hlen := hc.len
  refine ⟨⟨by rw [hn8]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun st2 hQ => ?_⟩
  · unfold Partial.iOf Partial.lenOf; rw [hn8, hcx, hdx, lt64 (by omega)]; omega
  · rw [hrsp, fb_add hpre (by decide)]; omega
  · unfold Partial.outOf; rw [hdi]; exact (mapF hpre hk (by decide)).1
  · unfold Partial.outOf; rw [hdi]; exact (mapF hpre hk (by decide)).2
  · rw [hz]; exact (mapF hpre hk (by decide)).1
  · rw [hz]; exact (mapF hpre hk (by decide)).2
  · rw [hval, hn8]; exact (mapped_sub hc.dMap hc.dNw (Nat.le_refl _) (by omega)).of_kept hk
  · rw [hval, hn8]; unfold NoWrap; omega
  · unfold Partial.outOf; rw [hdi, hz]; unfold Apart; rw [eO, eZ]; omega
  · unfold Partial.outOf; rw [hdi, hval, hn8]; unfold Apart; rw [eO]; omega
  · rw [hz, hval, hn8]; unfold Apart; rw [eZ]; omega
  obtain ⟨hout, hf, hsv⟩ := hQ
  refine ⟨fun e he => ?_, hf.mono fun p hp => ?_, hsv⟩
  · have h0 := hout e he
    unfold Partial.outOf at h0
    rw [hdi, fb_off, hn8, hval] at h0
    unfold fwd ld
    rw [h0]
    by_cases hlt : e < rowsOf m - 8 * bOf m v
    · simp only [hlt, ↓reduceIte]
      rw [keepIn hpre (Nat.le_of_lt g2) hB.frame hc.dNw hc.dK hc.dO (by omega),
        BitVec.add_assoc, ← BitVec.ofNat_add, show 64 * bOf m v + 8 * e = 8 * (8 * bOf m v + e) by omega]
    · simp only [hlt, ↓reduceIte]
  · unfold Partial.outOf at hp
    rw [hdi, hz] at hp
    unfold PW
    rcases hp with hp | hp
    · have := inF hpre (o := 160) (n := 64) (by decide) hp; omega
    · have := inF hpre (o := 24) (n := 64) (by decide) hp; omega

end

end

end X86.Pilot.ExpandCalls2
