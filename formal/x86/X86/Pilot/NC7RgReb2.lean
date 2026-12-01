module

public import X86.Pilot.NC7RgReb

/-!
# `New_call_7`: task `g`'s entry, its precondition and its ends

`preR_reb`: `PreR` at `reb m d g`. `th_reb`: the head as `reb`'s first head. `th_back`, `x593_back`: the next head
or the exit at `reb` as at the entry, given the registry's entries at the head's bytes kept.
-/

namespace X86.Pilot.NC7Rg

open X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.NC7Model X86.Pilot.NC7Inv1 X86.Pilot.NC7Steps1
  X86.Pilot.NC7Steps2 X86.Pilot.NC7Steps4 X86.Pilot.NC7Steps5 X86.Pilot.NC7Round1

@[expose] public section

variable [AllocModel] [XHostV] {m : MachineData} {d : DataMem} {g : Nat}

omit [XHostV] in
theorem g64 (hd : Hd m g d) : g < 2 ^ 64 := Nat.lt_trans hd.hi (reg m .rdx).isLt

theorem pre_reb (hpre : PreRC m) (hd : Hd m g d) : Pre (reb m d g) := by
  have hP := hpre.toPre
  have es := reb_s (m := m) (d := d) (g64 hd)
  have hs := hd.lo
  have he := hd.hi
  have hdf : (reb m d g).df = false := hpre.df
  have hk := hd.kept
  have sM : Mapped d (slot m g) (24 * (eOf m - g)) := by
    rw [slot_g hs]
    exact (hpre.oMap.shift (o := 24 * (g - sOf m)) (n' := 24 * (eOf m - g)) (by omega)).of_kept hk
  have sN : NoWrap (slot m g) (24 * (eOf m - g)) := by
    rw [slot_g hs]
    exact hpre.oNw.shift (by omega) (by omega)
  have i0 := e_inW hpre hd (i := 0) (by decide)
  have i1 := e_inW hpre hd (i := 1) (by decide)
  have i2 := e_inW hpre hd (i := 2) (by decide)
  have i3 := e_inW hpre hd (i := 3) (by decide)
  refine
    { sp := ?_, fMap := ?_, fNw := ?_, df := hdf, cMap := ?_, cNw := ?_, dMap := ?_, dNw := ?_, kMap := ?_,
      kNw := ?_, iMap := ?_, iNw := ?_, xMap := ?_, xNw := ?_, tAt := ?_, tNw := hpre.tNw, oMap := ?_, oNw := ?_,
      d1 := ?_, d24 := ?_, cnt := ?_, big := ?_, fC := ?_, fD := ?_, fK := ?_, fI := ?_, fX := ?_, fT := ?_,
      fO := ?_, fR := ?_, oD := ?_, oK := ?_, oI := ?_, oX := ?_, oT := ?_, oR := ?_, rC := ?_, rD := ?_, rK := ?_,
      rI := ?_, rX := ?_, rT := hpre.rT }
  all_goals try simp only [reb_dmem, reb_WB, reb_rsp, reb_clo, reb_e, es, e_slot hpre hd, e_dP hpre hd,
    e_iP hpre hd, e_kP hpre hd, e_dataP hpre hd, e_dataN hpre hd, e_depth hpre hd, i0, i1, i2, i3]
  · exact hpre.sp
  · exact hpre.fMap.of_kept hk
  · exact hpre.fNw
  · exact hpre.cMap.of_kept hk
  · exact hpre.cNw
  · exact hpre.dMap.of_kept hk
  · exact hpre.dNw
  · exact hpre.kMap.of_kept hk
  · exact hpre.kNw
  · exact hpre.iMap.of_kept hk
  · exact hpre.iNw
  · exact hpre.xMap.of_kept hk
  · exact hpre.xNw
  · exact same_bytes hP hd Transpose64.maskBytes_length hpre.tAt hpre.tNw hpre.fT hpre.oT hpre.rT
  · exact sM
  · exact sN
  · exact hpre.d1
  · exact hpre.d24
  · exact hpre.cnt
  · exact hpre.big
  · exact hpre.fC
  · exact hpre.fD
  · exact hpre.fK
  · exact hpre.fI
  · exact hpre.fX
  · exact hpre.fT
  · exact sub_ap' hP hs he hpre.fO
  · exact hpre.fR
  · exact sub_ap hP hs he hpre.oD
  · exact sub_ap hP hs he hpre.oK
  · exact sub_ap hP hs he hpre.oI
  · exact sub_ap hP hs he hpre.oX
  · exact sub_ap hP hs he hpre.oT
  · exact sub_ap hP hs he hpre.oR
  · exact hpre.rC
  · exact hpre.rD
  · exact hpre.rK
  · exact hpre.rI
  · exact hpre.rX

theorem preR_reb (hpre : PreRC m) (hd : Hd m g d) : PreR (reb m d g) := by
  have hP := hpre.toPre
  have es := reb_s (m := m) (d := d) (g64 hd)
  have hs := hd.lo
  have he := hd.hi
  refine
    { toPreA := { toPre := pre_reb hpre hd, dI := ?_, dK := ?_, iK := ?_ }, piAt := ?_,
      piNw := hpre.piNw, rhoAt := ?_, rhoNw := hpre.rhoNw, rcAt := ?_, rcNw := hpre.rcNw, rhoPi := hpre.rhoPi,
      piF := ?_, rhoF := ?_, rcF := ?_, piO := ?_, rhoO := ?_, rcO := ?_, piR := hpre.piR, rhoR := hpre.rhoR,
      rcR := hpre.rcR, al := ?_ }
  all_goals try simp only [reb_dmem, reb_WB, reb_rsp, reb_e, es, e_slot hpre hd, e_dP hpre hd, e_iP hpre hd,
    e_kP hpre hd]
  · exact hpre.dI
  · exact hpre.dK
  · exact hpre.iK
  · exact same_bytes hP hd rfl hpre.piAt hpre.piNw hpre.piF hpre.piO hpre.piR
  · exact same_bytes hP hd rfl hpre.rhoAt hpre.rhoNw hpre.rhoF hpre.rhoO hpre.rhoR
  · exact same_bytes hP hd rfl hpre.rcAt hpre.rcNw hpre.rcF hpre.rcO hpre.rcR
  · exact hpre.piF
  · exact hpre.rhoF
  · exact hpre.rcF
  · exact sub_ap hP hs he hpre.piO
  · exact sub_ap hP hs he hpre.rhoO
  · exact sub_ap hP hs he hpre.rcO
  · exact hpre.al

/-! ## The head -/

theorem hd_of {k : Nat} {st : MachineState} (hT : TH k m g st) : Hd m g st.data.dmem := by
  refine ⟨hT.lo, hT.hi, hT.cf.kept, hT.frame, ?_⟩
  have h := hT.cf.word_at (o := 41712) (v := word m.dmem (rspOf m)) (by simp [wsG, wsE, wsX])
  rwa [g_rsp] at h

/-- **The head as task `g`'s entry's first head**. -/
theorem th_reb (hpre : PreRC m) {k : Nat} {st : MachineState} (hT : TH k m g st) :
    TH k (reb m st.data.dmem g) g st := by
  have hd := hd_of hT
  have es := reb_s (m := m) (d := st.data.dmem) (g64 hd)
  refine ⟨hT.pc, by rw [es]; exact Nat.le_refl _, by rw [reb_e]; exact hT.hi, ?_, by rw [reb_G]; exact hT.rsp, hT.rbx,
    fun g' h1 h2 => absurd h2 (by rw [es] at h1; omega), fun _ _ => rfl⟩
  rw [reb_G, e_wsG hpre hd]
  exact ⟨hT.cf.words, hT.cf.df, Kept.refl _⟩

/-! ## Back to the entry -/

theorem xt_reb (hpre : PreRC m) (hd : Hd m g d) {g1 : Nat} {q : BitVec 64} (h : XT (reb m d g) g1 q) :
    InRange (WB m) (WIN + 41712) q ∨ InRange (slot m g) (24 * (g1 - g)) q ∨ InRange base size q ∨
      d.get? q = none := by
  have es := reb_s (m := m) (d := d) (g64 hd)
  unfold XT at h
  rwa [reb_WB, e_slot hpre hd, es, reb_dmem] at h

/-- An earlier slot's bytes are kept through task `g`. -/
theorem slot_notXT (hpre : PreRC m) (hd : Hd m g d) {g1 : Nat} (hg1 : g1 ≤ eOf m) {g' : Nat} (h1 : sOf m ≤ g')
    (h2 : g' < g) {o : Nat} (ho : o < 24) : ¬XT (reb m d g) g1 (slot m g' + BitVec.ofNat 64 o) := by
  have hP := hpre.toPre
  have hs := hd.lo
  have he := hd.hi
  have nw := hpre.oNw
  unfold NoWrap at nw
  have hlt : 24 * (g' - sOf m) + o < 24 * (eOf m - sOf m) := by omega
  have eq : (slot m g' + BitVec.ofNat 64 o).toNat = (slot m (sOf m)).toNat + (24 * (g' - sOf m) + o) := by
    rw [slot_add h1, toNat_add_ofNat _ _ (by omega)]
  have eg := slot_nat hP hs he
  intro h
  rcases xt_reb hpre hd h with h | h | h | h
  · rw [slot_add h1] at h
    exact not_inRange_of_apart hpre.fO.symm hpre.oNw hpre.fNw hlt (h.mono (by omega))
  · rw [inRange_iff (by rw [eg]; omega), eq, eg] at h
    omega
  · rw [slot_add h1] at h
    exact not_inRange_of_apart hpre.oR hpre.oNw base_nw hlt h
  · have := hd.kept (slot m g' + BitVec.ofNat 64 o) (by rw [slot_add h1 o]; exact hpre.oMap _ hlt)
    rw [h] at this
    exact absurd this (by decide)

/-- A block allocated since the entry, live at the head, is kept through task `g`. -/
theorem blk_notXT (hpre : PreRC m) (hd : Hd m g d) {g1 : Nat} (hg1 : g1 ≤ eOf m) {p : BitVec 64} {n : Nat}
    (hb : Blk m d p n) {i : Nat} (hi : i < n) : ¬XT (reb m d g) g1 (p + BitVec.ofNat 64 i) := by
  have hP := hpre.toPre
  have hs := hd.lo
  have he := hd.hi
  intro h
  rcases xt_reb hpre hd h with h | h | h | h
  · have := mapped_in hpre.fMap (h.mono (by omega))
    rw [hb.fresh i hi] at this
    exact absurd this (by decide)
  · have hM : Mapped m.dmem (slot m g) (24 * (g1 - g)) := by
      rw [slot_g hs]
      exact hpre.oMap.shift (by omega)
    have := mapped_in hM h
    rw [hb.fresh i hi] at this
    exact absurd this (by decide)
  · exact not_inRange_of_apart hb.rg hb.nw base_nw hi h
  · have := hb.map i hi
    rw [h] at this
    exact absurd this (by decide)

/-- **An earlier slot stays done** through task `g`. -/
theorem done_old (hpre : PreRC m) (hd : Hd m g d) {d' : DataMem} {g1 : Nat} (hg1 : g1 ≤ eOf m)
    (hf : SameOutside d d' (XT (reb m d g) g1)) (hk : Kept d d')
    (hl : ∀ q, (d.get? q).isSome → live d' q = live d q) {g' : Nat} (h1 : sOf m ≤ g') (h2 : g' < g)
    (hD : Done m g' d) : Done m g' d' := by
  have hw : ∀ o, o + 8 ≤ 24 → word d' (slot m g' + BitVec.ofNat 64 o) = word d (slot m g' + BitVec.ofNat 64 o) :=
    fun o ho => hf.word fun i hi h => slot_notXT hpre hd hg1 h1 h2 (o := o + i) (by omega)
      (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h; exact h)
  have hc := hw 0 (by decide)
  rw [BitVec.add_zero] at hc
  have hp := hw 8 (by decide)
  have hb := hD.blk
  have hlv : live d' (word d (slot m g' + BitVec.ofNat 64 8)) = live d (word d (slot m g' + BitVec.ofNat 64 8)) :=
    hl _ (by have := hb.map 0 (by have := len_pos hpre.toPre; omega); rwa [BitVec.add_zero] at this)
  refine ⟨hc.trans hD.cap, (hw 16 (by decide)).trans hD.len, ?_, fun j hj => ?_⟩
  · rw [hp]
    exact ⟨hb.ne, hb.nw, hb.map.of_kept hk, hb.rg, hb.fresh, hlv.trans hb.lv⟩
  · rw [hp, ← hD.val j hj]
    exact hf.word fun i hi h => blk_notXT hpre hd hg1 hb (i := 8 * j + i) (by omega)
      (by rw [BitVec.add_assoc, ← BitVec.ofNat_add] at h; exact h)

/-- **A slot done at task `g`'s entry is done at the entry.** -/
theorem done_back (hpre : PreRC m) (hd : Hd m g d) {d' : DataMem} {g' : Nat} (hD : Done (reb m d g) g' d') :
    Done m g' d' := by
  obtain ⟨hc, hl, hb, hv⟩ := hD
  rw [e_slot hpre hd, e_len hpre hd] at hc hl hb hv
  refine ⟨hc, hl, ⟨hb.ne, hb.nw, hb.map, hb.rg, fun i hi => ?_, hb.lv⟩, fun j hj => ?_⟩
  · have h2 := hb.fresh i hi
    rw [reb_dmem] at h2
    cases e : m.dmem.get? (word d' (slot m g' + BitVec.ofNat 64 8) + BitVec.ofNat 64 i) with
    | none => rfl
    | some x =>
      have h3 := hd.kept _ (by rw [e]; rfl)
      rw [h2] at h3
      exact absurd h3 (by decide)
  · rw [hv j hj, e_outW hpre hd]

/-- The frame at the entry through task `g` up to `g1`. -/
theorem frame_back (hpre : PreRC m) (hd : Hd m g d) {d' : DataMem} {g1 : Nat} (hg : g ≤ g1) (hg1 : g1 ≤ eOf m)
    (hf : SameOutside d d' (XT (reb m d g) g1)) : SameOutside m.dmem d' (XT m g1) := fun q hq => by
  have hq0 : ¬XT m g q := fun h => hq (by
    rcases h with h | h | h | h
    · exact .inl h
    · exact .inr (.inl (h.mono (Nat.mul_le_mul_left _ (by omega))))
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr h)))
  refine (hf q fun h => ?_).trans (hd.frame q hq0)
  have hm : (m.dmem.get? q).isSome := by
    cases e : m.dmem.get? q with
    | none => exact absurd (.inr (.inr (.inr e))) hq
    | some _ => rfl
  rcases xt_reb hpre hd h with h | h | h | h
  · exact hq (.inl h)
  · refine hq (.inr (.inl ?_))
    have hs := hd.lo
    have nw := hpre.oNw
    have eg := slot_nat hpre.toPre hs hd.hi
    unfold NoWrap at nw
    by_cases h0 : g1 ≤ g
    · rw [show g1 - g = 0 by omega] at h
      exact absurd h (by unfold InRange; omega)
    · rw [inRange_iff (by rw [eg]; omega), eg] at h
      rw [inRange_iff (by omega)]
      omega
  · exact hq (.inr (.inr (.inl h)))
  · have := hd.kept q hm
    rw [h] at this
    exact absurd this (by decide)

/-- **The next head at task `g`'s entry is the next head**, the registry's entries at the head's bytes kept. -/
theorem th_back (hpre : PreRC m) {k : Nat} {st st' : MachineState} (hT : TH k m g st)
    (h : TH k (reb m st.data.dmem g) (g + 1) st')
    (hl : ∀ q, (st.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q) : TH k m (g + 1) st' := by
  have hd := hd_of hT
  have es := reb_s (m := m) (d := st.data.dmem) (g64 hd)
  have hi := h.hi
  rw [reb_e] at hi
  have hcf := h.cf
  rw [reb_G, e_wsG hpre hd] at hcf
  have hsp := h.rsp
  rw [reb_G] at hsp
  refine ⟨h.pc, by have := hT.lo; omega, hi, ⟨hcf.words, hcf.df, hd.kept.trans hcf.kept⟩, hsp, h.rbx,
    fun g' h1 h2 => ?_, frame_back hpre hd (by omega) (by omega) h.frame⟩
  by_cases hg : g' < g
  · exact done_old hpre hd (g1 := g + 1) (by omega) h.frame h.cf.kept hl h1 hg (hT.done g' h1 hg)
  · have : g' = g := by omega
    subst this
    exact done_back hpre hd (h.done g' (by rw [es]; exact Nat.le_refl _) (by omega))

/-- **The exit at task `g`'s entry is the exit**, the registry's entries at the head's bytes kept. -/
theorem x593_back (hpre : PreRC m) {k : Nat} {st st' : MachineState} (hT : TH k m g st)
    (h : X593 k (reb m st.data.dmem g) st')
    (hl : ∀ q, (st.data.dmem.get? q).isSome → live st'.data.dmem q = live st.data.dmem q) : X593 k m st' := by
  have hd := hd_of hT
  have es := reb_s (m := m) (d := st.data.dmem) (g64 hd)
  have hcf := h.cf
  rw [reb_G, e_wsX hd] at hcf
  have hsp := h.rsp
  rw [reb_G] at hsp
  have hf := h.frame
  rw [reb_e] at hf
  refine ⟨h.pc, ⟨hcf.words, hcf.df, hd.kept.trans hcf.kept⟩, hsp, fun g' h1 h2 => ?_,
    frame_back hpre hd (Nat.le_of_lt hT.hi) (Nat.le_refl _) hf⟩
  by_cases hg : g' < g
  · exact done_old hpre hd (g1 := eOf m) (Nat.le_refl _) hf h.cf.kept hl h1 hg (hT.done g' h1 hg)
  · exact done_back hpre hd (h.done g' (by rw [es]; omega) (by rw [reb_e]; exact h2))

end

end X86.Pilot.NC7Rg
