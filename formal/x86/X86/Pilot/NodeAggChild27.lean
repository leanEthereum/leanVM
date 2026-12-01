module

public import X86.Pilot.NodeAggChild26

/-!
# `Node::__aggregate_with`: the children's loop, `reserve` of the sums (its result)

`Reserve.Post 8 16` at `At653C` as `R653`: with growth (`r653_g`, from `Moved`) or without (`r653_ng`, the room
already there); `r653_of` takes the case.
-/

namespace X86.Pilot.NodeAggChild

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit X86.Pilot.ADCallees
open X86.Pilot.NodeAggModel X86.Pilot.NodeAggCallees X86.Pilot.NodeAggDefs X86.Pilot.NodeAggCuts
open X86.Pilot.NodeAggKit X86.Pilot.NodeAggStepDa X86.Pilot.NodeAggStepLists X86.Pilot.NodeAggSortEnd
open X86.Pilot.NodeAggRaw X86.Pilot.NodeAggPlan

@[expose] public section

variable [XHostV] [AllocModel] {F : Fns} {K Kc : Nat} {m : MachineData}

namespace At653C
variable {i : Nat} {d0 : DataMem} {ms : MachineData}

/-- `reserve`'s window is below `G`. -/
theorem winX (hpre : Pre K Kc F m) (hkc : 328 ≤ Kc) (h : At653C F m i d0 ms) {q : BitVec 64}
    (hq : InRange (Reserve.W ms) (stack + 216) q) : (W K m).toNat ≤ q.toNat ∧ q.toNat < (G m).toNat := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have e : (rspOf ms).toNat = (R0 m).toNat + 24 := by rw [h.sp, toNat_add_ofNat _ _ (by omega)]
  have eW : (Reserve.W ms).toNat = (R0 m).toNat + 24 - (stack + 216) := by
    unfold Reserve.W; rw [toNat_below (by rw [e]; omega), e]
  rw [inRange_iff (by omega), eW] at hq
  omega

/-- The return address's write is below `G`. -/
theorem limX (hpre : Pre K Kc F m) {q : BitVec 64} (hq : InLim m [(0, 24, 32)] q) :
    (W K m).toNat ≤ q.toNat ∧ q.toNat < (G m).toNat := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  have := inLim_le (lo := 24) (hi := 32) (by decide) hq
  omega

theorem osz (hpre : Pre K Kc F m) (h : At653C F m i d0 ms) : Reserve.osz 16 ms = blkAt d0 (fa m 280) 16 := by
  unfold Reserve.osz blkAt; rw [h.cap hpre]

omit [XHostV] in
theorem c0 (h : At653C F m i d0 ms) : capAt d0 (fa m 280) ≠ 0 := by
  have := h.s280.1.le; have := h.l280; omega

/-- **`reserve` grew**: the block moved. -/
theorem r653_g (hpre : Pre K Kc F m) (hkc : 328 ≤ Kc) (h : At653C F m i d0 ms) {ms' : MachineData}
    (hgr : Reserve.grows ms) (hq : Reserve.Post 8 16 ms ms') : R653 F K m i d0 ms'.dmem 1024 := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  obtain ⟨-, hgp, hsv⟩ := hq
  obtain ⟨hcw, hmv, hfg⟩ := hgp hgr
  have hself := h.self
  have hg' := (h.grows_iff hpre).mp hgr
  have hb := h.bnd
  have hle := h.s280.1.le
  have hnc : Reserve.newCap 16 ms = max 4 (max (2 * capAt d0 (fa m 280)) (lenAt d0 (fa m 280) + 1024)) := by
    unfold Reserve.newCap; rw [h.cap hpre, h.len hpre, At653C.add h]; rfl
  have hmx : max 4 (max (2 * capAt d0 (fa m 280)) (lenAt d0 (fa m 280) + 1024)) ≤ 2 ^ 42 :=
    Nat.max_le.mpr ⟨by omega, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
  have hge : lenAt d0 (fa m 280) + 1024 ≤ Reserve.newCap 16 ms := by rw [hnc]; omega
  have hc2 : capAt ms'.dmem (fa m 280) = Reserve.newCap 16 ms := by
    unfold capAt; rw [← hself, hcw, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hp2 : word ms'.dmem (Reserve.selfOf ms + BitVec.ofNat 64 8) = ptrAt ms'.dmem (fa m 280) := by
    rw [hself]; rfl
  rw [hp2, h.ptr hpre, h.osz hpre, ← hc2] at hmv
  rw [hp2, h.ptr hpre, h.osz hpre, ← hc2, hself] at hfg
  rw [h.ptr hpre, h.osz hpre] at hsv
  obtain ⟨mp0, mnw, mmap, mag, -, mcopy, mfresh, -, mlive, -, mlk⟩ := hmv
  have hc2' : capAt ms'.dmem (fa m 280) ≠ 0 := by omega
  have hc0 := h.c0
  have eb : blkAt d0 (fa m 280) 16 = capAt d0 (fa m 280) * 16 := by unfold blkAt; rw [ite_eq_right hc0]
  have hR : NewBlk d0 (ptrAt d0 (fa m 280)) (blkAt d0 (fa m 280) 16)
      (ptrAt ms'.dmem (fa m 280), capAt ms'.dmem (fa m 280) * 16) := fun t ht hx => none_of_kept h.k01 (mfresh t ht hx)
  have hf : SameOutside d0 ms'.dmem (SewX K m d0 ms'.dmem) := (h.hf.trans hfg).mono fun q hq => by
    rcases hq with hq | hq | hq | hq | hq | hq
    · exact .inr (.inr (.inr (.inr (limX hpre hq))))
    · exact .inl (by unfold InRange at hq ⊢; omega)
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inl hq))
    · exact .inr (.inr (.inr (.inl hq)))
    · exact .inr (.inr (.inr (.inr (h.winX hpre hkc hq))))
  have G : G280 F K m i d0 ms'.dmem := ⟨h.hi, h.hk, h.mem, h.vp, h.s280.1, h.s280.2, h.s336, h.sep, hf, hR, hc2', mnw,
    fun q hq1 hq2 => (mlk q (fun hn => hq1 (by rw [eb] at hn; omega)) hq2).trans (h.lv q),
    fun q hq hd => hsv.2.1 q hq (h.k01 q hd)⟩
  refine ⟨G, ?_, by rw [hc2]; exact hge, by rw [hc2]; omega, mp0, mlive, mmap, mag, fun u hu => ?_⟩
  · unfold lenAt
    have e16 : word ms'.dmem (fa m 280 + BitVec.ofNat 64 16) = word ms.dmem (fa m 280 + BitVec.ofNat 64 16) :=
      hfg.word fun t ht hx => by
        rw [add3] at hx
        have e := fa_nat hpre (o := 280 + (16 + t)) (by omega)
        rw [fa_add] at hx
        rcases hx with hx | hx | hx | hx | hx
        · rw [inRange_iff (by have := fa_nat hpre (o := 280) (by omega); omega), e,
            fa_nat hpre (o := 280) (by omega)] at hx
          omega
        · have := fr_some hpre (Kept.refl _) (o := 280 + (16 + t)) (by omega)
          rw [in_blk (P := fun q => m.dmem.get? q = none) (newBlk_fr h.s280.2) hx] at this
          exact absurd this (by decide)
        · exact G.fr_new hpre (o := 280 + (16 + t)) (by omega) hx
        · obtain ⟨j, hj, ej⟩ := base_q hx
          exact win_reg hpre (q := fa m (280 + (16 + t))) (by omega) (by omega) j hj ej
        · have := h.winX hpre hkc hx; omega
    rw [e16, fa_add]
    exact congrArg BitVec.toNat (h.fw hpre (o := 280 + 16) (by omega))
  · have hu' : u < min (blkAt d0 (fa m 280) 16) (capAt ms'.dmem (fa m 280) * 16) := by
      rw [eb]; have := hc2; omega
    rw [mcopy u hu']
    exact h.ob hpre (inBlk h.s280.1 hc0 (by omega))

/-- **`reserve` did not grow**: the room was there. -/
theorem r653_ng (hpre : Pre K Kc F m) (hkc : 328 ≤ Kc) (h : At653C F m i d0 ms) {ms' : MachineData}
    (hng : ¬Reserve.grows ms) (hq : Reserve.Post 8 16 ms ms') : R653 F K m i d0 ms'.dmem 1024 := by
  obtain ⟨h1, h2, h3, hw, hg, hs, hr, h8⟩ := geo hpre
  obtain ⟨hng', -, hsv⟩ := hq
  obtain ⟨hsame, hfw⟩ := hng' hng
  have hroom : lenAt d0 (fa m 280) + 1024 ≤ capAt d0 (fa m 280) := by
    have := (not_congr (h.grows_iff hpre)).mp hng; omega
  have fw2 : ∀ o, o + 8 ≤ 1376 → word ms'.dmem (fa m o) = word d0 (fa m o) := fun o ho =>
    (hfw.word fun t ht hx => by
      rw [fa_add] at hx
      have := h.winX hpre hkc hx
      have := fa_nat hpre (o := o + t) (by omega)
      omega).trans (h.fw hpre ho)
  have hH : HdrEq d0 (fa m 280) ms'.dmem (fa m 280) := by
    have w0 := fw2 280 (by omega)
    refine ⟨w0, ?_, ?_⟩
    · unfold PushKit.ptrAt; rw [fa_add]; exact fw2 _ (by omega)
    · unfold lenAt; rw [fa_add, fw2 _ (by omega)]
  have hc0 := h.c0
  have V := h.s280.1
  obtain ⟨o1, o2, o3, o4, o5, -⟩ := V.own hc0
  have hfr := newBlk_fr h.s280.2
  simp only [blkR, blkAt, ite_eq_right hc0] at hfr
  have ob2 : ∀ q, InRange (ptrAt d0 (fa m 280)) (capAt d0 (fa m 280) * 16) q → ms'.dmem.get? q = d0.get? q :=
    fun q hq' => by
      have hq2 : InRange (ptrAt d0 (fa m 280)) (blkAt d0 (fa m 280) 16) q := by
        unfold blkAt; rw [ite_eq_right hc0]; exact hq'
      rw [hfw q fun hx => by
        have := win_some hpre (h.winX hpre hkc hx).1 (by have := (h.winX hpre hkc hx).2; omega)
        rw [in_blk (P := fun q => m.dmem.get? q = none) hfr hq'] at this
        exact absurd this (by decide)]
      exact h.ob hpre hq2
  have hcap := capAt_move hH
  have hf : SameOutside d0 ms'.dmem (SewX K m d0 ms'.dmem) := (h.hf.trans hfw).mono fun q hq => by
    rcases hq with hq | hq
    · exact .inr (.inr (.inr (.inr (limX hpre hq))))
    · exact .inr (.inr (.inr (.inr (h.winX hpre hkc hq))))
  have hR : NewBlk d0 (ptrAt d0 (fa m 280)) (blkAt d0 (fa m 280) 16)
      (ptrAt ms'.dmem (fa m 280), capAt ms'.dmem (fa m 280) * 16) := fun t ht hx => absurd
    (by rw [hH.2.1]; rw [hcap] at ht; exact inBlk V hc0 ht) hx
  have hlv2 : ∀ q, live ms'.dmem q = live d0 q := fun q => (hsame q).trans (h.lv q)
  have G : G280 F K m i d0 ms'.dmem := ⟨h.hi, h.hk, h.mem, h.vp, V, h.s280.2, h.s336, h.sep, hf, hR,
    by rw [hcap]; exact hc0, by rw [hH.2.1, hcap]; exact o4, fun q _ _ => hlv2 q,
    fun q hq hd => hsv.2.1 q (by rw [h.ptr hpre, h.osz hpre]; exact hq) (h.k01 q hd)⟩
  refine ⟨G, hH.2.2, by rw [hcap]; exact hroom, by rw [hcap]; exact V.capOk, by rw [hH.2.1]; exact o1,
    by rw [hH.2.1, hlv2, hcap]; exact o2, ?_, by rw [hH.2.1, hcap]; exact o5, fun u hu => ?_⟩
  · rw [hH.2.1, hcap]
    exact fun t ht => by rw [ob2 _ (inR o4 ht)]; exact o3 t ht
  · rw [hH.2.1]
    exact ob2 _ (inR o4 (by have := V.le; omega))

/-- **`reserve`'s result as `R653`.** -/
theorem r653_of (hpre : Pre K Kc F m) (hkc : 328 ≤ Kc) (h : At653C F m i d0 ms) {ms' : MachineData}
    (hq : Reserve.Post 8 16 ms ms') : R653 F K m i d0 ms'.dmem 1024 := by
  by_cases hgr : Reserve.grows ms
  · exact h.r653_g hpre hkc hgr hq
  · exact h.r653_ng hpre hkc hgr hq

end At653C

end

end X86.Pilot.NodeAggChild
