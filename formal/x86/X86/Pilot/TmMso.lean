module

public import X86.Pilot.TmPoints
public import X86.Pilot.MsoBody

/-!
# `Try_map`: the call to `stack_offsets`

`msoCall`: at the call, `sizes` the temporary (its first `n` words the slice's kappas) or the dangling 8 for an empty
slice; back from it, the layout's output at `B + 32` (`MS`).
-/

namespace X86.Pilot.TryMap

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.Mso X86.Pilot.ZeroedKit
open X86.Pilot.TmWalks (K)

@[expose] public section

def msoL : Label := X86.Code.F.Multilinear_stack_offsets_1bbfae70.sym

variable [AllocModel]

/-- A frame byte as a number. -/
theorem frame_nat {m : MachineData} (hpre : Pre m) {o : Nat} (ho : o < 216) :
    (B m + BitVec.ofNat 64 o).toNat = (B m).toNat + o := by
  obtain ⟨hB, hW, h0, w0, -, -, -, -, -, -, -, -⟩ := geo hpre
  exact toNat_add_ofNat _ _ (by omega_only [hB, hW, h0, w0, ho])

theorem B_W {m : MachineData} (hpre : Pre m) : (B m).toNat = (W m).toNat + (stack + 168) := by
  obtain ⟨hB, hW, h0, -, -, -, -, -, -, -, -, -⟩ := geo hpre
  omega_only [hB, hW, h0]

/-- An address `B + o + j` of a frame word, as a number. -/
theorem ws_nat {m : MachineData} (hpre : Pre m) {o j : Nat} (h : o + j < 216) :
    (B m + BitVec.ofNat 64 o + BitVec.ofNat 64 j).toNat = (B m).toNat + o + j := by
  rw [← add_ofNat_add, frame_nat hpre h]
  omega

omit [AllocModel] in
/-- The caller's words' offsets. -/
theorem ws_off {m : MachineData} {p : Nat × BitVec 64} (hp : p ∈ ws m) : p.1 = 16 ∨ 160 ≤ p.1 ∧ p.1 ≤ 208 := by
  simp only [ws, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- A byte of the frame is data memory at the entry: not new. -/
theorem frame_map {m : MachineData} (hpre : Pre m) {d : DataMem} (hk : Kept m.dmem d) {q : BitVec 64}
    (h : (B m).toNat ≤ q.toNat ∧ q.toNat < (B m).toNat + 216) : (d.get? q).isSome := by
  obtain ⟨hBm, hBn⟩ := frame_ok hpre hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  have e : q = B m + BitVec.ofNat 64 (q.toNat - (B m).toNat) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_add_ofNat _ _ (by omega)]
    omega
  rw [e]
  exact hBm _ (by omega)

/-- `stack_offsets`' output is in the window. -/
theorem out_inW {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (B m + BitVec.ofNat 64 32) 32 q)
    {n : Nat} (hn : stack + 232 ≤ n) (hn' : n ≤ stack + 384) : InRange (W m) n q := by
  obtain ⟨-, -, -, w0, -, -, -, -, -, -, -, -⟩ := geo hpre
  have hBW := B_W hpre
  have oN : (B m + BitVec.ofNat 64 32).toNat = (B m).toNat + 32 := frame_nat hpre (by decide)
  rw [inRange_iff (by omega_only [oN, hBW, w0]), oN] at h
  exact (inW hpre hn').mpr (by omega_only [h, hBW, hn])

theorem inW_mono {m : MachineData} (hpre : Pre m) {q : BitVec 64} {n : Nat} (hn : n ≤ stack + 384)
    (h : InRange (W m) n q) : InRange (W m) (stack + 384) q :=
  (inW hpre (Nat.le_refl _)).mpr (by rw [inW hpre hn] at h; omega)

theorem inW_mono' {m : MachineData} (hpre : Pre m) {q : BitVec 64} (h : InRange (W m) (stack + 168) q) :
    InRange (W m) (stack + 376) q :=
  (inW hpre (by omega)).mpr (by rw [inW hpre (by omega)] at h; omega)

variable [XHostV]

/-- **The call to `stack_offsets`** from the frame's base, `sizes` (RSI, also in R13) the temporary or 8. -/
theorem msoCall {k i : Nat} {env : Env} {st : MachineState} {m : MachineData} (hpre : Pre m)
    (hmso : Spec (Labels.label msoL) Mso.Pre Mso.Post) (hpc : Stop.Ok env k st (.call msoL 57)) (hlt : i < 3)
    (hI : Inv m i st.data) (hsp : rspOf st.data = B m) (hdi : st.data.regs.get64 .rdi = B m + BitVec.ofNat 64 32)
    {p : BitVec 64} (hsi : st.data.regs.get64 .rsi = p) (h13 : st.data.regs.get64 .r13 = p)
    (hdx : st.data.regs.get64 .rdx = nW m i) (hbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 i)
    (h14 : st.data.regs.get64 .r14 = arrOf m + BitVec.ofNat 64 (16 * i))
    (hcap : TmpCap m i st.data.dmem p)
    (hcp : nT m i ≠ 0 → ∀ t < nT m i, word st.data.dmem (p + BitVec.ofNat 64 (8 * t)) = kap m i t) :
    Eventually (stepX) (MS k m i) st := by
  obtain ⟨hB, hW, h0, w0, wG, b0, -, -, -, -, -, -⟩ := geo hpre
  have hBW := B_W hpre
  have hk := hI.cf.kept
  have al := hpre.al
  have hn8 := hpre.n8 i hlt
  have hnO : Mso.nOf st.data = nT m i := by unfold Mso.nOf nT; rw [reg, hdx]
  have hsO : szP st.data = p := hsi
  have hoO : Mso.outOf st.data = B m + BitVec.ofNat 64 32 := hdi
  have hrsp : (rspOf st.data).toNat = (B m).toNat := by rw [hsp]
  have eWZ : WZ 96 st.data = W m + BitVec.ofNat 64 40 := by
    apply BitVec.eq_of_toNat_eq
    unfold WZ
    rw [toNat_below (by omega_only [hrsp, hBW]), toNat_add_ofNat _ _ (by omega_only [w0]), hrsp]
    omega_only [hBW]
  have eZZ : ZZ 96 st.data = W m + BitVec.ofNat 64 stack := by
    apply BitVec.eq_of_toNat_eq
    unfold ZZ
    rw [toNat_below (by omega_only [hrsp, hBW]), toNat_add_ofNat _ _ (by omega_only [w0]), hrsp]
    omega_only [hBW]
  have wZn : (W m + BitVec.ofNat 64 40).toNat = (W m).toNat + 40 := toNat_add_ofNat _ _ (by omega_only [w0])
  have zZn : (W m + BitVec.ofNat 64 stack).toNat = (W m).toNat + stack := toNat_add_ofNat _ _ (by omega_only [w0])
  have oN : (B m + BitVec.ofNat 64 32).toNat = (B m).toNat + 32 := frame_nat hpre (by decide)
  obtain ⟨wM, wN⟩ := part_ok hpre.wMap hpre.wNw hk (b := W m + BitVec.ofNat 64 40) (n := stack + 136)
    (by omega_only [wZn]) (by omega_only [wZn])
  obtain ⟨zM, zN⟩ := part_ok hpre.wMap hpre.wNw hk (b := W m + BitVec.ofNat 64 stack) (n := 48)
    (by omega_only [zZn]) (by omega_only [zZn, hBW])
  obtain ⟨oM, oNw⟩ := part_ok hpre.wMap hpre.wNw hk (b := B m + BitVec.ofNat 64 32) (n := 32)
    (by omega_only [oN, hBW]) (by omega_only [oN, hBW])
  have oM0 : Mapped m.dmem (B m + BitVec.ofNat 64 32) 32 :=
    (part_ok hpre.wMap hpre.wNw (Kept.refl _) (b := B m + BitVec.ofNat 64 32) (n := 32)
      (by omega_only [oN, hBW]) (by omega_only [oN, hBW])).1
  have wM0 : Mapped m.dmem (W m) (stack + 384) := hpre.wMap
  -- the sizes: the temporary's words, or none
  have hsM : Mapped st.data.dmem p (8 * nT m i) ∧ NoWrap p (8 * nT m i) := by
    rcases hcap with ⟨hz, -⟩ | ⟨-, -, ht⟩
    · rw [hz]; exact ⟨fun _ h => absurd h (by omega), by unfold NoWrap; have := p.isLt; omega⟩
    · exact ⟨ht.map, ht.nw⟩
  have hTap : nT m i ≠ 0 → ∀ (a : BitVec 64) (na : Nat), Mapped m.dmem a na → 0 < na →
      Apart p (8 * nT m i) a na := fun hn a na ha hna => by
    rcases hcap with ⟨hz, -⟩ | ⟨-, -, ht⟩
    · exact absurd hz hn
    · exact freshApart ht.fresh ht.nw ha (by omega) hna
  have hP : Mso.Pre st.data := by
    refine ⟨⟨by omega_only [hrsp, hBW], by omega_only [hrsp, hBW, h0, hB], by omega_only [hrsp, hB, al, h0],
      by rw [eWZ]; exact wM, by rw [eWZ]; exact wN, ?_, by rw [eZZ]; exact zM, by rw [eZZ]; exact zN, ?_,
      hI.cf.df.trans hpre.df⟩, by rw [hnO]; exact hn8, by rw [hoO]; exact oM, by rw [hoO]; exact oNw, ?_, ?_, ?_,
      by rw [hsO, hnO]; exact hsM.1, by rw [hsO, hnO]; exact hsM.2, fun hn => ?_, fun hn => ?_, fun hn => ?_,
      fun hn => ?_⟩
    · rw [eWZ]; unfold Apart; omega_only [wZn, wG]
    · rw [eZZ]; unfold Apart; omega_only [zZn, wG]
    · rw [hoO, eWZ]; unfold Apart; omega_only [oN, wZn, hBW]
    · rw [hoO, eZZ]; unfold Apart; omega_only [oN, zZn, hBW]
    · rw [hoO]; unfold Apart; omega_only [oN, hBW, wG]
    · rw [hnO] at hn; rw [hsO, hnO, eWZ]
      exact hTap hn _ _ (wM0.shift (by omega)) (by omega)
    · rw [hnO] at hn; rw [hsO, hnO, eZZ]
      exact hTap hn _ _ (wM0.shift (by omega)) (by omega)
    · rw [hnO] at hn; rw [hsO, hnO]
      rcases hcap with ⟨hz, -⟩ | ⟨-, -, ht⟩
      · exact absurd hz hn
      · exact ht.g
    · rw [hnO] at hn; rw [hsO, hnO, hoO]
      exact hTap hn _ _ oM0 (by omega)
  -- what the call may change, for every outcome
  let X : BitVec 64 → Prop := fun q => InRange (B m + BitVec.ofNat 64 32) 32 q ∨ st.data.dmem.get? q = none ∨
    InRange base size q ∨ InRange (W m) (stack + 168) q
  have hQX : ∀ d', Mso.Post st.data d' → SameOutside st.data.dmem d'.dmem X ∧ Saved st.data d' :=
    fun d' hq => ⟨hq.2.2.2.2.2.1.mono fun q h => by
      rcases h with h | h | h | h | h
      · exact .inl (by rwa [hoO] at h)
      · right; left
        rcases Nat.eq_zero_or_pos (Mso.nOf st.data) with h0' | hpos
        · rw [h0'] at h; unfold InRange at h; omega
        · obtain ⟨-, -, hF, -⟩ := hq.2.2.2.1.2 (by omega)
          obtain ⟨j, hj, e⟩ := inR_ex h
          rw [e]
          exact hF.2.1 j hj
      · exact .inr (.inr (.inl h))
      · rw [eWZ, inRange_iff (by omega_only [wZn, w0]), wZn] at h
        exact .inr (.inr (.inr ((inW hpre (by omega)).mpr (by omega_only [h]))))
      · rw [eZZ, inRange_iff (by omega_only [zZn, w0]), zZn] at h
        exact .inr (.inr (.inr ((inW hpre (by omega)).mpr (by omega_only [h])))), hq.2.2.2.2.2.2⟩
  -- a byte of the frame at or above `B + 64`, or a word of the caller, is outside `X`
  have hXfr : ∀ q, (B m).toNat + 8 ≤ q.toNat → q.toNat < (B m).toNat + 216 →
      ¬((B m).toNat + 32 ≤ q.toNat ∧ q.toNat < (B m).toNat + 64) → ¬X q := fun q h1 h2 h3 hx => by
    rcases hx with h | h | h | h
    · rw [inRange_iff (by omega_only [oN, hBW, w0]), oN] at h; exact h3 h
    · have := frame_map hpre hk ⟨by omega, h2⟩
      rw [h] at this; exact absurd this (by decide)
    · rw [inRange_iff (by omega_only [b0])] at h; omega_only [h, h1, h2, hBW, wG]
    · rw [inW hpre (by omega)] at h; omega_only [h, h1, hBW]
  refine CallFrame.step hI.cf hpc hmso hP hQX (fun q hq j hj => ?_) fun st2 hpc2 hsp2 hq hcf2 hcs2 => .done _ ?_
  · have ho := ws_off hq
    have e := ws_nat hpre (o := q.1) (j := j) (by omega)
    exact hXfr _ (by omega) (by omega) (by omega)
  obtain ⟨hw0, hw16, hw24, hbk, hoffs, hfr, hsv⟩ := hq
  obtain ⟨hf2, -⟩ := hQX _ ⟨hw0, hw16, hw24, hbk, hoffs, hfr, hsv⟩
  have hk2 : Kept st.data.dmem st2.data.dmem := hsv.2.1
  rw [hoO] at hw0 hw16 hw24
  have hblk : Mso.blk st.data st2.data = word st2.data.dmem (B m + BitVec.ofNat 64 32 + BitVec.ofNat 64 8) := by
    unfold Mso.blk; rw [hoO]
  rw [hblk] at hbk hoffs
  rw [hnO] at hoffs
  -- the sizes as the slice's kappas
  have hso : stackOffsets (sOf st.data) (nT m i) = soT m i := by
    refine stackOffsets_congr fun j hj => ?_
    unfold sOf
    rw [hsO]
    exact hcp (by omega) j hj
  have hBk : ∀ t < i, nT m t ≠ 0 → ∀ j < 8 * nT m t, ¬X (blkW m st.data.dmem t + BitVec.ofNat 64 j) :=
    fun t ht hn j hj hx => by
      have hl := hI.lay t ht
      rcases hx with h | h | h | h
      · exact hl.blk_notW hpre hn hj (Nat.le_refl _) (out_inW hpre h (by omega) (Nat.le_refl _))
      · have := hl.blk_map hn hj
        unfold blkW slot at h
        rw [h] at this; exact absurd this (by decide)
      · exact hl.blk_notG hn hj h
      · exact hl.blk_notW hpre hn hj (by omega) h
  have hS : ∀ t < i, ∀ j < 32, ¬X (slot m t + BitVec.ofNat 64 j) := fun t ht j hj => by
    have e := ws_nat hpre (o := 64 + 32 * t) (j := j) (by omega)
    exact hXfr _ (by unfold slot; omega) (by unfold slot; omega) (by unfold slot; omega)
  have h24 : ∀ j < 8, ¬X (B m + BitVec.ofNat 64 24 + BitVec.ofNat 64 j) := fun j hj => by
    have e := ws_nat hpre (o := 24) (j := j) (by omega)
    exact hXfr _ (by omega) (by omega) (by omega)
  have hcap2 : word st2.data.dmem (B m + BitVec.ofNat 64 24) = word st.data.dmem (B m + BitVec.ofNat 64 24) :=
    hf2.word h24
  refine ⟨hpc2, hlt, hI.keep hcf2 hf2 (fun q h => ?_) hS hBk hk2, by
    rw [rsp_back (o := 0) (by rw [hsp]; exact (BitVec.add_zero _).symm) hsp2],
    by rw [hcs2 _ rfl, hbp], by rw [hcs2 _ rfl, h14], ⟨hw0.trans hdx, hw16.trans hdx, by rw [hw24, hnO, hso], ?_⟩,
    ?_, ?_⟩
  · rcases h with h | h | h | h
    · exact .inl (out_inW hpre h (by omega_only []) (by omega_only []))
    · exact .inr (.inr (noneOfKept hk h))
    · exact .inr (.inl h)
    · exact .inl (inW_mono' hpre h)
  · -- the block
    obtain ⟨hz, hnz⟩ := hbk
    refine ⟨fun hn => by rw [← hnO] at hn; exact hz hn, fun hn => ?_, fun j hj => by rw [hoffs j hj, hso]⟩
    obtain ⟨q0, q8, hF, -⟩ := hnz (by rw [hnO]; exact hn)
    rw [hnO] at hF
    exact ⟨q0, q8, hF.1, hF.2.2.1, hF.2.2.2, fun j hj => noneOfKept hk (hF.2.1 j hj)⟩
  · -- the temporary
    rw [hcs2 _ rfl, h13]
    rcases hcap with ⟨hz, hc⟩ | ⟨hn, hc, ht⟩
    · exact .inl ⟨hz, hcap2.trans hc⟩
    · refine .inr ⟨hn, hcap2.trans hc, ht.keep hf2 hS hk2 ?_⟩
      obtain ⟨-, hnz⟩ := hbk
      obtain ⟨-, -, hF, hadd⟩ := hnz (by rw [hnO]; exact hn)
      refine hadd.2 p fun he => ?_
      have := ht.map 0 (by omega)
      rw [BitVec.add_zero, he] at this
      have h0' := hF.2.1 0 (by rw [hnO]; omega)
      rw [BitVec.add_zero] at h0'
      rw [h0'] at this
      exact absurd this (by decide)
  · -- the temporary apart from the output's block
    intro hn
    rw [hcs2 _ rfl, h13]
    rcases hcap with ⟨hz, -⟩ | ⟨-, -, ht⟩
    · exact absurd hz hn
    · obtain ⟨-, hnz⟩ := hbk
      obtain ⟨-, -, hF, -⟩ := hnz (by rw [hnO]; exact hn)
      rw [hnO] at hF
      exact (freshApart hF.2.1 hF.1 ht.map (by omega) (by omega)).elim Or.inr Or.inl

end

end X86.Pilot.TryMap
