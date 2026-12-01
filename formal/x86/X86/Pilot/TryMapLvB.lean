module

public import X86.Pilot.TryMapLvDefs
public meta import X86.Code.F.Try_map_cffc5a46
public meta import X86.Sym

/-!
# `[&[Block]; 3]::map(layout)` with the registry kept: the copy loop and `stack_offsets`

`loopStepLv`, `msoCallLv`, `msoStepLv`: `TryMap.loopStep`, `msoCall`, `msoStep` carrying `Lv`; back from
`stack_offsets` also the output's block live (`LvL` at `B + 32`), from `Mso.PostLv` (`Adds`, or `Same` for an empty
slice).
-/

namespace X86.Pilot.TryMap

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.Mso X86.Pilot.ZeroedKit X86.Pilot.TryMapLv
open X86.Pilot.TmWalks (K)

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The call to `stack_offsets`** from the frame's base, `sizes` (RSI, also in R13) the temporary or 8. -/
theorem msoCallLv {k i : Nat} {env : Env} {st : MachineState} {m : MachineData} (hpre : Pre m)
    (hmso : Spec (Labels.label msoL) Mso.Pre Mso.PostLv) (hpc : Stop.Ok env k st (.call msoL 57)) (hlt : i < 3)
    (hI : Inv m i st.data) (hlv : Lv m i st.data.dmem) (hsp : rspOf st.data = B m)
    (hdi : st.data.regs.get64 .rdi = B m + BitVec.ofNat 64 32)
    {p : BitVec 64} (hsi : st.data.regs.get64 .rsi = p) (h13 : st.data.regs.get64 .r13 = p)
    (hdx : st.data.regs.get64 .rdx = nW m i) (hbp : st.data.regs.get64 .rbp = BitVec.ofNat 64 i)
    (h14 : st.data.regs.get64 .r14 = arrOf m + BitVec.ofNat 64 (16 * i))
    (hcap : TmpCap m i st.data.dmem p)
    (hcp : nT m i ≠ 0 → ∀ t < nT m i, word st.data.dmem (p + BitVec.ofNat 64 (8 * t)) = kap m i t) :
    Eventually (stepX) (fun st' => MS k m i st' ∧ Lv m i st'.data.dmem ∧
      LvL m st'.data.dmem (B m + BitVec.ofNat 64 32) i ∧ OA m st'.data.dmem i) st := by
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
  have hQX : ∀ d', Mso.PostLv st.data d' → SameOutside st.data.dmem d'.dmem X ∧ Saved st.data d' :=
    fun d' ⟨hq, _⟩ => ⟨hq.2.2.2.2.2.1.mono fun q h => by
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
  refine CallFrame.step hI.cf hpc hmso hP hQX (fun q hq j hj => ?_) fun st2 hpc2 hsp2 hqL hcf2 hcs2 => ?_
  · have ho := ws_off hq
    have e := ws_nat hpre (o := q.1) (j := j) (by omega)
    exact hXfr _ (by omega) (by omega) (by omega)
  obtain ⟨hq, hq0⟩ := hqL
  obtain ⟨hw0, hw16, hw24, hbk, hoffs, hfr, hsv⟩ := hq
  obtain ⟨hf2, -⟩ := hQX _ ⟨⟨hw0, hw16, hw24, hbk, hoffs, hfr, hsv⟩, hq0⟩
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
  have hLv : Lv m i st2.data.dmem := by
    by_cases hn : nT m i = 0
    · exact hlv.walk (hq0 (by rw [hnO]; exact hn)) (blkW_off hf2 hS)
    · obtain ⟨-, -, hF, hadd⟩ := hbk.2 (by rw [hnO]; exact hn)
      rw [hnO] at hF hadd
      exact hlv.call hadd.keep (fun q hq => ne_fresh (by omega) hF.2.1 (hk q hq))
        (fun t ht hn' => blk_ne (hI.lay t ht) hn' (by omega) hF.2.1) (blkW_off hf2 hS)
  have hLvO : LvL m st2.data.dmem (B m + BitVec.ofNat 64 32) i := fun hn => by
    obtain ⟨-, -, -, hadd⟩ := hbk.2 (by rw [hnO]; exact hn)
    rw [hnO] at hadd
    exact hadd.new
  have hOA : OA m st2.data.dmem i := fun hn t ht hn' => by
    obtain ⟨-, -, hF, -⟩ := hbk.2 (by rw [hnO]; exact hn)
    rw [hnO] at hF
    rw [blkW_off hf2 hS t ht]
    obtain ⟨-, -, -, pM, -, -⟩ := (hI.lay t ht).2.2.2.2.1 hn'
    exact freshApart hF.2.1 hF.1 pM (by omega) (by omega)
  refine .done _ ⟨⟨hpc2, hlt, hI.keep hcf2 hf2 (fun q h => ?_) hS hBk hk2, by
    rw [rsp_back (o := 0) (by rw [hsp]; exact (BitVec.add_zero _).symm) hsp2],
    by rw [hcs2 _ rfl, hbp], by rw [hcs2 _ rfl, h14], ⟨hw0.trans hdx, hw16.trans hdx, by rw [hw24, hnO, hso], ?_⟩,
    ?_, ?_⟩, hLv, hLvO, hOA⟩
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

namespace X86.Pilot.TryMapLv

open X86 X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Code.F.Try_map_cffc5a46 X86.Pilot.TmWalks X86.Pilot.TryMap

@[expose] public section

variable [AllocModel] [XHostV]

/-- **The call to `stack_offsets`** and back. -/
theorem msoStepLv {k : Nat} (hp : Placed code k) (hmso : Spec (Labels.label msoL) Mso.Pre Mso.PostLv)
    {m : MachineData} (hpre : Pre m) {i : Nat} (st : MachineState) (hM : MP k m i st) (hlv : Lv m i st.data.dmem) :
    Eventually (stepX) (fun st' => MS k m i st' ∧ Lv m i st'.data.dmem ∧
      LvL m st'.data.dmem (B m + BitVec.ofNat 64 32) i ∧ OA m st'.data.dmem i) st := by
  have hk := hM.inv.cf.kept
  obtain ⟨hBm, hBn⟩ := frame_ok hpre hk
  have hBn' := hBn
  unfold NoWrap at hBn'
  let E := Env.ofMachine st.data [(B m, 216)] (fun _ => 0) (Host.addrOf (k + 57)).toBitVec
  have hwf : E.WF := by env_with [⟨hBm, hBn⟩] [hBn']
  have hm : Match E S52 st.data := by match_with using [S52] [hM.rsp, hM.rbx] []
  ok_split w52_ok with hkp hdx hsi hdi hsp hra hww hr
  walk_open hp w52 hwf hM.pc hm [] [] as st1 hm1 hc1 hpc1
  obtain ⟨hI1, hf1⟩ := Inv.walk hpre (by have := hM.lt; omega) hM.inv hm1 hwf hww rfl (by decide)
    (by simp [wordsAvoid, ws]) (by simp)
  have hfw := frR hm1 hwf hww (r := 0) rfl (by decide)
  have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
  have h24 : word st1.data.dmem (B m + BitVec.ofNat 64 24) = word st.data.dmem (B m + BitVec.ofNat 64 24) :=
    word_off hfw (by omega_only [hBn']) (by decide)
  refine msoCallLv hpre hmso hpc1 hM.lt hI1 (hlv.walk (fr_live hpre hf1) (blkW_walk hf1))
    ((reg_of hm1 hsp).trans (ptr0 rfl))
    ((reg_of hm1 hdi).trans (eval_ptr rfl 32)) (p := st.data.regs.get64 .r13) (reg_of hm1 hsi)
    (reg_all hm1 hkp (by simp)) ((reg_of hm1 hdx).trans hM.r12) ((reg_all hm1 hkp (by simp)).trans hM.rbp)
    ((reg_all hm1 hkp (by simp)).trans hM.r14) ?_ fun hn t ht => ?_
  · rcases hM.cap with ⟨hz, hc⟩ | ⟨hn, hc, ht⟩
    · exact .inl ⟨hz, h24.trans hc⟩
    · exact .inr ⟨hn, h24.trans hc, ht.walk hpre hf1 hk1⟩
  · rcases hM.cap with ⟨hz, -⟩ | ⟨-, -, htm⟩
    · exact absurd hz hn
    · rw [htm.word_fr hpre hf1 (by omega)]
      exact hM.cp hn t ht

/-- **A turn of the copy loop**: word `j` copied, to the next head or the call to `stack_offsets`. -/
theorem loopStepLv {k : Nat} (hp : Placed code k) {m : MachineData} (hpre : Pre m) {i j : Nat} (st : MachineState)
    (hC : CL k m i j st) (hlv : Lv m i st.data.dmem) :
    Eventually (stepX) (fun st' => (CL k m i (j + 1) st' ∨ MP k m i st') ∧ Lv m i st'.data.dmem) st := by
  have hk := hC.inv.cf.kept
  have hlt := hC.lt
  have hjn := hC.jl
  have hn0 : nT m i ≠ 0 := by omega
  have hn8 := hpre.n8 i hlt
  obtain ⟨hB, hW, h0, w0, wG, b0, -, -, -, -, -, -⟩ := geo hpre
  have hBW := B_W hpre
  obtain ⟨hBm, hBn⟩ := frame_ok hpre hk
  have hBm0 : Mapped m.dmem (B m) 216 := (frame_ok hpre (Kept.refl _)).1
  have ht := hC.tmp
  have bM := hpre.bMap i hlt
  have bN := hpre.bNw i hlt
  have bW := hpre.bW i hlt hn0
  have bG := hpre.bG i hlt hn0
  have tN := ht.nw
  have tG := ht.g
  have tB : Apart (st.data.regs.get64 .r13) (8 * nT m i) (B m) 216 :=
    freshApart ht.fresh ht.nw hBm0 (by omega) (by decide)
  have tK : Apart (st.data.regs.get64 .r13) (8 * nT m i) (bpT m i) (80 * nT m i) :=
    freshApart ht.fresh ht.nw bM (by omega) (by omega)
  have hBn' := hBn
  unfold NoWrap at hBn' bN tN
  unfold Apart at bW bG tG tB tK
  have e1 : (bpT m i + BitVec.ofNat 64 (80 * j + 64)).toNat = (bpT m i).toNat + (80 * j + 64) :=
    toNat_add_ofNat _ _ (by omega_only [bN, hjn])
  have e2 : (st.data.regs.get64 .r13 + BitVec.ofNat 64 (8 * j)).toNat =
      (st.data.regs.get64 .r13).toNat + 8 * j := toNat_add_ofNat _ _ (by omega_only [tN, hjn])
  have b1M : Mapped st.data.dmem (bpT m i + BitVec.ofNat 64 (80 * j + 64)) 8 :=
    (bM.shift (by omega)).of_kept hk
  have b1N : NoWrap (bpT m i + BitVec.ofNat 64 (80 * j + 64)) 8 := by
    unfold NoWrap; omega_only [e1, bN, hjn]
  have t2M : Mapped st.data.dmem (st.data.regs.get64 .r13 + BitVec.ofNat 64 (8 * j)) 8 := ht.map.shift (by omega)
  have t2N : NoWrap (st.data.regs.get64 .r13 + BitVec.ofNat 64 (8 * j)) 8 := by
    unfold NoWrap; omega_only [e2, tN, hjn]
  have b1N' := b1N
  have t2N' := t2N
  unfold NoWrap at b1N' t2N'
  let E := Env.ofMachine st.data [(B m, 216), (bpT m i + BitVec.ofNat 64 (80 * j + 64), 8),
    (st.data.regs.get64 .r13 + BitVec.ofNat 64 (8 * j), 8)] (fun _ => 0) (Host.addrOf (k + 57)).toBitVec
  have hwf : E.WF := by
    env_with [⟨hBm, hBn⟩, ⟨b1M, b1N⟩, ⟨t2M, t2N⟩] [hBn', b1N', t2N', e1, e2, hB, hW, h0, hBW, bW, tB, tK, hjn]
  have hm : Match E S42 st.data := by
    match_with using [S42] [hC.rsp, hC.rbx] []
    · refine alias_nat (o := 0) rfl ?_
      show (st.data.regs.get64 .r15).toNat = _
      rw [hC.r15]
      have h := BitVec.isLt (bpT m i + BitVec.ofNat 64 (80 * j + 64))
      omega_only [h]
    · refine alias_nat (o := 0) rfl ?_
      show (BinOp.apply .add .W64 (st.data.regs.get64 .r13)
        (BinOp.apply .mul .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 8))).toNat = _
      rw [hC.rax, mulN, Nat.mul_comm]
      simp only [BinOp.apply, low_W64, ext_W64, Nat.add_zero]
      exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm
  ok_split w42_ok with hkp hax hbx hsp h15 hw2 hww hr
  have hj64 : j + 1 < 2 ^ 64 := by unfold K at hn8; omega
  -- the block's word `j`
  have hkap : E.load 1 0 8 = kap m i j := by
    rw [load_eq (r := 1) rfl b1M (by decide), BitVec.add_zero]
    refine hC.inv.fr.word fun u hu hx => ?_
    have e3 : (bpT m i + BitVec.ofNat 64 (80 * j + 64) + BitVec.ofNat 64 u).toNat =
        (bpT m i).toNat + (80 * j + 64) + u := by
      rw [← add_ofNat_add, toNat_add_ofNat _ _ (by omega_only [bN, hjn, hu])]; omega
    rcases hx with h | h | h
    · rw [inW hpre (by omega_only []), e3] at h; omega_only [h, bW, hjn, hu]
    · rw [inRange_iff (by omega_only [b0]), e3] at h; omega_only [h, bG, hjn, hu]
    · have := bM (80 * j + 64 + u) (by omega_only [hjn, hu])
      rw [show bpT m i + BitVec.ofNat 64 (80 * j + 64 + u) =
        bpT m i + BitVec.ofNat 64 (80 * j + 64) + BitVec.ofNat 64 u from add_ofNat_add _ _ _, h] at this
      exact absurd this (by decide)
  -- a byte of the frame is not in the temporary
  have hfrT : ∀ q, (B m).toNat ≤ q.toNat → q.toNat < (B m).toNat + 216 →
      ¬InRange (st.data.regs.get64 .r13 + BitVec.ofNat 64 (8 * j)) 8 q := fun q h1 h2 h => by
    rw [inRange_iff t2N', e2] at h
    omega_only [h, h1, h2, tB, hjn]
  have common : ∀ st1 : MachineState, Match E w42.S0 st1.data →
      Inv m i st1.data ∧ rspOf st1.data = B m + BitVec.ofNat 64 8 ∧
      st1.data.regs.get64 .rbp = BitVec.ofNat 64 i ∧
      st1.data.regs.get64 .r14 = arrOf m + BitVec.ofNat 64 (16 * i) ∧
      st1.data.regs.get64 .rbx = B m + BitVec.ofNat 64 32 ∧ st1.data.regs.get64 .r12 = nW m i ∧
      st1.data.regs.get64 .r13 = st.data.regs.get64 .r13 ∧
      st1.data.regs.get64 .rax = BitVec.ofNat 64 (j + 1) ∧
      st1.data.regs.get64 .r15 = bpT m i + BitVec.ofNat 64 (80 * (j + 1) + 64) ∧
      word st1.data.dmem (B m + BitVec.ofNat 64 24) = nW m i ∧
      Tmp m i st1.data.dmem (st.data.regs.get64 .r13) (nT m i) ∧
      (∀ t < j + 1, word st1.data.dmem (st.data.regs.get64 .r13 + BitVec.ofNat 64 (8 * t)) = kap m i t) ∧
      (∀ q, live st1.data.dmem q = live st.data.dmem q) ∧ ∀ t < i, blkW m st1.data.dmem t = blkW m st.data.dmem t := by
    intro st1 hm1
    have hk1 : Kept st.data.dmem st1.data.dmem := hm1.kept hwf
    have hf : SameOutside st.data.dmem st1.data.dmem
        (InRange (st.data.regs.get64 .r13 + BitVec.ofNat 64 (8 * j)) 8) :=
      (hm1.sameOutside_within hwf hww).mono fun q ⟨pp, hpp, b, sz, hb, h1, h2⟩ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpp
        subst hpp
        simp only [E, Env.ofMachine_regions, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        dsimp only at h1 h2
        rw [inRange_iff t2N']
        omega
    have hXm : ∀ q, InRange (st.data.regs.get64 .r13 + BitVec.ofNat 64 (8 * j)) 8 q → m.dmem.get? q = none :=
      fun q h => by
        obtain ⟨u, hu, rfl⟩ := inR_ex h
        rw [← add_ofNat_add]
        exact ht.fresh _ (by omega)
    have hS : ∀ t < i, ∀ u < 32, ¬InRange (st.data.regs.get64 .r13 + BitVec.ofNat 64 (8 * j)) 8
        (slot m t + BitVec.ofNat 64 u) := fun t ht' u hu h => by
      have e := ws_nat hpre (o := 64 + 32 * t) (j := u) (by omega)
      exact hfrT _ (by unfold slot; omega) (by unfold slot; omega) h
    have hlive : ∀ q, live st1.data.dmem q = live st.data.dmem q := MallocKit.live_eq hf fun u hu h => by
      have e4 : (base + BitVec.ofNat 64 u).toNat = base.toNat + u := toNat_add_ofNat _ _ (by omega_only [b0, hu])
      rw [inRange_iff t2N', e2, e4] at h
      omega_only [h, tG, hjn, hu]
    have hcf1 : CallFrame m (B m) (ws m) st1.data :=
      CallFrame.walk hC.inv.cf hm1 hwf hww (r := 0) rfl (by simp [wordsAvoid, ws]) fun q hq hne b sz hb => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
        subst hq
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        unfold Apart
        omega_only [e2, tB, hjn]
    refine ⟨hC.inv.keep hcf1 hf (fun q h => .inr (.inr (hXm q h))) hS (fun t ht' hn u hu h => ?_) hk1,
      (reg_of hm1 hsp).trans (eval_ptr rfl 8), (reg_all hm1 hkp (by simp)).trans hC.rbp,
      (reg_all hm1 hkp (by simp)).trans hC.r14, (reg_of hm1 hbx).trans (eval_ptr rfl 32),
      (reg_all hm1 hkp (by simp)).trans hC.r12, reg_all hm1 hkp (by simp), ?_, ?_,
      (hf.word fun u hu => ?_).trans hC.cap, ht.keep hf hS hk1 (hlive _), fun t htj => ?_, hlive, blkW_off hf hS⟩
    · have hl := hC.inv.lay t ht'
      obtain ⟨-, -, pN, -, -, -⟩ := hl.2.2.2.2.1 hn
      exact (ht.ap t ht' hn).notIn0 ht.nw pN (Nat.le_refl _) hu (h.widen (by omega) ht.nw (by decide))
    · rw [reg_of hm1 hax]
      show BinOp.apply .add .W64 (st.data.regs.get64 .rax) (BitVec.ofNat 64 1) = _
      rw [hC.rax, addN]
    · rw [reg_of hm1 h15]
      show BinOp.apply .add .W64 (BitVec.ofNat 64 80) (st.data.regs.get64 .r15) = _
      rw [hC.r15, add_lit, show 80 * j + 64 + 80 = 80 * (j + 1) + 64 by omega]
    · have e := ws_nat hpre (o := 24) (j := u) (by omega)
      exact hfrT _ (by omega) (by omega)
    · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ htj) with hlt' | rfl
      · rw [hf.word fun u hu h => ?_]
        · exact hC.cp t hlt'
        · rw [← add_ofNat_add, inRange_iff t2N', e2,
            toNat_add_ofNat _ _ (by omega_only [tN, hjn, hlt', hu])] at h
          omega_only [h, hlt', hu]
      · have hw := hm1.word hwf (r := 2) (o := 0) (sz := 8) (by rw [hr]; rfl) rfl (by decide)
        rw [BitVec.add_zero] at hw
        rw [hw, hw2]
        exact hkap
  walk_open hp w42 hwf hC.pc hm [] [] as st1 hm1 hc1 hpc1
  · obtain ⟨hI1, hsp1, hbp1, h141, hbx1, h121, h131, hax1, h151, hcap1, ht1, hcp1, hl1, hb1⟩ := common st1 hm1
    have hne : (nW m i).toNat ≠ j + 1 := by leaf_only hc1 [hC.r12, hC.rax, addN] [hj64]
    have enT : nT m i = (nW m i).toNat := rfl
    refine .done _ ⟨.inl ⟨hpc1, hlt, by omega_only [hjn, hne, enT], hI1, hsp1, hbp1, h141, hbx1, h121, hax1, h151,
      hcap1,
      by rw [h131]; exact ht1, by rw [h131]; exact hcp1⟩, hlv.walk hl1 hb1⟩
  · obtain ⟨hI1, hsp1, hbp1, h141, hbx1, h121, h131, -, -, hcap1, ht1, hcp1, hl1, hb1⟩ := common st1 hm1
    have heq : (nW m i).toNat = j + 1 := by leaf_only hc1 [hC.r12, hC.rax, addN] [hj64]
    refine .done _ ⟨.inr ⟨hpc1, hlt, hI1, hsp1, hbp1, h141, hbx1, h121, by rw [h131]; exact .inr ⟨hn0, hcap1, ht1⟩,
      fun _ t htn => by
        rw [h131]
        have enT : nT m i = (nW m i).toNat := rfl
        exact hcp1 t (by omega_only [htn, heq, enT])⟩, hlv.walk hl1 hb1⟩

end

end X86.Pilot.TryMapLv
