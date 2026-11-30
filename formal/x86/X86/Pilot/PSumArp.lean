module

public import X86.Pilot.PSumFoldKit
public import X86.Pilot.PSumSpec
public import X86.Pilot.RoundTr
public meta import X86.Code.F.Sumcheck_product_sumcheck
public meta import X86.Sym

/-!
# `sumcheck::product_sumcheck`: the round's polynomial (154 to 167)

`w154` writes `[c0, 0, c2]` at 104 and calls `add_round_poly(ps, &coeffs, 3, false)` (`RoundPoly`'s contract): with
`fixed = 1` it sends `c0` and `c2` (`doneL`), so the transcript after is the one before with both sent (`arp_ps`);
the stream's block may move (`afterNew` with `ol = [stream]`, `H` the prover state's last 232 bytes).
-/

namespace X86.Pilot.PSumArp

open X86 X86.Sym X86.Cfg X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.StackOpenModel X86.Pilot.PSum X86.Pilot.PSumDefs X86.Pilot.PSumCuts X86.Pilot.PSumKit X86.Pilot.PSumKeep
  X86.Pilot.PSumStep X86.Pilot.PSumSmp X86.Pilot.PSumFreeKit X86.Pilot.PSumNewKit X86.Pilot.PSumFoldKit
  X86.Pilot.PSumWalks X86.Code.F.Sumcheck_product_sumcheck
open X86.Pilot.StackOpenDefs (psOf PSOk at')
open X86.Pilot.ADCallees (InAny blkR ImgByte)

@[expose] public section

theorem lo_toV (x : P) : FieldPowers.lo (toV x) = x.1 := EqTableSerial.toV_lo x
theorem hi_toV (x : P) : FieldPowers.hi (toV x) = x.2 := EqTableSerial.toV_hi x

/-- `add_round_poly` with `eq` false sends the first and the last of three. -/
theorem doneL3 {m : MachineData} (h : RoundPoly.eqOf m = 0) :
    RoundPoly.doneL m 3 = [RoundPoly.elemAt m 0, RoundPoly.elemAt m 2] := by
  simp [RoundPoly.doneL, RoundPoly.fixOf, h, List.range_succ]

section
variable [AllocModel] [XHost]

/-- **`add_round_poly`'s precondition** at the call (RSP 8 below `B`, after a walk inside `Scr`). -/
theorem arpPre {k : Nat} {m : MachineData} (hpre : Pre m) {g : G} {st : MachineState} (hA : At154 k m g st)
    {d : MachineData} (hf : SameOutside st.data.dmem d.dmem (Scr m)) (hk : Kept st.data.dmem d.dmem)
    (hsp : rspOf d = r0 m + BitVec.ofNat 64 8) (hdf : d.df = st.data.df) (hself : RoundPoly.selfOf d = psP m)
    (hxs : RoundPoly.xsP d = B m + BitVec.ofNat 64 104) (hn3 : RoundPoly.nOf d = 3) (heq : RoundPoly.eqOf d = 0) :
    RoundPoly.Pre d := by
  have bd := hA.rd.bd
  obtain ⟨hsp0, hhi, hb0, hr0, hs0, hsz0, hal0⟩ := geo hpre
  have hK : KS = 856 := rfl
  obtain ⟨fr2, ko2, -, -, -⟩ := stkOut hpre bd (inStk_scr hpre) hf hk
  have mem2 : Mem m d.dmem (vs0 m) := hA.rd.mem.keep0 hpre (inStk_scr hpre) hf hk ((inStk_scr hpre).hdr hpre)
  have hs2 : (rspOf d).toNat = (rspOf m).toNat - 208 := by
    rw [hsp, toNat_add_ofNat _ _ (by omega_only [hsp0, hhi, hK, hr0]), hr0]; omega_only [hsp0, hK]
  have hW : (W 648 d).toNat = (rspOf m).toNat - 208 - (stack + 648) := by
    unfold W; rw [toNat_below (by omega_only [hs2, hsp0, hK]), hs2]
  have hst2 : Mapped d.dmem (Stack m).1 (Stack m).2 := fun j hj =>
    ko2 _ (notBlk0 hpre (r := Stack m) (by simp [wrL]) (inRange_add hpre.sN hj)) (hpre.sM j hj)
  have hSG := hpre.sG
  unfold Apart at hSG
  rw [hs0, hsz0] at hSG
  have hpN := ps_nw hpre
  unfold NoWrap at hpN
  have hpS : Apart (Stack m).1 (Stack m).2 (psP m) 256 :=
    PSumHead.sep_at hpre.sep (i := 0) (j := 2) (by decide) rfl rfl (by simp [Stack]) (by simp)
  unfold Apart at hpS
  rw [hs0, hsz0] at hpS
  have hpM : Mapped d.dmem (psP m) 256 := fun j hj =>
    ko2 _ (notBlk0 hpre (r := (psP m, 256)) (by simp [wrL]) (inRange_add (ps_nw hpre) hj))
      ((hpre.wMap (psP m, 280) (by simp)).1 j (by omega))
  have hvS := mem2.vec (sV m) (by simp [vs0])
  have hv : RoundPoly.vOf d = sV m := by unfold RoundPoly.vOf sV at'; rw [hself]
  have hcM : RoundPoly.capM d = capAt d.dmem (sV m) := by unfold RoundPoly.capM; rw [hv]
  have hpM' : RoundPoly.ptrM d = ptrAt d.dmem (sV m) := by unfold RoundPoly.ptrM; rw [hv]
  have hcp := hvS.capOk
  have hblk : RoundPoly.capM d ≠ 0 → blkR d.dmem (sV m) 16 = (RoundPoly.ptrM d, RoundPoly.capM d * 16) := by
    intro h0; rw [hcM] at h0 ⊢; rw [hpM']; simp only [blkR, blkAt, h0, ↓reduceIte]
  have sepB : ∀ r ∈ wrL m, RoundPoly.capM d ≠ 0 → r.2 ≠ 0 →
      Apart r.1 r.2 (RoundPoly.ptrM d) (RoundPoly.capM d * 16) := fun r hr h0 h1 => by
    have h := (List.pairwise_append.mp mem2.sep).2.2 r hr _ (List.mem_map_of_mem (show sV m ∈ vs0 m by simp [vs0]))
    rw [hblk h0] at h
    exact h h1 (by rw [hcM] at h0 ⊢; omega_only [h0])
  have hrcS : Apart (KeccakF.tbl KeccakF.rcL) 192 (Stack m).1 (Stack m).2 :=
    ADEqT.apart_img rcImg (by decide) (by decide) hpre.imgSep (r := Stack m) (by simp [wrL]) hpre.sN
      (by rw [hsz0]; omega_only [])
  have hrcP : Apart (KeccakF.tbl KeccakF.rcL) 192 (psP m) 256 :=
    ADEqT.apart_img rcImg (by decide) (by decide) hpre.imgSep (r := (psP m, 256)) (by simp [wrL]) (ps_nw hpre)
      (by simp)
  unfold Apart at hrcS
  rw [hs0, hsz0] at hrcS
  have hrcB := (ImageFacts.keccakF_tables hpre.img).1
  have hl : KeccakF.rcBytes.length = 192 := by decide +kernel
  have hov := ov_nat hpre (m := m)
  have hxT : (RoundPoly.xsP d).toNat = (rspOf m).toNat - 200 + 104 := by rw [hxs]; exact hov
  have hlen := hA.tr.slen
  have hfuel := hA.rd.gk.fuel
  have hpl : g.pt.length ≤ lenAt m.dmem (aV m) := by
    have : (aOf m).length = lenAt m.dmem (aV m) := vecP_len _ _
    omega_only [this, hfuel]
  have hfit := hpre.fitS
  have hstk : Stk 648 d := ⟨by omega_only [hs2, hsp0, hK],
    stack_part hpre hst2 (by rw [hW, hs0]; omega_only [hsp0, hK]) (by rw [hW, hs0, hsz0]; omega_only [hsp0, hK]),
    by unfold NoWrap; rw [hW]; omega_only [hhi, hsp0, hK],
    by unfold Apart; rw [hW]; omega_only [hSG, hsp0, hK], hdf.trans (bd.df.trans hpre.df)⟩
  have hrcAt : BytesAt d.dmem (KeccakF.tbl KeccakF.rcL) KeccakF.rcBytes := by
    intro i hi
    rw [← hrcB i hi]
    refine fr2 _ fun hw => ?_
    have himg : ImgByte (KeccakF.tbl KeccakF.rcL + BitVec.ofNat 64 i) :=
      ADEqT.imgByte_of rcImg (by decide) (by rw [← hl]; exact hi)
    obtain ⟨h1, h2⟩ := img_notWr hpre himg
    rcases hw with hw | hw | hw
    · exact h1 hw
    · exact h2 hw
    · rw [hrcB i hi] at hw; cases hw
  have hrcBk : RoundPoly.capM d ≠ 0 →
      Apart (KeccakF.tbl KeccakF.rcL) 192 (RoundPoly.ptrM d) (RoundPoly.capM d * 16) := by
    intro h0
    refine apart_of_out hpre.rcN (by decide) (by rw [hcM] at h0 ⊢; omega_only [h0]) fun i hi hin => ?_
    have hnb := mem2.nb (sV m) (by simp [vs0])
    rw [hblk h0] at hnb
    obtain ⟨j, hj, he⟩ := inOff hin
    have himg := ADEqT.imgByte_of rcImg (by decide) hj
    have hsome : (m.dmem.get? (KeccakF.tbl KeccakF.rcL + BitVec.ofNat 64 j)).isSome := by
      rw [hrcB j (by rw [hl]; exact hj)]; rfl
    rcases hnb i hi with h | h <;> rw [he] at h
    · exact (img_notWr hpre himg).2 h
    · rw [h] at hsome; cases hsome
  have hfitA : RoundPoly.lenM d + RoundPoly.nOf d < 2 ^ 58 := by
    rw [hn3]
    unfold RoundPoly.lenM; rw [hv]
    have e := (hdr_keep hf ((inStk_scr hpre).hdr hpre (sV m) (by simp [vs0]))).2.2
    rw [e, hlen]
    omega_only [hfit, hpl]
  have hbW : RoundPoly.capM d ≠ 0 → Apart (RoundPoly.ptrM d) (RoundPoly.capM d * 16) (W 648 d) (stack + 656) :=
    fun h0 => by
      have h := sepB (Stack m) (by simp [wrL]) h0 (by simp [Stack])
      unfold Apart at h ⊢; rw [hs0, hsz0] at h; rw [hW]; omega_only [h, hsp0, hK]
  have hxW : Apart (RoundPoly.xsP d) (16 * RoundPoly.nOf d) (W 648 d) (stack + 656) := by
    rw [hn3]; unfold Apart; rw [hxT, hW]; omega_only [hsp0, hK]
  have hxB : RoundPoly.capM d ≠ 0 → Apart (RoundPoly.xsP d) (16 * RoundPoly.nOf d) (RoundPoly.ptrM d)
      (RoundPoly.capM d * 16) := fun h0 => by
    rw [hn3]
    have h := sepB (Stack m) (by simp [wrL]) h0 (by simp [Stack])
    unfold Apart at h ⊢; rw [hs0, hsz0] at h; rw [hxT]; omega_only [h, hsp0, hK]
  refine ⟨hstk, by omega_only [hs2, hal0, hsp0, hK], by rw [hself]; exact mem2.ground,
    by unfold RoundPoly.t0; rw [hself]; exact mem2.n4, by rw [hself]; exact hpM, by rw [hself]; exact ps_nw hpre,
    by rw [hself]; exact hpre.pG, by rw [hself]; unfold Apart; rw [hW]; omega_only [hpS, hsp0, hK],
    by rw [hv]; exact hvS, hbW, fun h0 => by rw [hself]; exact (sepB (psP m, 256) (by simp [wrL]) h0 (by simp)).symm,
    hrcAt, hpre.rcN, by rw [hself]; exact hrcP, by unfold Apart; rw [hW]; omega_only [hrcS, hsp0, hK], hpre.rcG,
    hrcBk, ?_, ?_, ?_, hxW, ?_, hxB, hfitA, by unfold RoundPoly.eqOf at heq ⊢; omega_only [heq],
    by rw [hn3]; decide⟩
  · rw [hxs, hn3]
    exact stack_part hpre hst2 (by rw [show B m + BitVec.ofNat 64 104 = oV m from rfl, hov, hs0]; omega_only [hsp0, hK])
      (by rw [show B m + BitVec.ofNat 64 104 = oV m from rfl, hov, hs0, hsz0]; omega_only [hsp0, hK])
  · rw [hn3]; unfold NoWrap; rw [hxT]; omega_only [hhi, hsp0, hK]
  · rw [hn3, hself]; unfold Apart; rw [hxT]; omega_only [hpS, hsp0, hK]
  · rw [hn3]; unfold Apart; rw [hxT]; omega_only [hSG, hsp0, hK]

end

end

end X86.Pilot.PSumArp
