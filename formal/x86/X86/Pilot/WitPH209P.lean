module

public import X86.Pilot.WitPH209A

/-!
# `Witness::prove`'s head: `slot_weights`' precondition at its call (directive 218)

A call site (`CS`, the return address written) with the output slot at region 0's 8256 (frame 8224), the claim at
1472 (frame 1440), `n_log`, `segments`, `first = 1`, `count = segments - 1`: `OSW.Pre D` (`oswPre`), the window
`stack + D + 888` bytes below the call within the callees' stack.
-/

namespace X86.Pilot.WitPHead

open X86 X86.Sym X86.Model X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
  X86.Pilot.WitPModel X86.Pilot.WitPDefs X86.Pilot.WitPCuts
open X86.Pilot.StackOpenDefs (at' esAt vecE eAt)
open X86.Pilot.WitPChal (G geo stackPart stack_in bd_stk run_ok)

@[expose] public section

section
variable [XHostV] [AllocModel]

/-- A frame word through the walk to a call site. -/
theorem csWord {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {st st1 : MachineState} {L : Nat} (h : CS m L st st1) {x : Nat} (h1 : 24 + L ≤ x) (h2 : x + 8 ≤ 87936) :
    word st1.data.dmem (G m + BitVec.ofNat 64 x) = word st.data.dmem (G m + BitVec.ofNat 64 x) := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have hL := h.L2
  refine h.f1.word fun j hj hc => ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, inRange_iff (by rw [toNat_add_ofNat _ _ (by omega)]; omega),
    toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at hc
  omega

omit [XHostV] [AllocModel] in
/-- A part of a range that does not wrap does not wrap. -/
theorem nwSub {p : BitVec 64} {n o l : Nat} (hN : NoWrap p n) (h : o + l ≤ n) : NoWrap (p + BitVec.ofNat 64 o) l := by
  unfold NoWrap at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

omit [XHostV] [AllocModel] in
/-- A part of a range apart from another is apart from it. -/
theorem apartSub {p b : BitVec 64} {n o l k : Nat} (hA : Apart p n b k) (hN : NoWrap p n) (h : o + l ≤ n) :
    Apart (p + BitVec.ofNat 64 o) l b k := by
  unfold Apart NoWrap at *
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

/-- An owned block apart from a part of the stack, its offset range. -/
theorem blkApart {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {m : MachineData} (hpre : Pre C R K m)
    {p b : BitVec 64} {n k o l : Nat} (hn : 0 < n) (hk : 0 < k) (hF : FreshB m p n) (hN : NoWrap p n)
    (hol : o + l ≤ n) (h1 : (rspOf m).toNat - (stack + 87976 + K) ≤ b.toNat) (h2 : b.toNat + k ≤ (rspOf m).toNat + 8) :
    Apart (p + BitVec.ofNat 64 o) l b k :=
  apartSub (freshApart hK hpre hn hk hF h1 h2) hN hol

/-- **`slot_weights`' precondition at its call site.** -/
theorem oswPre {C : Callees} {R : Rep C} {K : Nat} (hK : 400 ≤ K) {D : Nat} (hD : D + 888 ≤ K)
    {m : MachineData} (hpre : Pre C R K m) {seg rl : List V} {st st1 : MachineState} (bd : Body K m st)
    (h : CS m 8 st st1) (hsgL : seg.length = (shapeOf m).segLog)
    (hpt : OwnV m st.data.dmem (G m + BitVec.ofNat 64 1472) ((instOf m).drop 4 ++ seg))
    (hwt : OwnV m st.data.dmem (G m + BitVec.ofNat 64 1496) (firstM (instOf m) seg rl).weights)
    (hdi : OSW.outOf st1.data = G m + BitVec.ofNat 64 8256) (hsi : reg st1.data .rsi = ilen m)
    (hdx : reg st1.data .rdx = BitVec.ofNat 64 (shapeOf m).segments)
    (hcx : OSW.clOf st1.data = G m + BitVec.ofNat 64 1472) (hr8 : reg st1.data .r8 = BitVec.ofNat 64 1)
    (hr9 : reg st1.data .r9 = BitVec.ofNat 64 ((shapeOf m).segments - 1))
    (hz : (Labels.label EqTabWalks.taskL).toBitVec.toNat < 2 ^ 32) : OSW.Pre D st1.data := by
  have gm := geo hpre (by omega)
  have hg := gm.g
  have h0 := gm.h0
  have h8 := gm.h8
  have a1 := gm.al1
  have a2 := gm.al2
  have hga := gm.ga
  have hok := run_ok hpre
  have hsh := hpre.sh
  have hn9 := hsh.nLog
  have s1 : 1 ≤ (shapeOf m).segments := (shArith hsh).1
  have hseg24 : (shapeOf m).segments ≤ 24 := (shArith hsh).2.2.2.2.2
  have hsl5 := segLog_le5 hsh
  -- the registers
  have hr1 : (rspOf st1.data).toNat = (G m).toNat + 24 := by rw [h.sp, toNat_add_ofNat _ _ (by omega)]
  have g1 : stack + D + 880 ≤ (G m).toNat + 24 := by omega_only [hg, a1, a2, h0, hD, hK]
  have g2 : (rspOf m).toNat - (stack + 87976 + K) ≤ (G m).toNat + 24 - (stack + D + 880) := by
    omega_only [hg, a1, a2, h0, hD]
  have g3 : (G m).toNat + 32 ≤ (rspOf m).toNat + 8 := by omega_only [hg, a1, a2]
  have hnl : OSW.nLog st1.data = (shapeOf m).nLog := by
    unfold OSW.nLog; rw [hsi]; exact hok.1
  have hsg : OSW.segs st1.data = (shapeOf m).segments := by
    unfold OSW.segs; rw [hdx, BitVec.toNat_ofNat]; omega
  have hf1 : OSW.fOf st1.data = 1 := by unfold OSW.fOf; rw [hr8]; rfl
  have hc1 : OSW.cOf st1.data = (shapeOf m).segments - 1 := by
    unfold OSW.cOf; rw [hr9, BitVec.toNat_ofNat]; omega
  have hsl : OSW.slotLog st1.data = (shapeOf m).slotLog := by
    unfold OSW.slotLog Shape.slotLog; rw [hsg, log2CeilN_eq]
  -- the claim's words
  have cw : ∀ x, 1472 ≤ x → x + 8 ≤ 1520 → word st1.data.dmem (G m + BitVec.ofNat 64 x) =
      word st.data.dmem (G m + BitVec.ofNat 64 x) := fun x h1 h2 => csWord hK hpre h (by omega) (by omega)
  have e8 : ∀ a b : Nat, G m + BitVec.ofNat 64 a + BitVec.ofNat 64 b = G m + BitVec.ofNat 64 (a + b) :=
    fun a b => by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hptP : OSW.ptP st1.data = ptrAt st.data.dmem (G m + BitVec.ofNat 64 1472) := by
    unfold OSW.ptP ptrAt; rw [hcx, e8]; exact cw _ (by decide) (by decide)
  have hptL : OSW.ptL st1.data = lenAt st.data.dmem (G m + BitVec.ofNat 64 1472) := by
    unfold OSW.ptL lenAt; rw [hcx, e8, cw _ (by decide) (by decide)]
  have hwP : OSW.wP st1.data = ptrAt st.data.dmem (G m + BitVec.ofNat 64 1496) := by
    unfold OSW.wP ptrAt; rw [hcx, e8, e8]; exact cw _ (by decide) (by decide)
  have hwL : OSW.wL st1.data = lenAt st.data.dmem (G m + BitVec.ofNat 64 1496) := by
    unfold OSW.wL lenAt; rw [hcx, e8, e8, cw _ (by decide) (by decide)]
  -- the point
  obtain ⟨pV, pE, pF⟩ := hpt
  have pLen : lenAt st.data.dmem (G m + BitVec.ofNat 64 1472) = ((shapeOf m).nLog - 4) + (shapeOf m).segLog := by
    have := congrArg List.length pE
    simp only [vecE, esAt, List.length_map, List.length_range, List.length_append, List.length_drop,
      WitPChal.instOf_length, hok.1, hsgL] at this
    exact this
  have pCap := pV.le
  have pC0 : capAt st.data.dmem (G m + BitVec.ofNat 64 1472) ≠ 0 := by omega
  obtain ⟨-, -, pM, pN, pG, -⟩ := pV.own pC0
  -- the weights
  obtain ⟨wV, wE, wF⟩ := hwt
  have wLen : lenAt st.data.dmem (G m + BitVec.ofNat 64 1496) = 1600 := by
    have := congrArg List.length wE
    simp only [vecE, esAt, firstM, List.length_map, List.length_range] at this
    exact this
  have wCap := wV.le
  have wC0 : capAt st.data.dmem (G m + BitVec.ofNat 64 1496) ≠ 0 := by omega
  obtain ⟨-, -, wM, wN, wG, -⟩ := wV.own wC0
  -- the window
  have hW : (MallocKit.W (OSW.fr D) st1.data).toNat = (G m).toNat + 24 - (stack + D + 880) := by
    unfold MallocKit.W OSW.fr
    rw [toNat_below (x := rspOf st1.data) (c := stack + (D + 880)) (by omega_only [hr1, g1]), hr1]
    omega_only []
  have hW' : (MallocKit.W (D + 880) st1.data).toNat = (G m).toNat + 24 - (stack + D + 880) := hW
  obtain ⟨kM, kN, kG⟩ := bd_stk hpre (by omega) bd (b := MallocKit.W (OSW.fr D) st1.data) (n := stack + OSW.fr D + 8)
    (by omega_only [hW, hW', g1, g2, g3]) (by unfold OSW.fr; omega_only [hW, hW', g1, g2, g3])
  have eo : (G m + BitVec.ofNat 64 8256).toNat = (G m).toNat + 8256 := toNat_add_ofNat _ _ (by omega)
  have ec : (G m + BitVec.ofNat 64 1472).toNat = (G m).toNat + 1472 := toNat_add_ofNat _ _ (by omega)
  obtain ⟨oM, oN, oG⟩ := bd_stk hpre (by omega) bd (b := G m + BitVec.ofNat 64 8256) (n := 24)
    (by rw [eo]; omega) (by rw [eo]; omega)
  obtain ⟨cM, cN, cG⟩ := bd_stk hpre (by omega) bd (b := G m + BitVec.ofNat 64 1472) (n := 48)
    (by rw [ec]; omega) (by rw [ec]; omega)
  have hbS : ∀ q, InRange (G m + BitVec.ofNat 64 24) 8 q → InRange (Stack K m).1 (Stack K m).2 q := fun q hq =>
    stack_in hpre (by omega) (by rw [toNat_add_ofNat _ _ (by omega)]; omega)
      (by rw [toNat_add_ofNat _ _ (by omega)]; omega) hq
  have tb : ∀ t ∈ [EqTab.T1, EqTab.T2, EqTab.T3, FieldMul.tableAddr], OSW.Tb D st1.data t := fun t ht => by
    obtain ⟨tM, tw0, tw1⟩ := tbAt (by omega) hpre bd h.f1 hbS ht
    obtain ⟨⟨-, tN, tS, tG, -, -⟩, tA, -, -, -⟩ := hpre.tb t ht
    refine ⟨tM, tN, tA, tw0, tw1, ?_, tG, ?_⟩
    · exact subApart (by omega) hpre tS (by omega_only [hW, hW', g1, g2, g3])
        (by unfold OSW.fr; omega_only [hW, hW', g1, g2, g3])
    · rw [hdi]; exact subApart (by omega) hpre tS (by rw [eo]; omega) (by rw [eo]; omega)
  have pFr := pF pC0
  have wFr := wF wC0
  refine ⟨⟨by unfold OSW.fr; omega_only [hr1, g1], kM.of_kept h.k1, kN, kG, by rw [h.df, bd.cf.df]; exact hpre.stk.df⟩,
    by omega_only [hr1, hg, a1, a2], ?_, ?_, ?_, ?_, by rw [hnl]; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_,
    ?_, ?_, ?_, by rw [hsg]; exact (shArith hsh).2.1, ?_, ?_, tb _ (by simp), tb _ (by simp), tb _ (by simp),
    tb _ (by simp), hz⟩
  · rw [hcx]; exact cM.of_kept h.k1
  · rw [hcx]; exact cN
  · rw [hcx]; unfold Apart OSW.fr; omega_only [hW', ec, g1]
  · rw [hcx]; exact cG
  · rw [hptL, hnl, pLen]; omega
  · unfold OSW.nE; rw [hptL, hnl, pLen]; omega
  · unfold OSW.rE OSW.nE; rw [hptP, hptL, hnl, pLen]
    exact (pM.shift (by omega)).of_kept h.k1
  · unfold OSW.rE OSW.nE; rw [hptP, hptL, hnl, pLen]
    exact nwSub pN (by omega)
  · unfold OSW.rE OSW.nE; rw [hptP, hptL, hnl, pLen]
    exact blkApart hK hpre (by omega) (by unfold OSW.fr; omega_only []) pFr pN (by omega)
      (by omega_only [hW, hW', g1, g2, g3])
      (by unfold OSW.fr; omega_only [hW, hW', g1, g2, g3])
  · unfold OSW.rE OSW.nE; rw [hptP, hptL, hnl, pLen]
    exact apartSub pG pN (by omega)
  · rw [hwP]; exact (wM.mono (by omega)).of_kept h.k1
  · rw [hwP]; exact wN.mono (by omega)
  · rw [hwP]
    have := blkApart (o := 0) (l := 25600) (b := MallocKit.W (OSW.fr D) st1.data) (k := stack + OSW.fr D + 8)
      hK hpre (by omega) (by unfold OSW.fr; omega_only []) wFr wN (by omega) (by omega_only [hW, hW', g1, g2, g3])
      (by unfold OSW.fr; omega_only [hW, hW', g1, g2, g3])
    rwa [BitVec.add_zero] at this
  · rw [hwP]; exact wG.mono (by omega) (Nat.le_refl _)
  · rw [hwL, wLen]; exact Nat.le_refl _
  · rw [hdi]; exact oM.of_kept h.k1
  · rw [hdi]; exact oN
  · rw [hdi]; unfold Apart OSW.fr; omega_only [hW', eo, g1]
  · rw [hdi]; exact oG
  · rw [hdi, hcx]; unfold Apart; rw [eo, ec]; omega
  · rw [hdi, hwP]
    have := blkApart (o := 0) (l := 25600) (b := G m + BitVec.ofNat 64 8256) (k := 24) hK hpre (by omega)
      (by decide) wFr wN (by omega) (by omega_only [eo, hg, a1, a2, h0, hK]) (by omega_only [eo, hg, a1, a2, h0])
    rw [BitVec.add_zero] at this
    exact this.symm
  · unfold OSW.nE; rw [hc1, hptL, hnl, pLen, show (shapeOf m).nLog - 4 + (shapeOf m).segLog - ((shapeOf m).nLog - 4)
      = (shapeOf m).segLog by omega]
    exact (shArith hsh).2.2.1
  · unfold OSW.L; rw [hf1, hc1, hsl]; exact (shArith hsh).2.2.2.1

end

end

end X86.Pilot.WitPHead
