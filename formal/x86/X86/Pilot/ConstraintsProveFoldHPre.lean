module

public import X86.Pilot.ConstraintsProveFoldHKit
public import X86.Pilot.ConstraintsProveSetupPre
public import X86.Pilot.ImageFacts

/-!
# `constraints::prove`: `fold_state`'s `dispatch` precondition

At the call (`K701`) the closure names table `t`'s state: `lows` its first `half` vectors, `highs` the rest, `r`'s
splat and the chunk in the frame (`vals`). The family's entry facts (`fsOk701`) and `dispatch`'s precondition
(`preOk`): the window below the frame, apart from the inputs and `lows`.
-/

namespace X86.Pilot.ConstraintsProveFoldHPre

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProveBindDefs X86.Pilot.ConstraintsProveFoldDefs X86.Pilot.ConstraintsProveFoldHDefs
open X86.Pilot.ConstraintsProveFoldHKit X86.Pilot.ConstraintsProveFoldFam
open X86.Pilot.ConstraintsProveSetupPre (win)
open X86.Pilot.StackOpenDefs (at')
open X86.End (stackWin)

@[expose] public section

/-- The tasks cover `half`: each starts inside it. -/
theorem tk_lt {L i : Nat} (hi : i < tkF L) : chF L * i < L / 2 := by
  have h0 := chF_pos L
  have h1 : (i + 1) * chF L ≤ chF L + L / 2 - 1 := (Nat.le_div_iff_mul_le h0).mp hi
  rw [Nat.succ_mul, Nat.mul_comm] at h1
  omega

theorem tk_pos {L : Nat} (hL : 2 ≤ L) : 0 < tkF L := by
  unfold tkF
  have h0 := chF_pos L
  exact (Nat.le_div_iff_mul_le h0).mpr (by omega)

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **The closure's values at the call.** -/
structure Vals (m : MachineData) (d1 : MachineData) (p : BitVec 64) (L : Nat) : Prop where
  cl : cl d1 = fa m 200
  hi : hiQ d1 = p + BitVec.ofNat 64 (128 * (L / 2))
  hn : HQ d1 = L - L / 2
  cp : cpQ d1 = fa m 496
  r : rQ d1 = fa m 320
  lo : loQ d1 = p
  wn : WQ d1 = chF L
  ln : LQ d1 = L / 2
  cn : CQ d1 = chF L
  n : DispatchKit.nOf d1 = tkF L

theorem vals {k : Nat} {tp : BitVec 64} {j : Nat} {s : RS} {r : V} {t : Nat} {st : MachineState}
    {d1 : MachineData} (hK : K701 k K m tp j s r t st d1) :
    Vals m d1 (ptrAt st.data.dmem (tabA tp t)) (lenAt st.data.dmem (tabA tp t)) := by
  have hc : cl d1 = fa m 200 := hK.rdx
  have hn : DispatchKit.nOf d1 = tkF (lenAt st.data.dmem (tabA tp t)) := by
    unfold DispatchKit.nOf; rw [hK.rdi, BitVec.toNat_ofNat]
    refine Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ?_)
    have := chF_le' (lenAt st.data.dmem (tabA tp t))
    have := chF_pos (lenAt st.data.dmem (tabA tp t))
    have : lenAt st.data.dmem (tabA tp t) < 2 ^ 64 := BitVec.isLt _
    omega
  have hL : lenAt st.data.dmem (tabA tp t) < 2 ^ 64 := BitVec.isLt _
  have hws := hK.ws
  generalize lenAt st.data.dmem (tabA tp t) = L at hws hL hn ⊢
  generalize ptrAt st.data.dmem (tabA tp t) = p at hws ⊢
  have cwE : ∀ o, cw d1 o = word d1.dmem (G m + BitVec.ofNat 64 (200 + o)) := fun o => by
    unfold cw
    rw [hc]
    unfold fa
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have mw : ∀ o v, (o, v) ∈ [(200, p + BitVec.ofNat 64 (128 * (L / 2))), (208, BitVec.ofNat 64 (L - L / 2)),
      (216, fa m 496), (224, fa m 320), (232, p), (240, BitVec.ofNat 64 (chF L)), (248, BitVec.ofNat 64 (L / 2)),
      (256, BitVec.ofNat 64 (tkF L)), (496, BitVec.ofNat 64 (chF L))] →
      word d1.dmem (G m + BitVec.ofNat 64 o) = v := fun o v hm => hws _ (List.mem_append_left _ hm)
  have hcl := chF_le' L
  have hcp : cpQ d1 = fa m 496 := (cwE 16).trans (mw 216 (fa m 496) (by simp))
  refine ⟨hc, (cwE 0).trans (mw 200 _ (by simp)), ?_, hcp, (cwE 24).trans (mw 224 (fa m 320) (by simp)),
    (cwE 32).trans (mw 232 p (by simp)), ?_, ?_, ?_, hn⟩
  · unfold HQ; rw [cwE 8, mw 208 (BitVec.ofNat 64 (L - L / 2)) (by simp), BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  · unfold WQ; rw [cwE 40, mw 240 (BitVec.ofNat 64 (chF L)) (by simp), BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  · unfold LQ; rw [cwE 48, mw 248 (BitVec.ofNat 64 (L / 2)) (by simp), BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  · unfold CQ; rw [hcp, show fa m 496 = G m + BitVec.ofNat 64 496 from rfl,
      mw 496 (BitVec.ofNat 64 (chF L)) (by simp), BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)


/-- **The family's entry facts at the call**, and the numbers the rest needs. -/
theorem fsOk701 (hpre : Pre K Kc D m) {k : Nat} {tp : BitVec 64} {j : Nat} {s : RS} {r : V} {t : Nat}
    {st : MachineState} {d1 : MachineData} (hK : K701 k K m tp j s r t st d1) : FsOk d1 := by
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  have hdL := hpre.dLo
  have hB := hK.c.bd
  have hR := hK.c.rd
  obtain ⟨st0, -, -, hne, hlc, hal, -, hL2, -, hBo⟩ := tfacts hK.c hK.hj
  have V := vals hK
  have hc0 : capAt st.data.dmem (tabA tp t) ≠ 0 := by omega
  have e2 : (blkR st.data.dmem (tabA tp t) 128).2 = capAt st.data.dmem (tabA tp t) * 128 := by
    simp only [blkR, blkAt, hc0, ↓reduceIte]
  have e1 : (blkR st.data.dmem (tabA tp t) 128).1 = ptrAt st.data.dmem (tabA tp t) := rfl
  have hBm := hR.hp.map _ hBo
  rw [e2, e1] at hBm
  obtain ⟨bM, bN⟩ := hBm
  have bN' := bN
  unfold NoWrap at bN'
  have hBS : Apart (ptrAt st.data.dmem (tabA tp t)) (capAt st.data.dmem (tabA tp t) * 128) (W K m)
      (stack + K + 8) := by
    have := blk_wr hR.hp hBo (w := Stack K m) (by simp [wrL]) (by rw [e2]; omega)
      (by show stack + K + 8 ≠ 0; omega)
    rwa [e2] at this
  have hT : (AccReduce.T, 16) ∈ roL m := by simp [roL]
  have hBT : Apart (ptrAt st.data.dmem (tabA tp t)) (capAt st.data.dmem (tabA tp t) * 128) AccReduce.T 16 := by
    have := apart_old (hR.hp.new _ hBo) (by rw [e2]; exact bN) (hpre.roMap _ hT).1
      (fun q hq hp => (hpre.psBlk q hp).2 _ hT hq) (by rw [e2]; omega) (by simp)
    rwa [e2] at this
  have hko1 : KeptOut m.dmem d1.dmem (PsBlocks m) := hB.ko.trans hK.kp
  have f200 := fa_nat hpre (o := 200) (by decide)
  have f320 := fa_nat hpre (o := 320) (by decide)
  have f496 := fa_nat hpre (o := 496) (by decide)
  obtain ⟨cM, cN, -, -⟩ := win hpre hko1 (b := fa m 200) (n := 56) (by omega_only [f200, gw, gg, g1, g2])
    (by omega_only [f200])
  obtain ⟨kM, kN, -, -⟩ := win hpre hko1 (b := fa m 496) (n := 8) (by omega_only [f496, gw, gg, g1, g2])
    (by omega_only [f496])
  obtain ⟨rM, rN, -, -⟩ := win hpre hko1 (b := fa m 320) (n := 128) (by omega_only [f320, gw, gg, g1, g2])
    (by omega_only [f320])
  have hHi : (ptrAt st.data.dmem (tabA tp t) + BitVec.ofNat 64 (128 * (lenAt st.data.dmem (tabA tp t) / 2))).toNat
      = (ptrAt st.data.dmem (tabA tp t)).toNat + 128 * (lenAt st.data.dmem (tabA tp t) / 2) :=
    toNat_add_ofNat _ _ (by omega)
  obtain ⟨hM, hN⟩ := part_ok (B := ptrAt st.data.dmem (tabA tp t)) (N := capAt st.data.dmem (tabA tp t) * 128)
    (b := ptrAt st.data.dmem (tabA tp t) + BitVec.ofNat 64 (128 * (lenAt st.data.dmem (tabA tp t) / 2)))
    (n := 128 * (lenAt st.data.dmem (tabA tp t) - lenAt st.data.dmem (tabA tp t) / 2)) bM bN hK.kp (by omega)
    (by omega)
  obtain ⟨lM, lN⟩ := part_ok (B := ptrAt st.data.dmem (tabA tp t)) (N := capAt st.data.dmem (tabA tp t) * 128)
    (b := ptrAt st.data.dmem (tabA tp t)) (n := 128 * (lenAt st.data.dmem (tabA tp t) / 2)) bM bN hK.kp
    (Nat.le_refl _) (by omega)
  obtain ⟨tM, tN⟩ := ro_map hpre hko1 hT (o := 0) (n := 16) (by decide) (by simp)
  rw [add_ofNat_zero] at tM tN
  have hTS := hpre.roSep _ hT (Stack K m) (by simp [wrL]) (by simp) (by show stack + K + 8 ≠ 0; omega)
  have tN2 : AccReduce.T.toNat + 16 ≤ 2 ^ 64 := (hpre.roMap _ hT).2
  -- `reduce`'s table at the call.
  have tw : ∀ o, o + 8 ≤ 16 → word d1.dmem (AccReduce.T + BitVec.ofNat 64 o) =
      word m.dmem (AccReduce.T + BitVec.ofNat 64 o) := fun o ho => by
    rw [← ro_word hpre hB.fr hT ho]
    refine word_congr fun i hi => hK.fr _ fun hx => ?_
    have hl := xof_lo hpre (by decide) hx
    have h' := hTS
    unfold Apart at h'
    obtain ⟨a, b⟩ := hl
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega)] at a b
    simp only [Stack] at h'
    omega
  obtain ⟨t0, t1⟩ := ImageFacts.accReduce_table hpre.img
  refine ⟨by rw [V.wn]; exact chF_pos _, fun i hi => by rw [V.wn, V.ln]; rw [V.n] at hi; exact tk_lt hi,
    fun i hi => by rw [V.cn, V.hn]; rw [V.n] at hi; have := tk_lt hi; omega, ?_, by rw [V.lo, V.ln]; exact lM,
    by rw [V.lo, V.ln]; exact lN, by rw [V.lo]; exact hal, by rw [V.r]; omega_only [f320, gg, g1, g2],
    by rw [← t0]; have h0 := tw 0 (by decide); rw [add_ofNat_zero] at h0; exact h0,
    by rw [← t1]; exact tw 8 (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    unfold insQ at hx
    rw [V.cl, V.cp, V.r, V.hi, V.hn] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ⟨cM, cN, by simp⟩
    · exact ⟨kM, kN, by simp⟩
    · exact ⟨rM, rN, by simp⟩
    · exact ⟨hM, hN, by simp only; omega⟩
    · exact ⟨tM, tN, by simp⟩
  · rw [V.cl, V.cp]; unfold Apart; omega_only [f200, f496]
  · rw [V.lo, V.ln, V.hi, V.hn]; unfold Apart; omega_only [hHi]
  · have h' := hBS; unfold Apart at h'
    rw [V.lo, V.ln, V.r]; unfold Apart; omega_only [h', f320, gw, gg, gs, g1, g2, hlc, bN']
  · have h' := hBT; unfold Apart at h'
    rw [V.lo, V.ln]; unfold Apart; omega_only [h', hlc]
  · have h' := hBS; unfold Apart at h'
    rw [V.lo, V.ln, V.cl]; unfold Apart; omega_only [h', f200, gw, gg, gs, g1, g2, hlc, bN']
  · have h' := hBS; unfold Apart at h'
    rw [V.lo, V.ln, V.cp]; unfold Apart; omega_only [h', f496, gw, gg, gs, g1, g2, hlc, bN']


/-- **`PreOk`**: `dispatch`'s precondition at the call. -/
theorem preOk {k : Nat} : PreOk k K Kc D := by
  intro hc m hpre tp j s r t st d1 hK
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  have hdL := hpre.dLo
  have hB := hK.c.bd
  have hR := hK.c.rd
  have hF := fsOk701 hpre hK
  have V := vals hK
  obtain ⟨st0, -, -, hne, hlc, hal, -, hL2, -, hBo⟩ := tfacts hK.c hK.hj
  have hc0 : capAt st.data.dmem (tabA tp t) ≠ 0 := by omega
  have e2 : (blkR st.data.dmem (tabA tp t) 128).2 = capAt st.data.dmem (tabA tp t) * 128 := by
    simp only [blkR, blkAt, hc0, ↓reduceIte]
  have e1 : (blkR st.data.dmem (tabA tp t) 128).1 = ptrAt st.data.dmem (tabA tp t) := rfl
  have bN : (ptrAt st.data.dmem (tabA tp t)).toNat + capAt st.data.dmem (tabA tp t) * 128 ≤ 2 ^ 64 := by
    have := (hR.hp.map _ hBo).2
    unfold NoWrap at this
    rwa [e2, e1] at this
  have hBS : Apart (ptrAt st.data.dmem (tabA tp t)) (capAt st.data.dmem (tabA tp t) * 128) (W K m)
      (stack + K + 8) := by
    have := blk_wr hR.hp hBo (w := Stack K m) (by simp [wrL]) (by rw [e2]; omega)
      (by show stack + K + 8 ≠ 0; omega)
    rwa [e2] at this
  have hT : (AccReduce.T, 16) ∈ roL m := by simp [roL]
  have hTS := hpre.roSep _ hT (Stack K m) (by simp [wrL]) (by simp) (by show stack + K + 8 ≠ 0; omega)
  have tN2 : AccReduce.T.toNat + 16 ≤ 2 ^ 64 := (hpre.roMap _ hT).2
  have hHi : (ptrAt st.data.dmem (tabA tp t) + BitVec.ofNat 64 (128 * (lenAt st.data.dmem (tabA tp t) / 2))).toNat
      = (ptrAt st.data.dmem (tabA tp t)).toNat + 128 * (lenAt st.data.dmem (tabA tp t) / 2) :=
    toNat_add_ofNat _ _ (by omega)
  have hsp : (rspOf d1).toNat = (G m).toNat - 8 := by
    rw [hK.sp, toNat_add_ofNat _ _ (by omega)]; omega
  have hko1 : KeptOut m.dmem d1.dmem (PsBlocks m) := hB.ko.trans hK.kp
  have hbN : (rspOf d1 - BitVec.ofNat 64 (D + 880)).toNat = (G m).toNat - 8 - (D + 880) := by
    rw [toNat_below (by omega_only [hsp, gw, gg, g1, g2, hdL]), hsp]
  obtain ⟨sM, sN, -, -⟩ := win hpre hko1 (b := rspOf d1 - BitVec.ofNat 64 (D + 880)) (n := D + 880 + 8)
    (by omega_only [hbN, gw, gg, g1, g2, hdL]) (by omega_only [hbN, gg, g1, g2, hdL])
  have hn0 : 0 < DispatchKit.nOf d1 := by rw [V.n]; exact tk_pos hL2
  have f200 := fa_nat hpre (o := 200) (by decide)
  have f320 := fa_nat hpre (o := 320) (by decide)
  have f496 := fa_nat hpre (o := 496) (by decide)
  refine ⟨⟨by show D + 880 ≤ _; omega_only [hsp, gw, gg, g1, g2, hdL], by omega_only [hsp, gg, g1, g2], sM⟩,
    by omega_only [hsp, gg, g1, g2], hK.df.trans (hB.df.trans hpre.df), ?_, fs_sub hF, fs_disj hF,
    fsTasks (by rw [hK.call]; exact hc.fs) hF⟩
  intro q hq hx
  have sN' := sN
  unfold NoWrap at sN'
  change InRange (rspOf d1 - BitVec.ofNat 64 (D + 880)) (D + 880 + 8) q at hq
  rw [inRange_iff sN', hbN] at hq
  -- The window lies in the stack below the frame.
  have inS : (W K m).toNat ≤ q.toNat ∧ q.toNat < (G m).toNat := by
    obtain ⟨a, b⟩ := hq
    exact ⟨by omega_only [a, gw, gg, g1, g2, hdL], by omega_only [b, gg, g1, g2, hdL]⟩
  have offB : ¬InRange (ptrAt st.data.dmem (tabA tp t)) (capAt st.data.dmem (tabA tp t) * 128) q := fun hb => by
    rw [inRange_iff bN] at hb
    have h' := hBS
    unfold Apart at h'
    omega_only [h', hb, inS, gw, gg, gs, g1, g2]
  rcases hx with ⟨x, hx, hin⟩ | hout
  · unfold insQ at hx
    rw [V.cl, V.cp, V.r, V.hi, V.hn] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · rw [inRange_iff (by omega_only [f200, gg, g1, g2]), f200] at hin; omega_only [hin, inS]
    · rw [inRange_iff (by omega_only [f496, gg, g1, g2]), f496] at hin; omega_only [hin, inS]
    · rw [inRange_iff (by omega_only [f320, gg, g1, g2]), f320] at hin; omega_only [hin, inS]
    · refine offB ?_
      simp only at hin
      rw [inRange_iff (by omega_only [hHi, hlc, bN]), hHi] at hin
      rw [inRange_iff bN]
      omega_only [hin, hlc]
    · simp only at hin
      rw [inRange_iff tN2] at hin
      have h' := hTS
      unfold Apart at h'
      simp only [Stack] at h'
      omega_only [h', hin, inS, gw, gg, gs, g1, g2]
  · have hl := out_lows hF hn0 (Nat.le_refl _) hout
    rw [V.lo, V.ln, inRange_iff (by omega_only [hlc, bN])] at hl
    exact offB (by rw [inRange_iff bN]; omega_only [hl, hlc])

end

end

end X86.Pilot.ConstraintsProveFoldHPre
