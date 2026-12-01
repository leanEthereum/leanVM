module

public import X86.Pilot.ConstraintsProveFoldHPre
public import X86.Pilot.ConstraintsProveFoldHHalf
public import X86.Pilot.ConstraintsProveFold3Kit
public import X86.Pilot.ConstraintsProveFreeKit
public import X86.Pilot.ConstraintsProveTailKit

/-!
# `constraints::prove`: `fold_state`'s `dispatch` returned (702)

From `dispatch`'s `Post` and the folded values (`ValsOk`): `F702`. The walk's frame writes and `dispatch`'s window
are below the saves (`body_lo`), its outputs inside table `t`'s state block (`body_blk`, `heap_blk`); the tables
through `inRounds_swap` with table `t`'s state `halfSt` (`stateAt_half`).
-/

namespace X86.Pilot.ConstraintsProveFoldHPost

open X86 X86.Model X86.Sym X86.Cfg X86.Alloc X86.AllocModel X86.Pilot.PushKit X86.Pilot.MallocKit
open X86.Pilot.ADCallees X86.Pilot.StackOpenModel X86.Pilot.ConstraintsProveModel X86.Pilot.ConstraintsProveDefs
open X86.Pilot.ConstraintsProveCuts X86.Pilot.ConstraintsProveSteps X86.Pilot.ConstraintsProveKit
open X86.Pilot.ConstraintsProveBindDefs X86.Pilot.ConstraintsProveFoldDefs X86.Pilot.ConstraintsProveFoldHDefs
open X86.Pilot.ConstraintsProveFoldHKit X86.Pilot.ConstraintsProveFoldFam X86.Pilot.ConstraintsProveFoldHPre
open X86.Pilot.ConstraintsProveFoldKit X86.Pilot.ConstraintsProveFold3Kit X86.Pilot.ConstraintsProveFoldHHalf
open X86.Pilot.ConstraintsProveBind1 (h8_ite)
open X86.Pilot.StackOpenDefs (PsBytes at')
open X86.End (stackWin)

@[expose] public section

section
variable [XHostV] [AllocModel] {K Kc D : Nat} {m : MachineData}

/-- **`PostOk` from the folded values.** -/
theorem postOk_of {k : Nat} (hV : ValsOk k K Kc D) : PostOk k K Kc D := by
  intro hc m hpre tp j s r t st d1 st2 hK hpc hsp hQ
  have hVk := hV hc m hpre tp j s r t st d1 st2.data hK hQ
  obtain ⟨g1, g2, g3, gw, gs, gg, gr, ga⟩ := geo hpre
  have hdL := hpre.dLo
  have h := hK.c
  have hB := h.bd
  have hR := h.rd
  have htl := h.tl
  have hlt := h.lt
  obtain ⟨st0, hs0, hTt, hne, hlc, hal, hSt, hL2, -, hBo⟩ := tfacts h hK.hj
  have hF := fsOk701 hpre hK
  have V := vals hK
  obtain ⟨-, hf2, hsv⟩ := hQ
  -- Table `t`'s state block.
  have hc0 : capAt st.data.dmem (tabA tp t) ≠ 0 := by omega
  have e2 : (blkR st.data.dmem (tabA tp t) 128).2 = capAt st.data.dmem (tabA tp t) * 128 := by
    simp only [blkR, blkAt, hc0, ↓reduceIte]
  have e1 : (blkR st.data.dmem (tabA tp t) 128).1 = ptrAt st.data.dmem (tabA tp t) := rfl
  have bN : (ptrAt st.data.dmem (tabA tp t)).toNat + capAt st.data.dmem (tabA tp t) * 128 ≤ 2 ^ 64 := by
    have := (hR.hp.map _ hBo).2
    unfold NoWrap at this
    rwa [e2, e1] at this
  have hn0 : 0 < DispatchKit.nOf d1 := by rw [V.n]; exact tk_pos hL2
  have hsp1 : (rspOf d1).toNat = (G m).toNat - 8 := by
    rw [hK.sp, toNat_add_ofNat _ _ (by omega)]; omega
  -- `dispatch`'s writes: its window below the frame, its outputs in the block's first `half` vectors.
  let WP : BitVec 64 → Prop := fun q => DispatchKit.Win D fsF d1 q
  let OP : BitVec 64 → Prop := fun q => fsF.out d1 0 (DispatchKit.nOf d1) q
  have hwN : (rspOf d1 - BitVec.ofNat 64 (D + 880)).toNat = (G m).toNat - 8 - (D + 880) := by
    rw [toNat_below (by omega_only [hsp1, gw, gg, g1, g2, hdL]), hsp1]
  have winN : ∀ q, WP q → (W K m).toNat ≤ q.toNat ∧ q.toNat < (G m).toNat := fun q hq => by
    change InRange (rspOf d1 - BitVec.ofNat 64 (D + 880)) (D + 880) q at hq
    rw [inRange_iff (by omega_only [hwN, hsp1, gg, g1, g2, hdL]), hwN] at hq
    exact ⟨by omega_only [hq, gw, gg, g1, g2, hdL], by omega_only [hq, gg, g1, g2, hdL]⟩
  have outN : ∀ q, OP q → (ptrAt st.data.dmem (tabA tp t)).toNat ≤ q.toNat ∧
      q.toNat < (ptrAt st.data.dmem (tabA tp t)).toNat + 128 * (lenAt st.data.dmem (tabA tp t) / 2) :=
    fun q hq => by
      have hl := out_lows hF hn0 (Nat.le_refl _) hq
      rw [V.lo, V.ln, inRange_iff (by omega_only [hlc, bN])] at hl
      exact hl
  have hXB : ∀ q, OP q → InRange (blkR st.data.dmem (tabA tp t) 128).1 (blkR st.data.dmem (tabA tp t) 128).2 q :=
    fun q hq => by
      rw [e1, e2, inRange_iff bN]
      have := outN q hq
      omega_only [this, hlc]
  have nP : ∀ q, q.toNat < (G m).toNat → ¬InP m q := fun q hq ⟨rr, _, c, _⟩ => by omega
  have hLm : ∀ q, (Xof m limF q ∨ WP q) → Lo K m q ∧ ¬InP m q := fun q hq => by
    rcases hq with hq | hq
    · exact lo_avoid hpre (by decide) hq
    · obtain ⟨a, b⟩ := winN q hq
      exact ⟨⟨a, by omega_only [b, gg, gs, g1, g2]⟩, nP q b⟩
  -- The walk and the window, then the outputs.
  have hf2' : SameOutside d1.dmem st2.data.dmem (fun q => WP q ∨ OP q) := hf2.mono fun q hq => hq.symm
  obtain ⟨hfa, hfb⟩ := so_split hf2'
  obtain ⟨hka, hkb⟩ := kept_split (X := WP) hsv.2.1
  have hfm := hK.fr.trans hfa
  have hkm : Kept st.data.dmem (midM d1.dmem st2.data.dmem WP) := hK.kp.trans hka
  have hcs : ∀ q, calleeSaved q = true → reg st2.data q = reg d1 q := hsv.1
  have hspG : rspOf st2.data = G m := by
    rw [hsp, hK.sp, BitVec.add_assoc]; exact r0_32 m
  have hbp : reg st2.data .rbp = SA m + 40#64 := (hcs .rbp rfl).trans (hK.rbp.trans hB.rbp)
  have hdf : st2.data.df = st.data.df := hsv.2.2.trans hK.df
  have hBm : Body K m ⟨{ st2.data with dmem := midM d1.dmem st2.data.dmem WP }, st.pc⟩ :=
    body_lo hpre hB hfm (fun q hq => (hLm q hq).1) hkm hdf hspG hbp
  have hHm : Heap K m (midM d1.dmem st2.data.dmem WP) (blks m st.data.dmem tp) :=
    heap_lo hpre hR.hp hfm (fun q hq => (hLm q hq).1) hkm hB.psSt
  have hB2 : Body K m st2 := body_blk hpre hBm hHm hBo hfb hXB hkb rfl hspG hbp
  have hfT := hfm.trans hfb
  -- The tables' bytes kept.
  have hT0 : (tp, 72 * nA m) ∈ blks m st.data.dmem tp := by simp [blks]
  have htn : tp.toNat + 72 * nA m ≤ 2 ^ 64 := (hR.hp.map _ hT0).2
  have e2t : (tabA tp t).toNat = tp.toNat + 72 * t := toNat_add_ofNat _ _ (by omega)
  have hTB : Apart tp (72 * nA m) (ptrAt st.data.dmem (tabA tp t)) (capAt st.data.dmem (tabA tp t) * 128) := by
    have hs := hR.hp.sep
    unfold ADCallees.Sep at hs
    have := (List.pairwise_cons.mp hs).1 _ (List.mem_append_left _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_append_right _ (mem_stBlks htl hne))))) (by show 72 * nA m ≠ 0; omega)
      (by rw [e2]; omega)
    rwa [e1, e2] at this
  have hTk : ∀ q, InRange tp (72 * nA m) q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    hfT q fun hx => by
      rcases hx with hx | hx
      · exact blk_lo hpre hR.hp hT0 hq (hLm q hx).1
      · have := hXB q hx
        rw [e1, e2, inRange_iff bN] at this
        rw [inRange_iff htn] at hq
        have h' := hTB
        unfold Apart at h'
        omega
  have twd : ∀ o, o + 8 ≤ 72 → word st2.data.dmem (at' (tabA tp t) o) = word st.data.dmem (at' (tabA tp t) o) :=
    fun o ho => word_congr fun i hi => hTk _ (by
      rw [inRange_iff htn, at', BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega), e2t]
      omega)
  have hw0 : word st2.data.dmem (tabA tp t) = word st.data.dmem (tabA tp t) := by
    have := twd 0 (by decide); rwa [at', add_ofNat_zero] at this
  have hlenE : lenAt st2.data.dmem (tabA tp t) = lenAt st.data.dmem (tabA tp t) := by
    unfold lenAt; rw [show tabA tp t + BitVec.ofNat 64 16 = at' (tabA tp t) 16 from rfl, twd 16 (by decide)]
  have hptrE : ptrAt st2.data.dmem (tabA tp t) = ptrAt st.data.dmem (tabA tp t) := twd 8 (by decide)
  have hcapE : capAt st2.data.dmem (tabA tp t) = capAt st.data.dmem (tabA tp t) := by
    unfold capAt; rw [hw0]
  -- The frame's words.
  have hws1 : WordsAt d1.dmem (G m) (wsB m tp j s r) :=
    wordsAt_miss hpre h.ws hK.fr (os := [160, 624, 192, 16, 64, 24, 736, 744, 752, 760, 96, 128, 40, 32]) rfl
      (by decide)
  have hos : (wsB m tp j s r).map Prod.fst = [160, 624, 192, 16, 64, 24, 736, 744, 752, 760, 96, 128, 40, 32] := rfl
  have hob : ∀ o ∈ [160, 624, 192, 16, 64, 24, 736, 744, 752, 760, 96, 128, 40, 32], o + 8 ≤ 800 := by decide
  have hws2 : WordsAt st2.data.dmem (G m) (wsB m tp j s r) := hws1.keep hf2 fun p hp i hi hx => by
    have hp1 := hob p.1 (hos ▸ List.mem_map_of_mem hp)
    have hq : (G m + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i).toNat = (G m).toNat + p.1 + i := by
      have a1 : (G m + BitVec.ofNat 64 p.1).toNat = (G m).toNat + p.1 :=
        toNat_add_ofNat _ _ (by omega_only [gg, gs, g1, g2, g3, hp1])
      rw [toNat_add_ofNat _ _ (by omega_only [a1, gg, gs, g1, g2, g3, hp1, hi]), a1]
    rcases hx with hx | hx
    · refine blk_lo hpre hR.hp hBo (hXB _ hx) ⟨?_, ?_⟩
      · rw [hq]; omega_only [gw, gg, g1, g2, hdL]
      · rw [hq]; omega_only [gg, gs, g1, g2, hp1, hi]
    · have := winN _ hx
      rw [hq] at this
      omega
  -- Table `t`'s state's upper half, kept.
  have hU : ∀ v, lenAt st.data.dmem (tabA tp t) / 2 ≤ v → v < lenAt st.data.dmem (tabA tp t) → ∀ l < 8,
      word128 st2.data.dmem (at' (ptrAt st.data.dmem (tabA tp t)) (128 * v + 16 * l)) =
        word128 st.data.dmem (at' (ptrAt st.data.dmem (tabA tp t)) (128 * v + 16 * l)) := by
    intro v hv1 hv2 l hl
    have kb : ∀ x, 128 * v + 16 * l ≤ x → x < 128 * v + 16 * l + 16 →
        st2.data.dmem.get? (ptrAt st.data.dmem (tabA tp t) + BitVec.ofNat 64 x) =
          st.data.dmem.get? (ptrAt st.data.dmem (tabA tp t) + BitVec.ofNat 64 x) := fun x hx1 hx2 => by
      have hn : (ptrAt st.data.dmem (tabA tp t) + BitVec.ofNat 64 x).toNat =
          (ptrAt st.data.dmem (tabA tp t)).toNat + x := toNat_add_ofNat _ _ (by omega)
      refine hfT _ fun hx => ?_
      rcases hx with hx | hx
      · refine blk_lo hpre hR.hp hBo ?_ (hLm _ hx).1
        rw [e1, e2, inRange_iff bN, hn]
        omega
      · have := outN _ hx
        rw [hn] at this
        omega
    have w1 : word st2.data.dmem (at' (ptrAt st.data.dmem (tabA tp t)) (128 * v + 16 * l) + BitVec.ofNat 64 8) =
        word st.data.dmem (at' (ptrAt st.data.dmem (tabA tp t)) (128 * v + 16 * l) + BitVec.ofNat 64 8) :=
      word_congr fun i hi => by
        rw [at', BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        exact kb _ (by omega) (by omega)
    have w0 : word st2.data.dmem (at' (ptrAt st.data.dmem (tabA tp t)) (128 * v + 16 * l)) =
        word st.data.dmem (at' (ptrAt st.data.dmem (tabA tp t)) (128 * v + 16 * l)) :=
      word_congr fun i hi => by
        rw [at', BitVec.add_assoc, ← BitVec.ofNat_add]
        exact kb _ (by omega) (by omega)
    unfold word128
    rw [w1, w0]
  -- Table `t` at `d2`.
  have e3 : (tabH r (tbOf m j s t)).state = some (halfSt r st0) := by simp [tabH, hs0]
  have hrows : rows656 m j t t = 2 ^ (nOf m - j) := by unfold rows656; simp
  have hTn : TabAt m.dmem st2.data.dmem (tabA tp t) (airA m t) (tabH r (tbOf m j s t)) (rows656 m j t t) := by
    have hW := hTt.weight
    have e56 : at' (tabA tp t) 56 + BitVec.ofNat 64 8 = at' (tabA tp t) 64 := by
      simp only [at', BitVec.add_assoc, ← BitVec.ofNat_add]
    refine ⟨hTt.air, by rw [twd 24 (by decide)]; exact hTt.form,
      by rw [twd 32 (by decide), twd 40 (by decide)]; exact hTt.cols, by rw [twd 48 (by decide)]; exact hTt.tau,
      ?_, ?_⟩
    · unfold word128 at hW ⊢
      rw [e56] at hW ⊢
      rw [twd 56 (by decide), twd 64 (by decide)]
      exact hW
    · rw [e3, hrows]
      refine ⟨by rw [hw0]; exact hne, by rw [hlenE, hcapE]; exact hlc, by rw [hptrE]; exact hal, ?_⟩
      rw [hptrE, hlenE]
      exact stateAt_half hSt (by omega) hVk hU
  -- What the steps wrote, as `WrF`.
  have hfW : SameOutside st.data.dmem st2.data.dmem (WrF K m tp t st.data.dmem) := hfT.mono fun q hq => by
    rcases hq with hq | hq
    · exact .inr (.inl (hLm q hq))
    · exact .inr (.inr (.inr (.inr (hXB q hq))))
  have hBG : Apart (ptrAt st.data.dmem (tabA tp t)) (capAt st.data.dmem (tabA tp t) * 128) base size := by
    have := hR.hp.rg _ hBo (by rw [e2]; omega)
    rwa [e1, e2] at this
  have hlv1 : ∀ q, live (midM d1.dmem st2.data.dmem WP) q = live st.data.dmem q :=
    live_eq hfm fun i hi hx => lo_reg hpre (hLm _ hx).1 i hi rfl
  have hlv2 : ∀ q, live st2.data.dmem q = live (midM d1.dmem st2.data.dmem WP) q := live_eq hfb fun i hi hx => by
    have := hXB _ hx
    have bn := AllocModel.base_nw
    unfold NoWrap at bn
    rw [e1, e2, inRange_iff bN, toNat_add_ofNat _ _ (by omega)] at this
    have h' := hBG
    unfold Apart at h'
    omega
  have hFK : FrameKept m st.data.dmem st2.data.dmem := fun o ho => prot_word hpre hfT (fun q hq => by
    rcases hq with hq | hq
    · exact (hLm q hq).2
    · exact fun hp => blk_lo hpre hR.hp hBo (hXB q hq) (inP_lo hpre hp)) ho
  have hw08 : ∀ i < nA m, word st2.data.dmem (tabA tp i) = word st.data.dmem (tabA tp i) ∧
      word st2.data.dmem (tabA tp i + BitVec.ofNat 64 8) = word st.data.dmem (tabA tp i + BitVec.ofNat 64 8) :=
    fun i hi => by
      have ei : (tabA tp i).toNat = tp.toNat + 72 * i := toNat_add_ofNat _ _ (by omega)
      refine ⟨word_congr fun c hc => hTk _ ?_, word_congr fun c hc => hTk _ ?_⟩
      · rw [inRange_iff htn, toNat_add_ofNat _ _ (by omega), ei]; omega
      · rw [inRange_iff htn, BitVec.add_assoc, ← BitVec.ofNat_add, toNat_add_ofNat _ _ (by omega), ei]; omega
  have hH2 : Heap K m st2.data.dmem (blks m st2.data.dmem tp) := by
    rw [blks_tw hFK hw08]
    exact heap_blk hHm hBo hfb hXB hkb
  have hrd := inRounds_swap hpre hR hB.ko (h8_ite t (mOf m j) (nOf m - j)) htl hne (by rw [e2]; omega) hfW
    (fun q _ _ => (hlv2 q).trans (hlv1 q)) hTn
    (tb := tabH r (tbOf m j s t)) ⟨fun _ => hK.hj, fun _ => by rw [e3]; rfl⟩ (fun _ _ => rfl) hH2
  have hps : psAt m st2.data.dmem = psAt m st.data.dmem := by
    rw [← ps_lo hB hfm (fun q hq => (hLm q hq).1)]
    exact X86.Pilot.StackOpenPs.psOf_congr fun q hq => hfb q fun hx => hHm.ps _ hBo q hq (hXB q hx)
  refine ⟨hpc, hB2, hlt, htl, h.sl, hK.hj, (hcs .r13 rfl).trans (hK.r13.trans h.r13),
    (hcs .rbx rfl).trans (hK.rbx.trans h.rbx), (hcs .r12 rfl).trans hK.r12, ?_, ?_, hws2, hrd, ?_⟩
  · rw [hcs .r15 rfl, hK.r15, twd 16 (by decide)]
  · rw [hcs .r14 rfl, hK.r14, hlenE]
  · show Cont _ _ _ (psAt m st2.data.dmem)
    rw [hps]
    exact h.cont

end

end

end X86.Pilot.ConstraintsProveFoldHPost
