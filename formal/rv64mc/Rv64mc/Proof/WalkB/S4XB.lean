/-
  Rv64mc.Proof.WalkB.S4XB

  `table_sumcheck`'s (54) no-abort contract at `walk`'s call (label 284), sealed (`tsSealedX`): from `TsPreX` (through
  `preB_of`, its precondition `TableSumcheckB.PreB`) to `TsPostX`, over the statement `H54Pt`. The total half is
  `WalkT.ts_sealed`'s and `WalkT.tsH`'s: the call writes only its slot's first 24 bytes, the sponge and the stream
  offset, so the memory after it agrees with the one before `dot` below `NEXT`, at and above `top` and on `walk`'s
  frame words apart from those (`Agree`, the `Layout`'s 192 bytes among them). That keeps the Model layout
  (`layM_keepA`), the out-of-domain point's length, the claims fitting it (`claimsFit_keep`), the stream `Placed`
  and `H5B` (`H5B.keep`). The no-abort half: `NEXT` within `tsBudget ≤ cS4`; unless `Err`, no ground challenge
  waiting (`PostX`) and the rows `RowsW` from `RowsLenP54`: six rows (`min(tables, heights)`), row `j`'s point the
  `j`-th height word long, which is `l.tableLogHeights[j]` (`hts_of`), and its values `TABLE_WIDTHS[j]` long and
  `Placed` (`RowsX` at opcode `j`, `opN_eq`).

  ## Main results

  * `tsSealedX`
-/

import Rv64mc.Proof.WalkB.S4XA

namespace Rv64mc.Proof.WalkB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Runtime Rv64mc.Spec.Transcript
open Rv64mc.Proof.WalkT (Ctx sp tr BaseM Agree W5 H5)
open Rv64mc.Proof.Runtime.WinB (Placed)
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Spec.Layout.BuildLayout (BuiltLayoutAt)
open Rv64mc.Proof.Layout.LayoutOkB (LayoutOkI)

variable {env : Env}

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- A word between `t - lo` and `t - lo + n` lies in the frame below the saved slots. -/
private theorem winS4 {t a lo n : Nat} (h1 : t - lo ≤ a) (h2 : a < t - lo + n) (hl : lo ≤ 1264) (hn : n + 104 ≤ lo)
    (ht : 1264 ≤ t) : t - 1264 ≤ a ∧ a + 104 < t := by omega

/-- **`table_sumcheck`'s no-abort contract at its call** (label 284), from `TsPreX` to `TsPostX`. -/
theorem tsSealedX {p : Lprog (Op Reg) Reg} {j n54 : Nat} {ret top : Word} {regs : Reg → Word} {m M : MachineState}
    {c18 c23 n : Word} (h54 : H54Pt env p j n54) (hC : Ctx env top regs m)
    (hlim : env.stackLimit.toNat + 1264 ≤ top.toNat) (htop : top.toNat ≤ 0xc0000000) (hal : top.toNat % 16 = 0) :
    HoldsT env p j n54 (TsPreX env ret top regs m M c18 c23 n) (TsPostX env ret top regs m M c23)
      Bus.TableSumcheckT.Out := by
  have hl := env.layout
  have hsp : (sp top).toNat = top.toNat - 1264 := by tn
  have es : (top + 18446744073709551056#64).toNat = top.toNat - 560 := by tn
  have etr' : (tr top).toNat = top.toNat - 1112 := by tn
  have et : sp top + 24#64 = top + 18446744073709550376#64 := by simp only [sp, BitVec.add_assoc]; rfl
  refine Isa.TContract.mono h54 (fun ret' top' r M' ⟨⟨he, h2', h3', h4', hcp, h6'⟩, hW'⟩ =>
    ⟨⟨he, h2', h3', h4', preB_of hC hlim htop hal hcp, h6'⟩, hW'⟩)
    (fun ret' top' r M' r' m' hpre ⟨⟨ha, hf, hst, hP⟩, hc⟩ => ?_) (fun _ _ _ _ _ _ _ h => h)
  have he2 := hpre.1.1.2
  have hcp := hpre.1.2.2.2.2.1
  have hbud := tsBudget_le hcp
  unfold TsPreX at hcp
  obtain ⟨hTH, hnx0, -, -, hS, -, hLM, hHB⟩ := hcp
  unfold WalkT.TsPreH at hTH
  obtain ⟨hT, hH⟩ := hTH
  obtain ⟨hB4', kw0⟩ := WalkT.ts_mid hC hlim hT
  have hT' := hT
  unfold WalkT.TsPre at hT'
  obtain ⟨e2, e10, e11, e12, e13, e14, -, -, -, -, -, -, -, -, -, e24, hf0, hk0, -, -, hB4⟩ := hT'
  have e2' : top' = sp top := he2.symm.trans e2
  subst e2'
  refine ⟨⟨ha, hf, hst, ?_⟩, hc⟩
  have etr : Bus.TableSumcheckT.tr M' (r .x2) = tr top := by unfold Bus.TableSumcheckT.tr; rw [e2, et, e24]
  obtain ⟨⟨⟨hPT, hPX⟩, hRL⟩, hnx⟩ := hP
  unfold Bus.TableSumcheckT.PostT at hPT
  rw [etr, e10] at hPT
  obtain ⟨hTt, -, hP328, hrows⟩ := hPT
  have hnM : (env.next M).toNat ≤ env.heapEnd.toNat := hB4.1.1.1.2.1
  have hnM' : (env.next M').toNat ≤ env.heapEnd.toNat := hB4'.1.1.1.2.1
  have htl := top.isLt
  -- The total half (`ts_sealed`, `tsH`).
  have hO : ∀ a, Bus.TableSumcheckT.Out r M' a ↔ InRange (top + 18446744073709551056#64) 24 a ∨
      InRange (tr top) Layouts.Sponge.byteSize a ∨ a = tr top + BitVec.ofNat 64 Layouts.Transcript.stream_offset :=
    fun a => by unfold Bus.TableSumcheckT.Out; rw [etr, e10]
  have e336 : (tr top + BitVec.ofNat 64 Layouts.Transcript.stream_offset).toNat = top.toNat - 776 := by
    simp only [Layouts.Transcript.stream_offset]; rw [toNat_add_ofNat (by omega)]; omega
  have ho : ∀ a, Bus.TableSumcheckT.Out r M' a → top.toNat - 1264 ≤ a.toNat ∧ a.toNat + 104 < top.toNat :=
    fun a h => by
      rcases (hO a).1 h with h | h | h
      · unfold InRange at h; rw [es] at h; exact winS4 h.1 h.2 (by decide) (by decide) (by omega)
      · unfold InRange at h; simp only [Layouts.Sponge.byteSize] at h; rw [etr'] at h
        exact winS4 h.1 h.2 (by decide) (by decide) (by omega)
      · rw [h, e336]; omega
  have hw : ∀ b : Word, (top.toNat - 1184 ≤ b.toNat ∧ b.toNat < top.toNat - 1112) ∨
      (top.toNat - 752 ≤ b.toNat ∧ b.toNat < top.toNat - 560) ∨
      (top.toNat - 320 ≤ b.toNat ∧ b.toNat < top.toNat - 296) → ¬ Bus.TableSumcheckT.Out r M' b :=
    fun b hb h => by
      rcases (hO b).1 h with h | h | h
      · unfold InRange at h; rw [es] at h; omega
      · unfold InRange at h; simp only [Layouts.Sponge.byteSize] at h; rw [etr'] at h; omega
      · rw [h, e336] at hb; omega
  obtain ⟨b, rd, -⟩ := hB4'.call hC hlim hf hc hst ho
    (fun a h1 h2 => hf.getMem_above (by omega) (BitVec.le_def.1 h1) h2) hTt hP328 hw
  obtain ⟨bB, bO, bL, b3, bC, -⟩ := b
  have k90 := rd (top + 18446744073709550496#64) (by tn) fun h => hw _ (.inl ⟨by tn, by tn⟩) h
  have hoH : ∀ a, Bus.TableSumcheckT.Out r M' a → top.toNat ≤ a.toNat + 1112 ∧ a.toNat + 104 < top.toNat ∧
      (top.toNat ≤ a.toNat + 560 ∨ a.toNat + 1120 < top.toNat ∨ top.toNat ≤ a.toNat + 1112 ∧
        a.toNat + 752 < top.toNat) := fun a h => by
    rcases (hO a).1 h with h | h | h
    · unfold InRange at h; rw [es] at h; omega
    · unfold InRange at h; simp only [Layouts.Sponge.byteSize] at h; rw [etr'] at h; omega
    · rw [h, e336]; omega
  have hA1 : Agree env top M M' := WalkT.Agree.of_frame hf0 (by omega) (by omega) hnM fun a ha => by
    unfold InRange at ha; omega
  have hA2 : Agree env top M' m' := WalkT.Agree.of_frame hf (by omega) (by omega) hnM' fun a ha => by
    have := hoH a ha; omega
  have hA := hA1.trans hA2
  have kw : ∀ b : Word, top.toNat ≤ b.toNat + 1232 → (top.toNat ≤ b.toNat + 1120 → b.toNat + 1112 < top.toNat ∨
      top.toNat ≤ b.toNat + 752 ∧ b.toNat + 560 < top.toNat) → m'.getMem b = M.getMem b := fun b h1 h2 => by
    have hspl : env.stackLimit.toNat ≤ (sp top).toNat := by omega
    have hsb' : (sp top).toNat ≤ b.toNat := by omega
    have hsb : sp top ≤ b := Tactic.le_of_toNat hsb'
    exact (hf.getMem_above hspl hsb' fun h => by have := hoH b h; omega).trans
      (hk0 b hsb fun h => by unfold InRange at h; omega)
  have hH' : H5 env top regs m m' c23 (m'.getMem (top + 18446744073709550496#64)) := by
    rw [kw _ (by tn) fun h => .inl (by tn)]
    exact hH.keepW hA fun b hb => kw b (by unfold W5 at hb; omega) fun _ => by unfold W5 at hb; omega
  -- The no-abort half.
  have ea : (lay top).toNat = top.toNat - 752 := by tn
  have hlk : Keeps M m' (lay top) 192 := fun b hb => by
    unfold InRange at hb; rw [ea] at hb; exact kw b (by omega) fun _ => .inr ⟨by omega, by omega⟩
  have h328 : m'.getMem (tr top + 328#64) = M.getMem (tr top + 328#64) :=
    hP328.trans (kw0 _ (by rw [toNat_add_ofNat (by omega)]; omega))
  have hK : HeapKept env M m' := ⟨hA.next, hA.below⟩
  obtain ⟨⟨lm, hLW⟩, -⟩ := hB4.2.2.1
  have hbc : M.getMem (lay top + 144#64) = regs .x11 := hLW.2.2.2.2.2.2.1
  have hCl := hB4.2.2.2.2.1
  have k90' := kw (top + 18446744073709550496#64) (by tn) fun h => .inl (by tn)
  have k70 := kw (top + 18446744073709550464#64) (by tn) fun h => .inl (by tn)
  have k60 := kw (top + 18446744073709550448#64) (by tn) fun h => .inl (by tn)
  unfold TsPostX WalkT.TsPostH WalkT.TsPost
  refine ⟨⟨⟨bB, bO, bL, b3, bC, fun hne => ⟨M', by rw [k90]; exact hB4'.2.2.2.2.1.1, hrows hne⟩⟩, hH'⟩,
    streamPlaced_keepX hS hB4.1 hC hA h328, by omega,
    layM_keepA hlim hC hbc hB4.1.1.1.1 hK hlk hA.above hLM fun l bc hBL _ hOk hPl => ⟨?_, ?_, ?_⟩,
    ?_⟩
  · have hO6 := hPl.1
    unfold OodW at hO6 ⊢; rw [k60]; exact hO6
  · rw [k90', k70]
    exact claimsFit_keep hPl.2.1 hBL hK (by rw [ea]; omega) hlk (claims_below hCl)
  · intro hne
    have hne' : m'.getMem (r .x10) ≠ 18446744073709551615#64 := by rw [e10]; exact hne
    have hG := hPX hne'
    rw [etr] at hG
    obtain ⟨hlen, hRX, hPt⟩ := hRL hne'
    rw [e10] at hlen hRX hPt
    have t6 := tabLen_of hBL hOk
    obtain ⟨h6, hH6, -, hHk⟩ := hts_of hBL hOk
    have hTO : TabOps env (r .x11) M' := by rw [e11]; exact (tabOps_of hBL hOk).keep hA1
    have hmin : min (Bus.TableSumcheckB.nT r) (Bus.TableSumcheckB.nH r) = 6 := by
      show min (r .x12).toNat (r .x14).toNat = 6
      rw [e12, e14, t6, h6]; rfl
    rw [hmin] at hlen hRX hPt
    refine ⟨hG, hlen, fun i hi => ⟨?_, ?_, ?_⟩⟩
    · rw [(hPt i hi).1]
      show (M'.getMem (r .x13 + BitVec.ofNat 64 (8 * i))).toNat = _
      obtain ⟨e1, e2'⟩ := hHk i hi
      have hd : l.tableLogHeights.getD i 0 < 2 ^ 64 := by have := (hts_of hBL hOk).2.2.1; omega
      rw [e13, hA1.below _ (by rw [toNat_add_ofNat (by omega)]; omega), e1, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt hd]
    · have h1 := (hRX i hi).1
      rw [opN_eq hTO hi, BitVec.add_assoc, ofNat_addS4] at h1
      exact h1
    · have h2 := (hRX i hi).2
      rw [opN_eq hTO hi, BitVec.add_assoc, ofNat_addS4] at h2
      exact h2
  · rw [k90']
    exact hHB.keep ⟨hA.next, fun b hb _ => hA.below b hb, hA.above, hlk⟩

end Rv64mc.Proof.WalkB

/-- info: 'Rv64mc.Proof.WalkB.tsSealedX' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.WalkB.tsSealedX
