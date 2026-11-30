/-
  Rv64mc.Proof.Whir.VerifyWhirB.RoundN

  The round's `next_scalars(4)` in `verify_whir::<verify_stacked_opening::{closure#1}>`'s no-abort proof (template
  steps 130 to 137, `VerifyWhirT.ns_ok`'s): with no abort (`NsW`: no ground challenge waiting, the stream `Placed`
  by `sp_base`, the heap holding `nsN 4` out of the round's `rcN`), its result of four elements unless `Err`.

  ## Main definitions

  * `NsW`

  ## Main results

  * `ns_okB`
-/

import Rv64mc.Proof.Whir.VerifyWhirB.RoundDefs
import Rv64mc.Proof.Transcript.NextScalarsEB

namespace Rv64mc.Proof.Whir.VerifyWhirB

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground)
open Rv64mc.Proof.Whir.VerifyWhirT (RInv NInv base_call rinv_call)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

/-- `next_scalars` with no abort, exactly `count` elements, and its heap use (`BoolB2b2.nextScalarsWE`'s form). -/
def NsW (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) : Prop :=
  HoldsT env p i need (Transcript.NextScalarsB.PreB env)
    (fun r m r' m' => Transcript.NextScalarsEB.PostE env r m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + Transcript.NextScalarsB.nsBudget r m)
    (NextScalar.Out Layouts.ResultVecE.byteSize)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

set_option rv_sym.heap true in
/-- **`next_scalars(4)` with no abort** (steps 130 to 137) into the slot `sp + 0x140`, from the round loop's head. -/
theorem ns_okB (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needN : Nat} (hnN : 704 + needN ≤ need) (hns : NsW env p L.nextScalars.idx needN)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : VerifyWhirT.PreT env regs m) (hCB : CtxB env regs m) {fp : Word} {N0 lv r : Nat}
    (hok : ∀ R M, NInvB env ret top regs m fp N0 lv r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 276, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, RInvB env ret top regs m fp N0 lv r R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 260, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h8, h19, h27, h9, hr, h18, hlr, hRd, hLv⟩, hXL, hg, hal, hXB, hGL⟩
  have hB := hLv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  have hsp := sp_base hB hpre hre hnx (by omega) hCB.sp
  have hrF : r < FOf (LOf regs) lv := by rw [← (xl_get hXL).2.2.2.1]; exact hr
  have hb4 : (env.next M).toNat + nsN 4 ≤ env.heapEnd.toNat := by
    have hb := xb_fit hXB
    rw [rk_head hrF] at hb
    generalize rk regs m lv r + gaN (LOf regs) = P at hb
    generalize nsN 4 = S at hb ⊢
    omega
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 (And.intro h8 h19)
  rv_introT hR
  have hX := PLift.up (And.intro hLv (And.intro hRd (And.intro h27 (And.intro h9 (And.intro hr
    (And.intro h18 (And.intro hlr (And.intro hXL (And.intro hal hXB)))))))))
  clear hLv hRd h27 h9 hr h18 hlr hXL hal hXB
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rv_symT hp stop [276] with [hL, hlim] using [hns]
  · exact hg
  · unfold Fits
    rw [nsN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rfl)]
    exact hb4
  obtain ⟨hLv, hRd, h27, h9, hr, h18, hlr, hXL, hal, hXB⟩ := hX.down
  have hB := hLv.base
  have hT1 : TranscriptAtT env m1 (regs .x10) :=
    ⟨⟨hret1_16, hret1_17, hret1_18, hret1_19⟩, hret1_20, hret1_21, hret1_22, hret1_23, hret1_24⟩
  have e384 : (top + 18446744073709551232#64).toNat = top.toNat - 384 := by tn
  have hout : ∀ a, NextScalar.Out Layouts.ResultVecE.byteSize (updReg (Tactic.rf (R Reg.x0) L.s2.hi
      (top + 18446744073709550912#64) (R Reg.x3) (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (regs Reg.x10) (R Reg.x9)
      (top + 18446744073709551232#64) (regs Reg.x10) (4#64) (R Reg.x13) (R Reg.x14) (R Reg.x15) (R Reg.x16)
      (R Reg.x17) (R Reg.x18) (18446744073709551615#64) (R Reg.x20) (R Reg.x21) (R Reg.x22) (R Reg.x23) (R Reg.x24)
      (R Reg.x25) (R Reg.x26) (R Reg.x27) (R Reg.x28) (R Reg.x29) (R Reg.x30) (R Reg.x31)) Reg.x1 (L.base + 540#64))
      M a → (top.toNat - 440 ≤ a.toNat ∧ a.toNat < top.toNat - 320) ∨
        InRange (regs .x10) Layouts.Transcript.byteSize a := fun a ha => by
    simp only [NextScalar.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.ResultVecE.byteSize, Layouts.Sponge.byteSize, Layouts.Transcript.byteSize,
      Layouts.Transcript.stream_offset] at ha ⊢
    rw [e384] at ha
    rcases ha with h | h | h
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr ⟨by omega, by omega⟩
    · have h26 := hret1_26
      simp only [Layouts.Transcript.byteSize] at h26
      subst h; rw [toNat_add_ofNat (by omega)]; exact .inr ⟨by omega, by omega⟩
  have hlay := env.layout
  obtain ⟨-, rd1⟩ := base_call hB hlim htr hro hret1_14 hret1_34 hret1_15 (fun a ha => by
    rcases hout a ha with h | h
    · exact .inl ⟨by omega, by omega⟩
    · exact .inr (.inl h)) keep1_1 hT1 hret1_29
  have hn1 := hret1_33
  rw [nsN_eq (k := 4) (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rfl)] at hn1
  refine hok _ _ ⟨⟨rinv_call ⟨h2, h8, h19, h27, h9, hr, h18, hlr, hRd, hLv⟩ hO0 hlim htr hro hret1_14 hret1_34
    hret1_15 hout keep1_1 hT1 hret1_29 h2.symm h8.symm h19.symm rfl rfl rfl, rfl, rfl, rfl, hret1_30⟩, ?_, hret1_31,
    fun h => by
      have := hret1_32 h
      rwa [show top + 18446744073709551232#64 + 16#64 = top + 18446744073709551248#64 by
        rw [BitVec.add_assoc]; rfl] at this, ?_⟩
  rotate_left
  · obtain ⟨-, -, -, -, lX⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 m1
    obtain ⟨-, -, -, -, lM⟩ := Runtime.SavedT.hdr_at top 18446744073709551320#64 M
    simp only [BitVec.reduceAdd] at lX lM
    unfold GLen at hGL ⊢
    have e : (top + 18446744073709551336#64).toNat = top.toNat - 280 := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [lX, rd1 _ (by rw [e]; omega) fun ho => ?_, ← lM]
    · exact hGL
    · rcases hout _ ho with h | h
      · rw [e] at h; omega
      · unfold InRange at h; rw [e] at h; omega
  refine rb_frame ⟨hXL, hal, hXB⟩ hLv.g.1 hret1_14 (fun b hb => ?_) ?_ (by omega) fun a h1 h2 h3 => ?_
  · rcases hout b hb with h | h
    · omega
    · unfold InRange at h; omega
  · rw [rk_head hrF]
    exact Nat.le_trans (Nat.add_le_add_right hn1 _) (Nat.le_of_eq (Nat.add_assoc _ _ _))
  · clear hn1 hb4
    refine rd1 a ((Nat.sub_le_sub_left (by decide) _).trans h1) fun ho => ?_
    rcases hout a ho with h | h
    · exact h3 h
    · unfold InRange at h; omega

end Rv64mc.Proof.Whir.VerifyWhirB
