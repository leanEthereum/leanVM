/-
  Rv64mc.Proof.Whir.VerifyStackedOpeningW.MidA

  `verify_stacked_opening` (66) with values from `sample` to `powers`' return (steps 59 to 70,
  `VerifyStackedOpeningB.midAB`'s run): `Sponge::sample` with its value (`SaF`, `Sample.spec` beside `SaW`, at the
  transcript's sponge, read from the entry's transcript through `Kp`), `powers(gamma, n)` with its value
  (`PwW`'s `PowersT.PostT` holds `Powers.Post`), the scales' `Vec` at `sp` (`evec_of_fresh`, at least one claim),
  the sponge then written (`Kp` widened to it) and kept by `powers`.

  ## Main definitions

  * `SaQ`, `SaF`

  ## Main results

  * `saF_of`, `evec_of_fresh`, `midAF`
-/

import Rv64mc.Proof.Whir.VerifyStackedOpeningW.Keep
import Rv64mc.Proof.Whir.VerifyWhirB.MidG

namespace Rv64mc.Proof.Whir.VerifyStackedOpeningW

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Whir
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript.TranscriptOkB (Ground StreamPlaced)
open Rv64mc.Proof.Whir.VerifyStackedOpeningT (BaseM MInv PInv tr_sample base_call tr_frame base_slot)
open Rv64mc.Proof.Whir.VerifyStackedOpeningB (MInvB PInvB rest66)
open Rv64mc.Proof.Whir.VerifyWhirB (PwW vwN qsOf pwN pwN_eq)
open Rv64mc.Gen.Verifier.VerifyStackedOpening (Link tmpl)

/-- `Sponge::sample`'s value at the sponge `r`, sealed. -/
@[irreducible] def SaQ (r : Model.SpongeRust) (regs : Reg → Word) (m : MachineState) (r' : Reg → Word)
    (m' : MachineState) : Prop :=
  Sample.Pre r regs m → Sample.Post r regs m r' m'

/-- `Sponge::sample` with no abort, its heap use (`SaW`), and its value at the sponge `r`. -/
def SaF (env : Env) (p : Lprog (Op Reg) Reg) (i need : Nat) (r : Model.SpongeRust) : Prop :=
  HoldsT env p i need (Transcript.SampleT.PreT env)
    (fun regs m r' m' => (Transcript.SampleB.PostB env regs m r' m' ∧
      (env.next m').toNat ≤ (env.next m).toNat + 0) ∧ SaQ r regs m r' m') Sample.Out

theorem saF_of {env : Env} {p : Lprog (Op Reg) Reg} {i need : Nat} (h : VerifyWhirB.SaW env p i need)
    (hp : Sample.spec env p i need) (r : Model.SpongeRust) : SaF env p i need r := by
  unfold SaF SaQ; exact imp_post h (hp r)

/-- **The scales' `Vec` from `powers`' fresh one**, at least one element. -/
theorem evec_of_fresh {env : Env} {m m' : MachineState} {a : Word} {xs : List E}
    (h : Rv64mc.Spec.Multilinear.FreshVecE env m m' a xs) (hne : xs ≠ []) : RingWeight.EVecAt env m' a xs := by
  obtain ⟨ptr, cap, hv, hf⟩ := h
  have hl := hv.len_le
  simp only [List.length_map] at hl
  have h0 : xs.length ≠ 0 := fun h => hne (List.eq_nil_of_length_eq_zero h)
  rcases hf with hf | hf
  · omega
  · refine ⟨ptr, cap, hv, ?_⟩
    unfold Env.Fresh at hf
    unfold Env.Live
    simp only [Layouts.E.byteSize] at hf ⊢
    have : 16 * xs.length ≤ 16 * cap := Nat.mul_le_mul_left _ hl
    omega

-- Raised: `midAB`'s run through `sample` and `powers`, then the values read off both calls' contracts
-- (`#count_heartbeats` measured, set at about 1.5x).
set_option maxHeartbeats 380000 in
set_option rv_sym.heap true in
/-- **`sample` and `powers` with values** (steps 59 to 70): `midAB`'s run, `gamma` the sponge's sample, the
    transcript's sponge then sampled, the scales `powers(gamma, n)` at `sp`. -/
theorem midAF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need nS nW : Nat} (hnS : 128 + nS ≤ need) (hnW : 128 + nW ≤ need)
    (hsa : ∀ r, SaF env p L.sample.idx nS r) (hpw : PwW env p L.powers.idx nW)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word}
    {m : MachineState} {t : Model.TState} {root : List (BitVec 8)} {cs : List (Model.StackWeightRust × E)}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (hal : top.toNat % 16 = 0)
    (hW : Windows env top m) (hre : regs .x2 = top)
    (hpre : VerifyStackedOpeningT.PreT env regs m) (hpa : StackedOpening.PreAl env t root cs regs m)
    (hne : cs ≠ []) (hlen : (regs .x15).toNat = cs.length) {q : Word}
    (hnext : ∀ R M, PInvF env ret top regs m t cs q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 142, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, MInvF env ret top regs m cs q R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 118, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨hI, hfit⟩, hX⟩
  have hXL := PLift.up hX
  have hpaL := PLift.up hpa
  have hsa' := hsa t.sponge
  clear hX hpa hsa
  have hlay := env.layout
  have hlim : env.stackLimit.toNat + 128 ≤ top.toNat := by omega
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, h512, hB, hq⟩ := hI
  have hr := hfit
  unfold rest66 at hr
  simp only [h512, ↓reduceIte] at hr
  have hpwf : (env.next M).toNat + pwN (regs .x15).toNat ≤ env.heapEnd.toNat := by
    generalize vwN (regs .x12).toNat (regs .x15).toNat (qsOf (regs .x12).toNat (regs .x13).toNat) = V at hr
    generalize pwN (regs .x15).toNat = P at hr ⊢
    omega
  have hBc := hB.1.2.1
  have hBn := hB.1.1.1
  have hBe := hB.1.1.2.1
  have hBs := hB.1.2.2.1
  have hBL := PLift.up hB
  have hqL := PLift.up hq
  have hP' := PLift.up hpre
  have hrL := PLift.up hr
  clear hB hq hpre hr hfit
  have hR := And.intro r1 (And.intro r2 (And.intro r3 (And.intro r4 (And.intro r5 (And.intro r6 (And.intro r7
    (And.intro r8 (And.intro r9 (And.intro r10 (And.intro r11 (And.intro r12 r13)))))))))))
  clear r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13
  rv_introT hR
  have hsp : SpongeT env M (regs .x10) := hBL.down.2.1.1
  obtain ⟨s1, s2, s3, s4⟩ := hsp
  obtain ⟨o1, o2⟩ := hBL.down.2.2.1.sponge
  have hsp128 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have o1' : (regs .x10).toNat + Layouts.Sponge.byteSize ≤ (env.next M).toNat ∨
      (top + 18446744073709551488#64).toNat ≤ (regs .x10).toNat := by omega
  clear o1
  rv_symT hp stop [142] with [hL, hlim] using [hsa', hpw]
  · rw [pwN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rfl)]
    have := hret1_21
    omega
  have hpre := hP'.down
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hro : top.toNat ≤ (regs .x11).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hO : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have hse := hlay.2.2.2
  have hs1 : ∀ a, Sample.Out (updReg (Tactic.rf (R Reg.x0) L.s3.hi (top + 18446744073709551488#64) (R Reg.x3)
      (R Reg.x4) (R Reg.x5) (R Reg.x6) (R Reg.x7) (regs Reg.x11) (regs Reg.x13) (regs Reg.x10) (R Reg.x11)
      (R Reg.x12) (R Reg.x13) (R Reg.x14) (R Reg.x15) (R Reg.x16) (R Reg.x17) (regs Reg.x12) (regs Reg.x10)
      (regs Reg.x15) (regs Reg.x14) q (regs Reg.x15) (regs Reg.x15) (regs Reg.x25) (regs Reg.x26) (regs Reg.x27)
      (R Reg.x28) (R Reg.x29) (R Reg.x30) (R Reg.x31)) Reg.x1 (L.base + 248#64)) M a →
      InRange (regs .x10) Layouts.Sponge.byteSize a := fun a h => h
  obtain ⟨hT1, hP1⟩ := tr_sample hBL.down hlim htr hs1 ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩ keep1_2
  obtain ⟨hB1, -⟩ := base_call hBL.down hlim htr hro hret1_14 hret1_23 hret1_15 (fun a h => by
    have := hs1 a h; unfold InRange at this ⊢; simp only [Layouts.Sponge.byteSize, Layouts.Transcript.byteSize] at *
    omega) keep1_1 hT1 hP1
  have hn2 := hret2_14.1
  have hout2 : ∀ a, Spec.Whir.SretOut Layouts.Vec.byteSize (updReg (Tactic.rf (r1 Reg.x0) L.s4.hi
      (top + 18446744073709551488#64) (r1 Reg.x3) (r1 Reg.x4) (r1 Reg.x5) (r1 Reg.x6) (r1 Reg.x7) (regs Reg.x11)
      (regs Reg.x13) (top + 18446744073709551488#64) (r1 Reg.x10) (r1 Reg.x11) (regs Reg.x15) (r1 Reg.x14)
      (r1 Reg.x15) (r1 Reg.x16) (r1 Reg.x17) (regs Reg.x12) (regs Reg.x10) (regs Reg.x15) (regs Reg.x14) q
      (regs Reg.x15) (top + 18446744073709551488#64) (regs Reg.x25) (regs Reg.x26) (regs Reg.x27) (r1 Reg.x28)
      (r1 Reg.x29) (r1 Reg.x30) (r1 Reg.x31)) Reg.x1 (L.base + 284#64)) m1 a →
      top.toNat - 128 ≤ a.toNat ∧ a.toNat + 80 < top.toNat := fun a h => by
    have h' : InRange (top + 18446744073709551488#64) 24 a := h
    unfold InRange at h'; omega
  have hnm := hB1.1.1.1
  obtain ⟨hT2, hP2⟩ := tr_frame hB1 hO (by omega : (top + 18446744073709551488#64).toNat ≤ top.toNat) (by omega)
    hret2_14 fun a h => by have := hout2 a h; have := env.stackLimit.isLt; omega
  obtain ⟨hB2, -⟩ := base_call hB1 hlim htr hro hret2_14 hret2_26 hret2_15 (fun a h => .inl (hout2 a h))
    keep2_1 hT2 hP2
  have hq := hqL.down
  have hb2 := hret2_25
  rw [pwN_eq (by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rfl)] at hb2
  have hr := hrL.down
  refine hnext _ _ ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hB2,
    (hq.frame hret1_14 (Nat.le_refl _)).frame hret2_14 (Nat.le_refl _), hret2_23, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
  · exact OwnSlice.of_bufT hret2_20 (by rw [← hret2_23]; exact hret2_22) hret2_14.2.1
  · unfold Ground
    rw [keep2_1 _ (Tactic.le_of_toNat (by omega)) fun h => by have := hout2 _ h; omega]
    exact hret1_20
  · exact h512
  · have := hret1_21
    generalize vwN (regs .x12).toNat (regs .x15).toNat (qsOf (regs .x12).toNat (regs .x13).toNat) = V at hr ⊢
    generalize pwN (regs .x15).toNat = P at hr hb2
    omega
  · obtain ⟨hK0, hEL, hLv⟩ := hXL.down
    obtain ⟨⟨⟨hTa, hTf, hPs, -, -, -, -⟩, -, -⟩, -⟩ := hpaL.down
    rw [hre] at hTf hPs
    have hTM := kp_transcript0 hK0 hTa hTf hPs (by omega)
    have hSp : SpongeAt M (regs .x10) t.sponge := by
      have h := hTM.sponge
      simp only [Layouts.Transcript.sponge, BitVec.add_zero] at h
      exact h
    have hq1 := hret1_22
    unfold SaQ Sample.Pre Sample.Post at hq1
    simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at hq1
    have hTf2 := hTf.2
    simp only [Layouts.Transcript.byteSize] at hTf2
    obtain ⟨g1, g2, hS1⟩ := hq1 ⟨hSp, ⟨by omega, by simp only [Layouts.Sponge.byteSize]; omega⟩⟩
    have hK1 : Kp env top m m1 (regs .x10) Layouts.Sponge.byteSize :=
      (hK0.mono (Nat.zero_le _)).frame hret1_14 (by omega) (by omega) fun b hb hna _ => hna (hs1 b hb)
    have hK2 : Kp env top m m2 (regs .x10) Layouts.Sponge.byteSize :=
      hK1.frame hret2_14 (by omega) (by omega) fun b hb _ hl => by have := hout2 b hb; omega
    have hS2 : SpongeAt m2 (regs .x10) t.sponge.sample.2 :=
      hS1.keep (by simp only [Layouts.Sponge.byteSize]; omega)
        (Env.Frame.keeps_above hret2_14 (by omega) (by omega) fun b hb ho => by
          have := hout2 b ho; unfold InRange at hb; omega)
    have hm1 := hret1_14.2.1
    have hH : HeapKept env M m2 := Transcript.HeapKept.trans
      (HeapKept.of_frame hret1_14 hBe fun b hb => by have := hs1 b hb; unfold InRange at this; omega)
      (HeapKept.of_frame hret2_14 hm1 fun b hb => by have := hout2 b hb; omega)
    have hv : Rv64mc.Spec.Multilinear.FreshVecE env m1 m2 (top + 18446744073709551488#64)
        (scalesOf t cs.length) := by
      have h := hret2_16
      rw [g1, g2, hlen, Prod.mk.eta] at h
      exact h
    have hsn : scalesOf t cs.length ≠ [] := fun h => hne (List.eq_nil_of_length_eq_zero (by
      have := congrArg List.length h; rw [scalesOf_length] at this; exact this))
    refine ⟨hK2, by simpa using hS2, keepEList hH hEL (by simpa using hLv), ?_, evec_of_fresh hv hsn⟩
    unfold Env.Live at hLv ⊢; have := hH.1; omega

end Rv64mc.Proof.Whir.VerifyStackedOpeningW
