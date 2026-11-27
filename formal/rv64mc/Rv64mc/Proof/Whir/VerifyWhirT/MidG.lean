/-
  Rv64mc.Proof.Whir.VerifyWhirT.MidG

  `verify_whir::<verify_stacked_opening::{closure#1}>`, part 6a7: after `sample_queries` (template steps 325 to
  342, program counters 650 to 686): its `Err` to the exit, the queries' capacity spilled at `sp + 0x30`,
  `Sponge::sample` (the combination randomness), spilled at `sp + 0x28`, `sp + 0x20`, `powers` of it into
  `sp + 0x240` (the query weights), to `N7`.

  ## Main definitions

  * `WS`: the weights' slice at `sp + 0x248`; `N7`

  ## Main results

  * `tr_sample_m`, `pw_ok`
-/

import Rv64mc.Proof.Whir.VerifyWhirT.MidF
import Rv64mc.Proof.Transcript.SampleT
import Rv64mc.Proof.Field.PowersT

namespace Rv64mc.Proof.Whir.VerifyWhirT

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT BufT)
open Rv64mc.Proof.Runtime.VecHdrT (vecCap_eq vecPtr_eq vecLen_eq)
open Rv64mc.Proof.Multilinear.OwnSliceT (OwnSlice)
open Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Transcript (getMem_setMem_off)
open Rv64mc.Gen.Verifier.Whir.VerifyWhirVerifyStackedOpeningClosure1 (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

/-- **The transcript across `Sponge::sample`** of its sponge, from `sp`. -/
theorem tr_sample_m {env : Env} {ret top : Word} {regs : Reg → Word} {m M X : MachineState}
    {out' : Word → Prop} (hB : BaseM env ret top regs m M) (hlim : env.stackLimit.toNat + 704 ≤ top.toNat)
    (htr : top.toNat ≤ (regs .x10).toNat) (hout : ∀ a, out' a → InRange (regs .x10) Layouts.Sponge.byteSize a)
    (hS : Transcript.SpongeReprT.SpongeT env X (regs .x10))
    (hk2 : ∀ a : Word, a.toNat < (env.next M).toNat ∨ (top + 18446744073709550912#64).toNat ≤ a.toNat →
      ¬ out' a → X.getMem a = M.getMem a) :
    TranscriptAtT env X (regs .x10) ∧ X.getMem (regs .x10 + 328#64) = M.getMem (regs .x10 + 328#64) := by
  have hlay := env.layout
  obtain ⟨-, hT, ⟨-, hOq, hOq'⟩, -⟩ := hB
  have hap := hT.2.2.1
  have hwq := hT.2.1
  unfold Apart at hap
  unfold InWin at hwq
  simp only [Layouts.Transcript.byteSize, Layouts.Proof.byteSize] at hap hOq hOq' hwq
  have hsz : Layouts.Sponge.byteSize = 328 := rfl
  have e704 : (top + 18446744073709550912#64).toNat = top.toNat - 704 := by tn
  have nq : ∀ c : Nat, c ≤ 16 → X.getMem (M.getMem (regs .x10 + 328#64) + BitVec.ofNat 64 c) =
      M.getMem (M.getMem (regs .x10 + 328#64) + BitVec.ofNat 64 c) := fun c hc => by
    have e : (M.getMem (regs .x10 + 328#64) + BitVec.ofNat 64 c).toNat = (M.getMem (regs .x10 + 328#64)).toNat + c :=
      toNat_add_ofNat (by omega)
    refine hk2 _ (by rw [e, e704]; omega) fun ho => ?_
    have := hout _ ho
    unfold InRange at this
    rw [e, hsz] at this
    omega
  have e328 : (regs .x10 + 328#64).toNat = (regs .x10).toNat + 328 := toNat_add_ofNat (by omega)
  have n328 : X.getMem (regs .x10 + 328#64) = M.getMem (regs .x10 + 328#64) :=
    hk2 _ (by rw [e328, e704]; omega) fun ho => by
      have := hout _ ho; unfold InRange at this; rw [e328, hsz] at this; omega
  exact ⟨hT.of_sponge hS n328 (nq 8 (by omega)) (nq 16 (by omega)), n328⟩

/-- The query weights `powers` returned, at `sp + 0x240` (pointer at `sp + 0x248`, length at `sp + 0x250`), as the
    `Queries` glued claim's `GElemT` asks them: `SliceN` of 16-byte elements. -/
def WS (env : Env) (top : Word) (X : MachineState) : Prop :=
  InducedWeightT.SliceN env (X.getMem (top + 18446744073709551496#64)) (X.getMem (top + 18446744073709551504#64)) 16

/-- **After `powers`** (step 343): `PC`, the transcript `x18`, the queries' slice `(x20, x23)` (8-byte words),
    `RdW`, `NM`, `HS`, `OP`, `WS`, the queries' capacity (spilled at `sp + 0x30`, the `Queries` glued claim's tag)
    not the niche. -/
def N7 (env : Env) (ret top : Word) (regs : Reg → Word) (m : MachineState) (lv : Nat) (R : Reg → Word)
    (X : MachineState) : Prop :=
  PC top R X ∧ R .x18 = regs .x10 ∧ InducedWeightT.SliceN env (R .x20) (R .x23) 8 ∧ RdW top lv X ∧
    NM env ret top regs m lv X ∧ HS env top X ∧ OP env top X ∧ WS env top X ∧
    X.getMem (top + 18446744073709550960#64) ≠ 18446744073709551615#64

/-- A vector's capacity is not the niche. -/
theorem cap_ne_m {env : Env} {M : MachineState} {a : Word} {s : Nat} (h : VecT env M a s) (hs : 0 < s) :
    vecCap M a ≠ 18446744073709551615#64 := by
  obtain ⟨-, ⟨-, -, -, hc⟩, -⟩ := h
  rw [Runtime.GrowOne.rvCapAt_eq, ← vecCap_eq] at hc
  intro he
  rw [he] at hc
  have : (18446744073709551615#64 : Word).toNat = 18446744073709551615 := rfl
  rw [this] at hc
  have := Nat.le_mul_of_pos_right 18446744073709551615 hs
  omega

set_option rv_sym.heap true in
/-- **The query weights** (steps 325 to 342): `sample_queries`' `Err` to the exit, the spill, `Sponge::sample`, its
    two spills, `powers`. -/
theorem pw_ok (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needW : Nat} (hnS : 704 + needS ≤ need) (hnW : 704 + needW ≤ need)
    (hsa : Transcript.SampleT.specT env p L.sample.idx needS)
    (hpw : Field.PowersT.SpecT env p L.powers.idx needW)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hre : regs .x2 = top) (hpre : PreT env regs m) {lv : Nat}
    (hexit : ∀ R M, R .x2 = top + 18446744073709550912#64 ∧ BaseM env ret top regs m M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1250, ret, top⟩ :: rest, R, M⟩)
    (hok : ∀ R X, N7 env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 686, ret, top⟩ :: rest, R, X⟩) :
    ∀ R X, N6 env ret top regs m lv R X →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 650, ret, top⟩ :: rest, R, X⟩ := by
  rintro R M ⟨⟨h2, h19, h26, h22, h27⟩, h18, hRd, hN, hS, hOP, hV⟩
  have hB := hN.lv.base
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hO0 : OwnedT env m top (regs .x10) := hre ▸ hpre.2.1
  have htr : top.toNat ≤ (regs .x10).toNat := hre ▸ hpre.2.2.1
  have hrt : top.toNat ≤ (regs .x15).toNat := hre ▸ hpre.2.2.2.2.2.2.1
  have hP := PLift.up hpre
  clear hpre
  have hR := And.intro h2 (And.intro h19 h18)
  rv_introT hR
  have hlim : env.stackLimit.toNat + 704 ≤ top.toNat := by omega
  have hX := PLift.up (And.intro hN (And.intro hRd (And.intro h26 (And.intro h22 (And.intro h27
    (And.intro hS (And.intro hOP hV)))))))
  clear hN hRd h26 h22 h27 hS hOP hV
  obtain ⟨-, ⟨⟨t1, t2, t3, t4⟩, t5, t6, t7, t8, t9⟩, ⟨⟨o1, o2⟩, ⟨o3, o4⟩⟩, -⟩ := hB
  rv_symT hp stop [1250, 686] with [hL, hlim] using [hsa, hpw]
  all_goals
    obtain ⟨hN, hRd, h26, h22, h27, hS, hOP, hV⟩ := hX.down
    have hlay := env.layout
    have hnx : (env.next m).toNat ≤ env.heapEnd.toNat := le_trans hn0 hnM
  · exact hexit _ _ ⟨rfl, hN.lv.base⟩
  obtain ⟨n1, d1, x1⟩ := nm_st (c := 18446744073709550960#64) (v := M.getMem (top + 18446744073709551400#64)) hN
    hRd hO0 hlim (by decide) (by decide) (.inl (by decide)) (by decide) (by decide)
  have T1 := tr_sample_m n1.lv.base hlim htr (fun a ha => by
    simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte] at ha; exact ha)
    ⟨hret1_16, hret1_17, hret1_18, hret1_19⟩ keep1_2
  obtain ⟨n2, d2, F2, -⟩ := nm_call n1 d1 hO0 hlim htr hrt hret1_14 hret1_20 hret1_15 (fun a ha => by
    simp only [Sample.Out, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.Sponge.byteSize] at ha
    simp only [InRange, Layouts.Transcript.byteSize]
    exact .inr ⟨by omega, by omega⟩) keep1_1 T1.1 T1.2
  obtain ⟨n3, d3, x3⟩ := nm_st (c := 18446744073709550952#64) (v := r1 Reg.x10) n2 d2 hO0 hlim (by decide)
    (by decide) (.inl (by decide)) (by decide) (by decide)
  obtain ⟨n4, d4, x4⟩ := nm_st (c := 18446744073709550944#64) (v := r1 Reg.x11) n3 d3 hO0 hlim (by decide)
    (by decide) (.inl (by decide)) (by decide) (by decide)
  have e488 : (top + 18446744073709551488#64).toNat = top.toNat - 128 := by tn
  have hT2 := tr_frame n4.lv.base hO0 (by tn) (by omega) hret2_14 fun a ha => by
    simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.Vec.byteSize, e488] at ha
    omega
  obtain ⟨n5, d5, F5, -⟩ := nm_call n4 d4 hO0 hlim htr hrt hret2_14 hret2_25 hret2_15 (fun a ha => by
    simp only [Spec.Whir.SretOut, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, InRange,
      Layouts.Vec.byteSize, e488] at ha
    exact .inl ⟨by omega, by omega⟩) keep2_1 hT2.1 hT2.2
  have kw : ∀ c : Word, (c = 18446744073709551352#64 ∨ c = 18446744073709551360#64 ∨
      c = 18446744073709551312#64 ∨ c = 18446744073709551064#64 ∨ c = 18446744073709551072#64 ∨
      c = 18446744073709550992#64 ∨ c = 18446744073709551000#64) →
      m2.getMem (top + c) = M.getMem (top + c) := by
    rintro c (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
      rw [F5 _ (by decide) (by decide), getMem_setMem_off (by decide), getMem_setMem_off (by decide),
        F2 _ (by decide) (by decide), getMem_setMem_off (by decide)]
  have hv := hV hc
  obtain ⟨-, -, -, pe, le⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
  simp only [BitVec.reduceAdd] at pe le
  have hq := sl_of_vecT (by omega) hv hnM
  rw [pe, le] at hq
  have V : VecT env m2 (top + 18446744073709551488#64) 16 :=
    ⟨hret2_17, ⟨hret2_18, hret2_19, hret2_20, hret2_21⟩, hret2_22⟩
  have hw := sl_of_vecT (by omega) V hret2_14.2.1
  obtain ⟨-, -, -, pw, lw⟩ := Runtime.SavedT.hdr_at top 18446744073709551488#64 m2
  simp only [BitVec.reduceAdd] at pw lw
  rw [pw, lw] at hw
  refine hok _ _ ⟨pc_keep ⟨h2, h19, h26, h22, h27⟩ (kw _ (.inl rfl)) (kw _ (.inr (.inl rfl)))
    (kw _ (.inr (.inr (.inl rfl)))) h2.symm h19.symm rfl rfl rfl, rfl, hq, d5, n5, ?_, ?_, hw, ?_⟩
  · unfold HS at hS ⊢
    rw [kw _ (.inr (.inr (.inr (.inl rfl)))), kw _ (.inr (.inr (.inr (.inr (.inl rfl)))))]
    exact hS
  · unfold OP at hOP ⊢
    rw [kw _ (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))), kw _ (.inr (.inr (.inr (.inr (.inr (.inr rfl))))))]
    refine ownSlice_mono hOP ?_
    have h1 := hret1_14.1
    have h2 := hret2_14.1
    rw [x1] at h1
    rw [x4, x3] at h2
    omega
  · obtain ⟨-, -, cS, -, -⟩ := Runtime.SavedT.hdr_at top 18446744073709551400#64 M
    rw [F5 _ (by decide) (by decide), getMem_setMem_off (by decide), getMem_setMem_off (by decide),
      F2 _ (by decide) (by decide), MachineState.getMem_setMem_eq, ← cS]
    exact cap_ne_m hv (by omega)

end Rv64mc.Proof.Whir.VerifyWhirT
