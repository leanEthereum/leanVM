/-
  Rv64mc.Proof.Bus.GkrBV.Entry

  From the prologue of `verify_gkr_grand_products` to the loop's head (`GkrB.ent_okBP`) with the values' length: the
  depth-`0` `Ok` stores the values `[shared, shared, count]` with `x23 = 3` (`GkrBV.OInvB`); the error paths go
  through `GkrBV.err_okB`.

  ## Main results

  * `ent_okBP`
-/

import Rv64mc.Proof.Bus.GkrB.Entry
import Rv64mc.Proof.Bus.GkrBV.Fin

namespace Rv64mc.Proof.Bus.GkrBV

open RiscvZkvm.Rv64 Lprog Lprog.RiscV Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Bus.GkrT (Ctx BaseM EInv NsPre NsPost Vals6 frs base_post ns_out base_none base_slot base_fresh
  vals6 slOk_empty tr_low)
open Rv64mc.Proof.Bus.GkrB
open Rv64mc.Gen.Verifier.Bus.VerifyGkrGrandProducts (Link tmpl)

set_option hygiene false in
/-- A word `top + c` of the frame, as a number. -/
local macro "tn" : tactic => `(tactic| (rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega))

variable {env : Env} {ret top : Word} {regs : Reg → Word} {m M : MachineState}

set_option rv_sym.heap true in
/-- **From the prologue to the loop's head with no abort**, the head's point (`(8, 0)`) `Placed` besides `HInvB`. -/
theorem ent_okBP (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needS needA needG : Nat} (hnS : 416 + needS ≤ need) (hnA : 416 + needA ≤ need)
    (hnG : 416 + needG ≤ need) (hns : NsW env p L.nextScalar.idx needS) (hal : AlW env p L.alloc.idx needA)
    (hgb : GbW env p L.grindingBits.idx needG)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hCB : CtxB env regs m)
    (hfin : ∀ R M, FInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 78, ret, top⟩ :: rest, R, M⟩)
    (hhead : ∀ R M, HInvB env ret top regs m (regs .x11) R M →
      Runtime.WinB.Placed env M (R .x25) (16 * (R .x20).toNat) →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 162, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, EInvB env ret top regs m R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 28, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h10, h11, h12, hB⟩, htag, hnx⟩
  have hlim : env.stackLimit.toNat + 416 ≤ top.toNat := by omega
  have hns' := ns_sealedB (ret := ret) hns hC hCB hlim hW.top_le h16
  have hR : R .x2 = top + 18446744073709551200#64 ∧ R .x10 = regs .x10 ∧ R .x11 = regs .x11 ∧
    R .x12 = regs .x12 := ⟨h2, h10, h11, h12⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hge : 268435456 ≤ (env.next M).toNat := by have := hW.next_ge; omega
  have hfit : (env.next M).toNat + (55 + dN regs * pL (dN regs)) ≤ env.heapEnd.toNat := by
    have := hCB.fit; unfold gk at this; omega
  have hX := PLift.up (And.intro hB htag)
  clear hB h2 h10 h11 h12 htag
  rv_introT hR
  rv_symT hp stop [70, 162, 814] with [hL, hlim] using [hns', hal, hgb]
  · unfold NsPreB NsPre; exact ⟨⟨rfl, rfl, rfl, hX.down.1⟩, hX.down.2⟩
  · unfold NsPostB NsPost at hret1_16
    exact err_okB env p i L hp hstk (by omega) hW h16 hC hfin 70 (by omega) _ _ ⟨rfl, rfl, hret1_16.1⟩
  · unfold NsPostB NsPost at hret1_16; unfold NsPreB NsPre; exact ⟨⟨rfl, rfl, rfl, hret1_16.1⟩, hret1_16.2.1⟩
  · unfold NsPostB at hret1_16 hret2_16
    have := hret1_16.2.2
    have := hret2_16.2.2
    simp only [Runtime.AllocB.allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
      BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod]
    omega
  · exfalso
    have := hret1_14.1
    have := hret2_14.1
    rw [hc, BitVec.toNat_ofNat] at hret3_16
    omega
  · unfold NsPostB NsPost at hret2_16
    obtain ⟨b3, k3⟩ := base_none hret2_16.1 hlim hret3_14 hret3_20 hret3_15 keep3_1
    have hn2 := hret2_16.1.1.1.1
    have hge0 := hW.next_ge
    simp only [BitVec.toNat_ofNat] at hret3_18
    obtain ⟨b, hv⟩ := vals6 hC.tO b3 hlim (q := r3 .x10) (by omega) (by omega) hret3_17 (by omega) _ _ _ _ _ _
    obtain ⟨-, ht⟩ := vals6B hC.tO b3 hlim (q := r3 .x10) (by omega) (by omega) _ _ _ _ _ _
    refine okr_okB env p i L hp hstk (by omega) hW hC hfin _ _ ⟨⟨⟨rfl, rfl, b,
      ⟨.inl rfl, Nat.le_refl _, show (0#64).toNat * 16 < 2 ^ 63 by decide⟩, hv⟩, ?_, ?_⟩, rfl⟩
    · exact ht.trans ((tag_none hC.tO hret2_16.1 k3).trans hret2_16.2.1)
    · show (0#64).toNat = (regs .x11).toNat
      rw [hc]
  · unfold NsPostB NsPost at hret1_16 hret2_16
    obtain ⟨b3, k3⟩ := base_none hret2_16.1 hlim hret3_14 hret3_20 hret3_15 keep3_1
    have hn2 := hret2_16.1.1.1.1
    have hge0 := hW.next_ge
    simp only [BitVec.toNat_ofNat] at hret3_18
    obtain ⟨b, hv⟩ := vals6 hC.tO b3 hlim (q := r3 .x10) (by omega) (by omega) hret3_17 (by omega) _ _ _ _ _ _
    obtain ⟨n3, ht⟩ := vals6B hC.tO b3 hlim (q := r3 .x10) (by omega) (by omega) _ _ _ _ _ _
    obtain ⟨b5, k5⟩ := base_none b hlim hret5_14 hret5_18 hret5_15 keep5_1
    obtain ⟨b6, n6⟩ := base_slot (a := top + 18446744073709551248#64) (v := 9223372036854775800#64) hC.tO b5 hlim
      (by tn) (by tn)
    obtain ⟨b7, n7⟩ := base_slot (a := top + 18446744073709551256#64)
      (v := BitVec.ofNat 64 (Model.grindingBitsRust (0#64 ++ 2#64)) <<< 32 >>> 32) hC.tO b6 hlim (by tn) (by tn)
    have hg0 : BitVec.ofNat 64 (Model.grindingBitsRust (0#64 ++ 2#64)) <<< 32 >>> 32 = 0#64 := by
      rw [gb_small (by decide)]; rfl
    refine hhead _ _ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, hc, b7, ?_, ⟨3#64, hv.mono ?_⟩, slOk_empty⟩, hg0, ?_, ?_, ?_,
      ?_⟩ (.inl ?_)
    · rw [Transcript.getMem_setMem_off (by decide), MachineState.getMem_setMem_eq]
    · rw [n7, n6]; exact hret5_14.1
    · rw [tag_slot (c := 18446744073709551256#64) hC.tO b6 hlim (by decide) (by decide),
        tag_slot (c := 18446744073709551248#64) hC.tO b5 hlim (by decide) (by decide)]
      exact (tag_none hC.tO b k5).trans (ht.trans ((tag_none hC.tO hret2_16.1 k3).trans hret2_16.2.1))
    · rw [MachineState.getMem_setMem_eq]; exact hg0
    · show (0#64).toNat + (regs .x11).toNat = (regs .x11).toNat
      simp
    · rw [n7, n6]
      have h3 := hret3_19
      simp only [Runtime.AllocB.allocBudget, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte,
        BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at h3
      have := hret5_17
      have := hret1_16.2.2
      have := hret2_16.2.2
      exact fit_head (b := (env.next M).toNat) (by omega) hfit
    · show (8#64).toNat + 16 * (0#64).toNat ≤ _
      have := b7.1.1.1
      simp only [BitVec.toNat_ofNat]
      omega
  · unfold NsPostB NsPost at hret2_16
    exact err_okB env p i L hp hstk (by omega) hW h16 hC hfin 70 (by omega) _ _ ⟨rfl, rfl, hret2_16.1⟩

end Rv64mc.Proof.Bus.GkrBV

/-- info: 'Rv64mc.Proof.Bus.GkrBV.ent_okBP' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Bus.GkrBV.ent_okBP
