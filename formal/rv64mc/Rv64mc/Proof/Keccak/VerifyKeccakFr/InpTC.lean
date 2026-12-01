/-
  Rv64mc.Proof.Keccak.VerifyKeccakFr.InpTC

  `verify_keccak`'s `Ok` from label 543 with the openings' freshness (`pCF`): `VerifyKeccakW.Inp.pCW` re-run from
  `TOkF` to `T558F`. The inputs' point `[low, &claim.point[..pack_bits], slot].concat()` is written into the result
  by `concat`, whose postcondition (`FreshVecE`) gives its buffer fresh since the call, so since the entry
  (`frV_of_freshVecC`); the slices' and the committed outputs' facts are kept with their registers and frame words.

  ## Main results

  * `frV_of_freshVecC`, `pCF`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakFr.Defs

namespace Rv64mc.Proof.Keccak.VerifyKeccakFr

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyKeccakW
open Rv64mc.Proof.Keccak.VerifyKeccakW.Inp
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW)
open Rv64mc.Proof.Runtime (Aborts)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

/-- **A fresh vector's header words `FrV`** since any earlier `NEXT`. -/
theorem frV_of_freshVecC {env : Env} {m M' X : MachineState} {a : Word} {xs : List E}
    (h : Spec.Multilinear.FreshVecE env M' X a xs) (hn : (env.next m).toNat ≤ (env.next M').toNat) :
    FrV env m X (X.getMem a) (X.getMem (a + 8#64)) := by
  obtain ⟨ptr, cap, hv, hf⟩ := h
  have hc : X.getMem a = BitVec.ofNat 64 cap := by
    have := hv.cap_eq
    simp only [vecCap, Layouts.Vec.cap, BitVec.add_zero] at this
    exact this
  have hq : X.getMem (a + 8#64) = ptr := hv.ptr_eq
  rw [hq]
  exact frV_of_fresh hc hv.cap_lt hf hn

set_option rv_sym.heap true in
/-- **The `Ok` with the openings' freshness** (label 543): `pCW`, the inputs' point fresh into the result. -/
theorem pCF (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L)) (hL : L.WF p)
    {need needC needF : Nat} (hnC : 2544 + needC ≤ need) (hnF : 2544 + needF ≤ need)
    (hcc : Runtime.ConcatSliceEW.FnT env p L.concat.idx needC) (hsf : Aborts env p L.sliceIndexFail.idx needF)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h2 : regs .x2 = top)
    (hls : regs .x15 = regs .x12)
    (h558 : ∀ R M, T558F env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1116, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, TOkF env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 1086, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨⟨hTB, h8⟩, claim, outs, low, slot, slices, t3, hrun, hVT⟩, hxo, hxs⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hT := hT_of hP h2
  have hS : top.toNat ≤ (regs .x10).toNat := h2 ▸ hP.2.1.2.1.1
  have hcc' := ccK (ret := ret) hcc hC hlim hW.top_le h16 hT hS
    [low, claim.point.take (shOf regs).packBits, slot] t3
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x8 = regs .x10 := ⟨hTB.1, h8⟩
  have hB := hTB.2.2.2.2.2.2.2.2
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hwS := hC.wS
  have haS := hC.aS
  have hlS := hwS.lt
  have hX := PLift.up (And.intro hTB (And.intro hVT (And.intro hrun (And.intro hxo hxs))))
  clear hTB hB h8 hVT hrun hxo hxs
  rv_introT hR
  rv_symT hp stop [1116] with [hL, hlim] using [hcc', hsf]
  all_goals obtain ⟨⟨h2', h40, h10, hcl, hout, hlo, hsl, hv, hB⟩, hVT, hrun, hxo, hxs⟩ := hX.down
  all_goals
    obtain ⟨hhX, hkX, hloX⟩ := arr6K (M := M) hlim hnM (R .x26) (R .x21) (M.getMem (top + 18446744073709549344#64))
      (M.getMem (top + 18446744073709549088#64)) (R .x18) (R .x24)
  · unfold CcK CrPre
    have hn6 : env.next (Arr6 M top (R .x26) (R .x21) (M.getMem (top + 18446744073709549344#64))
        (M.getMem (top + 18446744073709549088#64)) (R .x18) (R .x24)) = env.next M := by nxf
    have hpt := vecOk_of hcl.2.2.2.1
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpt
    have hpS := slW_of_muW hVT.2.1.2.1
    simp only [Layouts.KeccakClaim.point, BitVec.add_assoc, BitVec.reduceAdd] at hpS
    obtain ⟨c1, hc1⟩ := hlo
    obtain ⟨c2, hc2⟩ := hsl
    have ha := arr6 M top (R .x26) (R .x21) (M.getMem (top + 18446744073709549344#64))
      (M.getMem (top + 18446744073709549088#64)) (R .x18) (R .x24)
    simp only [Arr6] at ha
    refine ⟨⟨rfl, rfl, rfl, rfl, fun k hk => ?_, ?_⟩, ⟨rfl, fun k hk => ?_⟩,
      trK hB hC hT hVT.1 hhX fun b h1 _ => hkX b h1⟩
    · interval_cases k
      · rw [ha.1.1, ha.1.2]; exact sliceT_of (hc1.mono (by rw [hn6])) (Nat.le_refl _) (by rw [hn6]; exact hnM) hW
      · rw [ha.2.1.1, ha.2.1.2]
        exact sliceT_of (hpt.mono (by rw [hn6])) (BitVec.le_def.1 hc) (by rw [hn6]; exact hnM) hW
      · rw [ha.2.2.1, ha.2.2.2]; exact sliceT_of (hc2.mono (by rw [hn6])) (Nat.le_refl _) (by rw [hn6]; exact hnM) hW
    · iterate 6 refine bs_slot hC.tO hlim (by decide) (by decide) ?_
      exact hB
    · simp only [List.length_cons, List.length_nil] at hk
      interval_cases k
      · exact slice_of ha.1.1 ha.1.2 (hVT.2.2.2.1.keep hhX) (al_of hc1 hVT.2.2.2.1)
      · have hcx : regs .x15 - 4#64 ≤ M.getMem (top + 18446744073709549352#64) := h10 ▸ hc
        have ht := slw_take hpS hcx
        rw [← h10] at ht
        have hpb : (shOf regs).packBits = (regs .x15).toNat - 4 := by
          simp only [Model.KeccakShape.packBits, hls]
        rw [hpb]
        exact slice_of ha.2.1.1 ha.2.1.2 (ht.keep hhX) ((al_of hpt hpS).imp (fun h => by simp [h]) id)
      · exact slice_of ha.2.2.1 ha.2.2.2 (hVT.2.2.2.2.1.keep hhX) (al_of hc2 hVT.2.2.2.2.1)
  · unfold CcKQ at hret2_16
    obtain ⟨hcp, hh2, htr2, hfv⟩ := hret2_16
    unfold CrPost at hcp
    obtain ⟨b2, f2, hv2⟩ := hcp
    have hn : (env.next M).toNat ≤ (env.next m2).toNat := by
      have := hret2_14.1; simp (disch := decide) only [next_slot hlim] at this; exact this
    have hn6 : (env.next m).toNat ≤ (env.next (Arr6 M top (R .x26) (R .x21)
        (M.getMem (top + 18446744073709549344#64)) (M.getMem (top + 18446744073709549088#64)) (R .x18)
        (R .x24))).toNat := by
      nxf; exact hn0
    have rd : ∀ e : Word, 18446744073709549072 ≤ e.toNat → e.toNat ≤ 18446744073709549416 →
        m2.getMem (top + e) = M.getMem (top + e) := fun e h1 h2 => by
      have := e.isLt
      have ee : (top + e).toNat = top.toNat + e.toNat - 18446744073709551616 := by rw [BitVec.toNat_add]; omega
      rw [f2 _ (by omega) (by omega) (.inr (Nat.zero_le _))]
      iterate 6 rw [Transcript.getMem_setMem_off (fun he => by subst he; exact absurd h2 (by decide))]
    have hfl : [low, claim.point.take (shOf regs).packBits, slot].flatten =
        low ++ claim.point.take (shOf regs).packBits ++ slot := by simp
    rw [hfl] at hfv
    have hfi := frV_of_freshVecC hfv hn6
    refine h558 _ _ ⟨⟨⟨rfl, rfl, b2, hv2, ?_, ?_⟩, claim, outs, low, slot, slices, t3, hrun,
      fresh_muW hfv (by simp [hVT.2.2.2.2.2.2]),
      hVT.keep hlim (hkT hhX hh2) (hloX.trans fun b h1 h2 => f2 b (by omega) (by omega) (.inr (Nat.zero_le _)))
        htr2 rfl rfl rfl rfl rfl rfl rfl⟩, ?_, hxs.mono hn, hfi⟩
    · rw [rd _ (by decide) (by decide)]; exact hv.mono hn
    · rw [rd _ (by decide) (by decide), rd _ (by decide) (by decide), rd _ (by decide) (by decide)]
      exact hout.imp id fun h => h.mono hn
    · unfold XO2 XO
      rw [rd _ (by decide) (by decide), rd _ (by decide) (by decide)]
      exact hxo.imp id fun h => h.mono hn

end Rv64mc.Proof.Keccak.VerifyKeccakFr

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakFr.frV_of_freshVecC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakFr.frV_of_freshVecC

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakFr.pCF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakFr.pCF
