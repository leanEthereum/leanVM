/-
  Rv64mc.Proof.Keccak.VerifyKeccakFr.Outs

  `verify_keccak`'s committed outputs' point with its freshness (label 428 to 441): `VerifyKeccakW.o428W` re-run,
  `[instance, &slot].concat()` into `sp + 0x148` through `ConcatSliceEW.FnT`, to `I441F`: `I441W` and `XO` of `s0`,
  the point's buffer allocated since the entry (`concat`'s `FreshVecE`, `frV_of_fresh`).

  ## Main results

  * `o428F`
-/

import Rv64mc.Proof.Keccak.VerifyKeccakFr.Defs
import Rv64mc.Proof.Keccak.VerifyKeccakW.LayOuts

namespace Rv64mc.Proof.Keccak.VerifyKeccakFr

open RiscvZkvm.Rv64 Lprog Lprog.RiscV LeanVM.Parameters LeanVM.Protocol.Verifier
open Rv64mc.Spec.Transcript Rv64mc.Spec.Runtime
open Rv64mc.Spec.Keccak.VerifyLayer (ClaimAt)
open Rv64mc.Proof.Runtime.MemsetT (InWin)
open Rv64mc.Proof.Runtime.VecReprT (VecT RawVecT BufT)
open Rv64mc.Proof.Transcript.SpongeReprT Rv64mc.Proof.Transcript.TranscriptReprT
open Rv64mc.Proof.Keccak.VerifyKeccakT
open Rv64mc.Proof.Keccak.VerifyKeccakW
open Rv64mc.Proof.Keccak.VerifyLayerW (MuW muW_keep)
open Rv64mc.Gen.Verifier.Keccak.VerifyKeccak (Link tmpl)

set_option rv_sym.heap true in
/-- **The outputs' point with values** (label 428): `[instance, &slot].concat()` through `ConcatSliceEW.FnT` into
    `sp + 0x148`, to the inputs' `sumcheck` (label 441) with `I441W`. -/
theorem o428F (env : Env) (p : Lprog (Op Reg) Reg) (i : Nat) (L : Link) (hp : p[i]? = some (tmpl L))
    (hL : L.WF p) {need needC : Nat} (hnC : 2544 + needC ≤ need)
    (hcc : Runtime.ConcatSliceEW.FnT env p L.concat.idx needC)
    {Q : State rvIsa → Prop} {ret top : Word} {rest : List Frame} {regs : Reg → Word} {m : MachineState}
    {t : Model.TState} {inst output : List E}
    (hstop : ∀ fr st r' m', AbortStop regs m r' m' → rvIsa.accept p stmtCtx ⟨fr :: st, r', m'⟩ →
      Q ⟨fr :: st, r', m'⟩)
    (hstk : env.stackLimit.toNat + need ≤ top.toNat) (h16 : top.toNat % 16 = 0) (hW : Windows env top m)
    (hC : Ctx env top regs m) (hT : top.toNat ≤ (regs .x11).toNat)
    (hP : Spec.Keccak.VerifyKeccak.Pre env t inst output regs m) (h2r : regs .x2 = top)
    (hk : ∀ R M, I441F env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 882, ret, top⟩ :: rest, R, M⟩) :
    ∀ R M, K428W env ret top regs m t inst output R M →
      rvIsa.Total p stmtCtx (WinOk p) Q ⟨⟨i, 856, ret, top⟩ :: rest, R, M⟩ := by
  intro R M ⟨⟨h2, h19, h20, h27, h4, hF, hC2, h23, h22, hS, hB⟩, c, slot, word, tk, hrun, hTt, hca, hsE, hs8, hsL,
    h25, h13⟩
  have hlim : env.stackLimit.toNat + 2544 ≤ top.toNat := by omega
  have hil := inst_len hP
  have hcc' := ccW_sealed (ret := ret) (s := 18446744073709549400#64) (a := 18446744073709550448#64) hcc hC.tO hlim
    hW.top_le h16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) [inst, slot]
  have hR : R .x2 = top + 18446744073709549072#64 ∧ R .x27 = regs .x11 ∧ R .x19 = regs .x15 ∧
    R .x25 = (Model.limbs word).1 ∧ R .x13 = (Model.limbs word).2 := ⟨h2, h27, h19, h25, h13⟩
  have hc0 := hB.1.2.1
  have hn0 := hB.1.1.1
  have hs0 := hB.1.2.2.1
  have hnM := hB.1.1.2.1
  have hc := k415_set (v := R .x8) (d := 18446744073709550472#64) hlim (by decide) (by decide)
    (k415_set (v := R .x18) (d := 18446744073709550464#64) hlim (by decide) (by decide)
    (k415_set (v := regs .x15) (d := 18446744073709550456#64) hlim (by decide) (by decide)
    (k415_set (v := M.getMem (top + 18446744073709549104#64)) (d := 18446744073709550448#64) hlim (by decide)
      (by decide)
    (k415_set (v := (Model.limbs word).2) (d := 18446744073709549144#64) hlim (by decide) (by decide)
      ⟨hF, hC2, h23, h22⟩))))
  have hX := PLift.up (And.intro hB (And.intro hF (And.intro hC2 (And.intro h23 (And.intro h22 (And.intro hS
    hc))))))
  have hV := fun (_ : True) => And.intro hrun (And.intro hTt (And.intro hca (And.intro hsE (And.intro hs8 hsL))))
  clear hB h2 h27 h19 hC2 hF h23 h22 hS hc hrun hTt hca hsE hs8 hsL h25 h13
  rv_introT hR
  rv_symT hp stop [882] with [hL, hlim, h16] using [hcc']
  all_goals obtain ⟨b, hF, hC2, h23, h22, ⟨cS, hb, hl, -⟩, hc⟩ := hX.down
  all_goals obtain ⟨hrun, hTt, hca, hsE, hs8, hsL⟩ := hV trivial
  all_goals
    have bc := bs_slot hC.tO hlim (c := 18446744073709550472#64) (v := R .x8) (by decide) (by decide)
      (bs_slot hC.tO hlim (c := 18446744073709550464#64) (v := R .x18) (by decide) (by decide)
      (bs_slot hC.tO hlim (c := 18446744073709550456#64) (v := regs .x15) (by decide) (by decide)
      (bs_slot hC.tO hlim (c := 18446744073709550448#64) (v := M.getMem (top + 18446744073709549104#64))
        (by decide) (by decide)
      (bs_slot hC.tO hlim (c := 18446744073709549144#64) (v := (Model.limbs word).2) (by decide) (by decide) b))))
    have hn : (env.next M).toNat ≤ (env.next ((((((M.setMem (top + 18446744073709549144#64)
        (Model.limbs word).2).setMem (top + 18446744073709550448#64)
        (M.getMem (top + 18446744073709549104#64))).setMem (top + 18446744073709550456#64) (regs .x15)).setMem
        (top + 18446744073709550464#64) (R .x18)).setMem (top + 18446744073709550472#64) (R .x8)))).toNat := by
      nxf; exact Nat.le_refl _
    have hfo : FO top M ((((((M.setMem (top + 18446744073709549144#64)
        (Model.limbs word).2).setMem (top + 18446744073709550448#64)
        (M.getMem (top + 18446744073709549104#64))).setMem (top + 18446744073709550456#64) (regs .x15)).setMem
        (top + 18446744073709550464#64) (R .x18)).setMem (top + 18446744073709550472#64) (R .x8))) := by
      repeat (refine fo_set ?_ hlim (by decide))
      exact fo_refl
    have hsp : (top + 18446744073709549072#64).toNat ≤ top.toNat := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; have := top.isLt; omega
    have hlay := env.layout
    have hsEl := hsE.1
    simp only [List.length_map, Layouts.E.byteSize] at hsEl
    have hsl : (R .x8).toNat = slot.length := by rw [hs8, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  · unfold CcPreW
    refine ⟨?_, ?_⟩
    · unfold CcPre
      refine ⟨rfl, rfl, rfl, by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; decide,
        by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; decide, fun k hk => ?_, bc⟩
      obtain _ | _ | k := k
      · simp only [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen, Nat.reduceMul, Nat.reduceAdd]
        rdf
        rw [hF.2.2.1] at hn ⊢
        exact Multilinear.StackPointT.sliceT_of_own hC.sI hW.nextAddr_ge hW.heapEnd_le (by omega) hsp
          (by omega) (Nat.le_trans hn0 hn)
      · simp only [Runtime.ConcatSliceET.sptr, Runtime.ConcatSliceET.slen, Nat.reduceMul, Nat.reduceAdd]
        rdf
        exact Multilinear.StackPointT.sliceT_of_own (m := M) (top := top)
          (Multilinear.OwnSliceT.OwnSlice.of_bufT hb hl hnM) hW.nextAddr_ge hW.heapEnd_le hnM hsp (by omega) hn
      · simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte, BitVec.toNat_ofNat] at hk
        omega
    · refine ⟨by simp only [Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]; rfl, fun k hk => ?_⟩
      obtain _ | _ | k := k
      · simp only [List.getElem_cons_zero]
        unfold ConcatSlice.Slice SliceArgs
        simp only [Nat.mul_zero, Nat.zero_add, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
        rdf
        obtain ⟨hOw, -, hal8⟩ := (ownSlice_mono hC.sI (Nat.le_trans hn0 hn) hsp).resolve_left (by omega)
        have hiE := inst_keep hP bc (by omega) h2r
        rw [hil, ← hF.2.2.1] at hOw
        rw [← hF.2.2.1] at hal8 hiE
        exact ⟨⟨hP.2.2.1.1, hiE⟩, .inr ⟨hal8, hOw⟩⟩
      · simp only [List.getElem_cons_succ, List.getElem_cons_zero]
        unfold ConcatSlice.Slice SliceArgs
        simp only [Nat.mul_one, Nat.reduceAdd, Lprog.updReg_apply, Tactic.rf, reduceCtorEq, ↓reduceIte]
        rdf
        refine ⟨⟨by rw [List.length_map]; exact hs8, hsE.keep fun x hx => hfo x (.inl (by
          unfold InRange at hx; unfold Env.Live at hsL
          simp only [List.length_map, Layouts.E.byteSize] at hx; omega))⟩, ?_⟩
        rcases hb with h0 | ⟨-, -, h8⟩
        · exact .inl (List.eq_nil_of_length_eq_zero (by omega))
        · refine .inr ⟨h8, .inl ?_, ?_⟩
          · unfold Env.Live at hsL; omega
          · unfold Env.Live at hsL; omega
      · simp at hk
  · unfold CcQW at hret1_16
    obtain ⟨hvp, hh1, hab, hfr⟩ := hret1_16
    unfold VPost at hvp
    obtain ⟨b1, k1, hv⟩ := hvp
    obtain ⟨hF', hC2', h23', h22'⟩ := k415_fk k1 hret1_14.1 hlim (by decide) (by decide) hc
    have hv' := vecOk_of hv
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hv'
    have hTc := tr_fo hTt b hlim hT hfo
    have hfrX := hfr
    refine hk _ _ ⟨⟨⟨rfl, rfl, h20, hF.2.1, h4, hF', hC2', h23', h22', .inr hv', b1⟩, c, some (inst ++ slot, word),
      tk, ⟨hrun, VerifyLayerW.tr_keep hTc hC.tO.1.2 hT (VerifyLayerW.proofSafe_of_owned bc.2.2.1) hh1.1
        fun x hx => hx.elim (hh1.2 x) (hab x)⟩, ?_, ?_⟩, .inr ?_⟩
    · refine claim_fkW ?_ k1 hh1 hlim (by decide) (by decide) (by decide) (by decide)
      iterate 5
        refine claimAt_slot ?_ (by (try nxf); exact hnM) hlim (by decide) (by decide) (by decide) (by decide)
      exact hca
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil] at hfr
      obtain ⟨ptr, cap, hva, hfr'⟩ := hfr
      have hle := hva.len_le
      simp only [List.length_map, List.length_append] at hle
      refine ⟨⟨ptr, cap, hva, ?_⟩, rfl, rfl, ?_⟩
      · rcases hfr' with h0 | ⟨-, h2'⟩
        · omega
        · unfold Env.Live; simp only [List.length_map, List.length_append, Layouts.E.byteSize] at h2' ⊢
          omega
      · rw [fk_rd (c := 18446744073709549144#64) k1 hlim (by decide) (by decide) (by decide)]
        rdf
    · obtain ⟨ptr, cap, hva, hfr'⟩ := hfrX
      have e0 := hva.cap_eq
      have e8 := hva.ptr_eq
      simp only [vecCap, vecPtr, Layouts.Vec.cap, Layouts.Vec.ptr, BitVec.add_zero, BitVec.add_assoc,
        BitVec.reduceAdd] at e0 e8
      rw [e8]
      exact frV_of_fresh e0 hva.cap_lt (hfr'.imp_right id) (Nat.le_trans hn0 hn)

end Rv64mc.Proof.Keccak.VerifyKeccakFr

/-- info: 'Rv64mc.Proof.Keccak.VerifyKeccakFr.o428F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rv64mc.Proof.Keccak.VerifyKeccakFr.o428F
